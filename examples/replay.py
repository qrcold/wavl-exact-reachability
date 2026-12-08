"""Independent executable transcription of HST §4 and the original schedules."""
from collections import Counter, deque
import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb
import json
from pathlib import Path


@dataclass(frozen=True)
class Node:
    k: Fraction
    r: int
    l: 'Node | None' = None
    u: 'Node | None' = None


def rank(t):
    return -1 if t is None else t.r


def size(t):
    return 0 if t is None else 1 + size(t.l) + size(t.u)


def gaps(t):
    return t.r - rank(t.l), t.r - rank(t.u)


def ordered(t, lo=None, hi=None):
    return t is None or ((lo is None or lo < t.k) and (hi is None or t.k < hi)
        and ordered(t.l, lo, t.k) and ordered(t.u, t.k, hi))


def valid(t):
    return t is None or (all(i in (1, 2) for i in gaps(t))
        and (t.l is not None or t.u is not None or t.r == 0) and valid(t.l) and valid(t.u))


def mirror(t):
    return None if t is None else Node(-t.k, t.r, mirror(t.u), mirror(t.l))


def repair(t, insertion, events):
    a, b = gaps(t)
    if not insertion and a == b == 2 and t.l is None and t.u is None:
        events['rank-one leaf'] += 1
        return Node(t.k, 0)
    if a in (1, 2) and b in (1, 2):
        return t
    violation = 0 if insertion else 3
    if b == violation:
        return mirror(repair(mirror(t), insertion, events))
    assert a == violation
    if insertion:
        if b == 1:
            events['promote'] += 1
            return Node(t.k, t.r + 1, t.l, t.u)
        assert b == 2 and t.l is not None
        x = t.l
        assert gaps(x) in ((1, 2), (2, 1))
        if gaps(x)[0] == 1:
            events['insert single'] += 1
            return Node(x.k, x.r, x.l, Node(t.k, t.r - 1, x.u, t.u))
        y = x.u
        events['insert double'] += 1
        return Node(y.k, y.r + 1, Node(x.k, x.r - 1, x.l, y.l), Node(t.k, t.r - 1, y.u, t.u))
    if b == 2:
        events['single demote'] += 1
        return Node(t.k, t.r - 1, t.l, t.u)
    assert b == 1 and t.u is not None
    y = t.u
    if gaps(y) == (2, 2):
        events['double demote'] += 1
        return Node(t.k, t.r - 1, t.l, Node(y.k, y.r - 1, y.l, y.u))
    if gaps(y)[1] == 1:
        events['delete single'] += 1
        new_left = Node(t.k, t.r - 1, t.l, y.l)
        if new_left.l is None and new_left.u is None:
            events['rotation extra demotion'] += 1
            new_left = Node(t.k, 0)
        return Node(y.k, y.r + 1, new_left, y.u)
    x = y.l
    events['delete double'] += 1
    return Node(x.k, x.r + 2, Node(t.k, t.r - 2, t.l, x.l), Node(y.k, y.r - 1, x.u, y.u))


def extract_min(t, events):
    if t.l is None:
        return t.k, t.u
    key, child = extract_min(t.l, events)
    return key, repair(Node(t.k, t.r, child, t.u), False, events)


def update(t, k, insertion, events, successor=True):
    if t is None:
        return Node(k, 0) if insertion else None
    if k < t.k:
        return repair(Node(t.k, t.r, update(t.l, k, insertion, events, successor), t.u), insertion, events)
    if k > t.k:
        return repair(Node(t.k, t.r, t.l, update(t.u, k, insertion, events, successor)), insertion, events)
    if insertion:
        return t
    if t.l is None or t.u is None:
        events['splice'] += 1
        return t.l if t.u is None else t.u
    events['internal successor' if successor else 'internal predecessor'] += 1
    if successor:
        key, child = extract_min(t.u, events)
        return repair(Node(key, t.r, t.l, child), False, events)
    key, child = extract_min(mirror(t.l), events)
    return repair(Node(-key, t.r, mirror(child), t.u), False, events)


def trunc(t):
    return None if rank(t) <= 0 else Node(t.k, t.r - 1, trunc(t.l), trunc(t.u))


def up(t):
    if t is None:
        return []
    if t.r == 0:
        return [(True, t.k)]
    if gaps(t) == (1, 2):
        return up(t.u) + up(t.l)
    return up(t.l) + up(t.u)


def down(t):
    if t is None:
        return []
    if t.r == 0:
        return [(False, t.k)]
    if gaps(t) == (2, 1):
        return down(t.u) + down(t.l)
    suffix = down(trunc(t.l)) + up(trunc(t.l)) if gaps(t) == (1, 1) and t.r >= 2 else []
    return down(t.l) + down(t.u) + suffix


def lift(t, lo, hi):
    if t is not None:
        return Node(t.k, t.r + 1, lift(t.l, lo, t.k), lift(t.u, t.k, hi))
    k = ((lo + hi) / 2 if lo is not None and hi is not None else
         lo + 1 if lo is not None else hi - 1 if hi is not None else Fraction(0))
    return Node(k, 0)


def deepest(t, lo=None, hi=None, path=()):
    if t is None:
        return []
    candidates = deepest(t.l, lo, t.k, path+(0,)) + deepest(t.u, t.k, hi, path+(1,))
    if gaps(t) == (2, 2):
        candidates.append((path, t, lo))
    return candidates


def replace(t, path, q):
    if not path:
        return q
    if path[0] == 0:
        return Node(t.k, t.r, replace(t.l, path[1:], q), t.u)
    return Node(t.k, t.r, t.l, replace(t.u, path[1:], q))


def bfs(t):
    queue = deque([t])
    while queue:
        t = queue.popleft()
        if t is not None:
            yield (True, t.k)
            queue.extend((t.l, t.u))


def compile_original(target, choose_rightmost_tie):
    t = target
    stages = []
    while (choices := deepest(t)):
        assert valid(t) and ordered(t)
        max_depth = max(len(path) for path, _, _ in choices)
        tied = [choice for choice in choices if len(choice[0]) == max_depth]
        path, q, lo = tied[-1 if choose_rightmost_tie else 0]
        enlarged = lift(q.l, lo, q.k)
        assert trunc(enlarged) == q.l
        stages.append((down(enlarged), t))
        t = replace(t, path, Node(q.k, q.r, enlarged, q.u))
        assert len(deepest(t)) + 1 == len(choices)
    return t, list(bfs(t)), list(reversed(stages))


def replay_labels(t, eligible=0):
    if t is None:
        return 0
    return (comb(eligible, t.r) + replay_labels(t.l, eligible + (gaps(t) == (1, 1)))
        + replay_labels(t.u, eligible))


def original_metrics(t, lo=None, hi=None):
    if t is None:
        return None, 0, 1
    l, ld, w1 = original_metrics(t.l, lo, t.k)
    u, ud, w2 = original_metrics(t.u, t.k, hi)
    if gaps(t) == (2, 2):
        l = lift(l, lo, t.k)
        ld += replay_labels(l)
        w1 *= 2
    return Node(t.k, t.r, l, u), ld + ud, w1 + w2


@cache
def shapes(n):
    if n == 0:
        return (None,)
    result = []
    for i in range(n):
        for l in shapes(i):
            for u in shapes(n-1-i):
                for r in range(max(rank(l), rank(u))+1, min(rank(l), rank(u))+3):
                    if l is not None or u is not None or r == 0:
                        result.append(Node(Fraction(i), r, l, u))
    return tuple(result)


def relabel(t, start=0):
    if t is None:
        return None
    key = start + size(t.l)
    return Node(Fraction(key), t.r, relabel(t.l, start), relabel(t.u, key+1))


@cache
def min_avl(level):
    return level if level < 2 else 1 + min_avl(level-1) + min_avl(level-2)


def capacity(t):
    return 0 if t is None else max(min_avl(t.r+1), 1+capacity(t.l)+capacity(t.u))


def pruned_down(t):
    if t is None:
        return [], None
    if t.r == 0:
        return [(False, t.k)], None
    left, l = pruned_down(t.l)
    right, u = pruned_down(t.u)
    sequence = right + left if gaps(t) == (2, 1) else left + right
    if gaps(t) == (1, 1) and t.r >= 2:
        extra, l = pruned_down(l)
        sequence += extra
    return sequence, Node(t.k, t.r-1, l, u)


def extend_plan(part, whole):
    present = {key for _, key in bfs(part)}
    return [op for op in bfs(whole) if op[1] not in present]


def raise_sparse(t, lo, hi):
    if t is None:
        return lift(None, lo, hi)
    left = raise_sparse(t.l, lo, t.k)
    right = t.u if gaps(t) == (1, 1) else raise_sparse(t.u, t.k, hi)
    return Node(t.k, t.r+1, left, right)


def fib_completion(t, lo=None, hi=None):
    if t is None:
        return None, []
    base_l, restore_l = fib_completion(t.l, lo, t.k)
    base_u, restore_u = fib_completion(t.u, t.k, hi)
    local = []
    if gaps(t) == (2, 2):
        raised = raise_sparse(base_l, lo, t.k)
        deletion, pruned = pruned_down(raised)
        local = deletion + extend_plan(pruned, trunc(raised)) + extend_plan(trunc(raised), base_l)
        assert len(local) <= 3*size(raised)
        base_l = raised
    return Node(t.k, t.r, base_l, base_u), local + restore_l + restore_u


def run(output_path):
    original, full, fibonacci, counts = Counter(), Counter(), Counter(), Counter()
    maxima = []
    for n in range(16):
        max_len = max_peak = 0
        for shape in shapes(n):
            target = relabel(shape)
            expanded, deletions, slots = original_metrics(target)
            fib_base, fib_rest = fib_completion(target)
            current = None
            fib_inserts = list(bfs(fib_base))
            for block, endpoint in ((fib_inserts, fib_base), (fib_rest, target)):
                for ins, key in block:
                    current = update(current, key, ins, fibonacci)
                    assert valid(current) and ordered(current) and size(current) <= size(fib_base)
                assert current == endpoint
            counts['Fibonacci schedules'] += 1
            counts['Fibonacci updates'] += len(fib_inserts) + len(fib_rest)
            if target is not None and not deepest(target):
                for lowering in (True, False):
                    start, finish, schedule = (target, trunc(target), down(target)) if lowering else (
                        trunc(target), target, up(target))
                    current, changes = start, []
                    for insertion, key in schedule:
                        old_rank = rank(current)
                        events = Counter()
                        current = update(current, key, insertion, events)
                        assert valid(current) and ordered(current) and size(current) <= n
                        assert not any('insert single' == event or 'insert double' == event
                                       or 'delete single' == event or 'delete double' == event
                                       for event in events)
                        if rank(current) != old_rank:
                            changes.append(rank(current)-old_rank)
                    assert current == finish and changes == [-1 if lowering else 1]
                    counts['rank shift schedules'] += 1
                    counts['rank shift updates'] += len(schedule)
            for ties in (False, True):
                base, initial, stages = compile_original(target, ties)
                assert base == expanded and size(base) + 1 == slots
                current = None
                peak = calls = deleted = 0
                for ops, endpoint in [(initial, base)] + stages:
                    for ins, key in ops:
                        old = current
                        ev = Counter()
                        current = update(old, key, ins, ev)
                        assert valid(current) and ordered(current)
                        assert size(current) == size(old) + (1 if ins else -1)
                        assert not any('single' in k or 'double' in k for k in ev if 'demote' not in k)
                        peak = max(peak, size(current))
                        calls += 1
                        deleted += not ins
                        original.update(ev)
                    assert current == endpoint
                assert current == target and peak == slots-1 <= 3*n*n
                assert deleted == deletions and calls == n+2*deletions
                max_len, max_peak = max(calls, max_len), max(peak, max_peak)
                counts['original schedules'] += 1
                counts['original updates'] += calls
            for m in range(-1, 2*n+2):
                key = Fraction(m, 2)
                for ins, prefer_succ in ((True, True), (False, True), (False, False)):
                    new = update(target, key, ins, full, prefer_succ)
                    assert valid(new) and ordered(new)
                    assert capacity(new) <= capacity(target) + ins
                    counts['full updates'] += 1
            counts['distinct ranked shapes'] += 1
        maxima.append(dict(n=n, shapes=len(shapes(n)), peak=max_peak, length=max_len))
    states, queue = {None}, deque([None])
    while queue:
        t = queue.popleft()
        for k in (Fraction(0), Fraction(1), Fraction(2)):
            for ins, policy in ((True, True), (False, True), (False, False)):
                nxt = update(t, k, ins, Counter(), policy)
                if nxt not in states:
                    states.add(nxt)
                    queue.append(nxt)
    witness = Node(Fraction(1), 2, Node(Fraction(0), 0), Node(Fraction(2), 0))
    assert valid(witness) and ordered(witness) and witness not in states
    assert not {'insert single', 'insert double', 'delete single', 'delete double'} & fibonacci.keys()
    result = dict(counts=counts, original_branches=original, full_branches=full,
        fibonacci_branches=fibonacci, maxima=maxima,
        finite_universe_counterexample={'alphabet': [0, 1, 2], 'states_explored': len(states),
                                        'target': str(witness), 'reached': False})
    output = json.dumps(result, indent=2)
    output_path.write_text(output + '\n', encoding='utf-8', newline='\n')
    print(output)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('replay-results.json'))
    run(parser.parse_args().output)
