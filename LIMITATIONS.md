# Model boundaries and open questions

- Release claims use a finite strict rational-key search tree with temporary keys available in its open search intervals. A fixed three-key alphabet already defeats one legal target.
- The restricted model uses successful insertions and deletion of current rank-zero leaves with rotation-free repair. The full model permits both predecessor and successor replacement and matches the basic HST bottom-up rules. The claims do not extend to top-down or modified deletion rules by implication.
- The two worst shortest distances have equal asymptotic order. For an individual target, the full distance is at most its restricted distance. Equality at individual targets is not proved.
- The fixed original construction has both a sharp worst peak and a sharp worst length. The problem of minimizing live-node peak over all scripts and then taking the worst target still lacks a matching bound.
- One complete call counts as one operation. Live tree size and call count do not measure key bit complexity, materialized script space, program generation time, or implementation heap use.
- Lean verifies relational update semantics and construction witnesses. The Python program independently replays finite inputs. An equivalence theorem with a separate executable implementation is not part of the candidate.
- The numerical symbols in the main bounds are explanatory approximations of exact constants. Finite replay data are evidence about the stated sample, not premises of the asymptotic proofs.
- The public record of the Ahona thesis is available. Its full text was inaccessible during preparation, limiting comparisons to its abstract and metadata.
