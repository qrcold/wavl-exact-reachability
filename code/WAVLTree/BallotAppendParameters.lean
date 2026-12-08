import WAVLTree.BinomialMassBounds

namespace WAVLTree
noncomputable section

/-- A plainly sufficient block length, not an optimized certificate. -/
def ballotAppendLength (B : Nat) : Nat := 10000*B^2
def ballotAppendRights (B : Nat) : Nat :=
  ⌊criticalTheta*(ballotAppendLength B:ℝ)⌋₊+2*B

theorem ballotAppend_block (B : Nat) (bp : 0<B) :
    0<ballotAppendRights B ∧ ballotAppendRights B<ballotAppendLength B ∧
      (ballotAppendLength B:ℝ)/20≤ballotAppendRights B ∧
      (ballotAppendLength B:ℝ)/20≤ballotAppendLength B-ballotAppendRights B ∧
      (ballotAppendRights B-criticalTheta*(ballotAppendLength B:ℝ))^2≤ballotAppendLength B := by
  let q := ballotAppendLength B
  let k := ballotAppendRights B
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have Br : (1:ℝ)≤B := by exact_mod_cast bp
  have qr : (q:ℝ)=10000*(B:ℝ)^2 := by simp [q,ballotAppendLength]
  have qp : (0:ℝ)<q := by rw [qr]; positivity
  have grow : (B:ℝ)≤(B:ℝ)^2 := by nlinarith
  have small : 2*(B:ℝ)≤(q:ℝ)/1000 := by nlinarith
  have floorLo := Nat.lt_floor_add_one (criticalTheta*(q:ℝ))
  have floorHi := Nat.floor_le (mul_nonneg tp.le qp.le)
  have lower : criticalTheta*(q:ℝ)+2*B-1<(k:ℝ) := by
    dsimp [k,ballotAppendRights]
    push_cast
    dsimp [q] at floorLo
    linarith
  have upper : (k:ℝ)≤criticalTheta*(q:ℝ)+2*B := by
    dsimp [k,ballotAppendRights]
    push_cast
    dsimp [q] at floorHi
    linarith
  have thLo := mul_lt_mul_of_pos_right criticalTheta_bounds.1 qp
  have thHi := mul_lt_mul_of_pos_right criticalTheta_bounds.2 qp
  have interior : (q:ℝ)/20≤k ∧ (k:ℝ)<(q:ℝ)/4 := by constructor <;> nlinarith
  have kp : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith [interior.1])
  have kq : k<q := by exact_mod_cast (show (k:ℝ)<q by nlinarith [interior.2])
  have complement : (q:ℝ)/20≤(q:ℝ)-k := by nlinarith [interior.2]
  have delta0 : (0:ℝ)≤k-criticalTheta*q := by nlinarith
  have delta2 : (k-criticalTheta*(q:ℝ))^2≤4*(B:ℝ)^2 := by nlinarith only [delta0,upper]
  change 0<k ∧ k<q ∧ (q:ℝ)/20≤k ∧ (q:ℝ)/20≤(q:ℝ)-k ∧ _
  exact ⟨kp,kq,interior.1,complement,by nlinarith only [delta2,qr]⟩

theorem ballotAppend_total (n m B : Nat) (bp : 0<B)
    (creditLo : (B:ℝ)-1≤criticalTheta*n-m) (creditHi : criticalTheta*n-m<B) :
    m≤n ∧ criticalTheta*((n+ballotAppendLength B:Nat):ℝ)<(m+ballotAppendRights B:Nat) ∧
      m+ballotAppendRights B<n+ballotAppendLength B ∧
      ((n+ballotAppendLength B:Nat):ℝ)/20≤(m+ballotAppendRights B:Nat) ∧
      ((n+ballotAppendLength B:Nat):ℝ)/20≤
        ((n+ballotAppendLength B:Nat):ℝ)-(m+ballotAppendRights B:Nat) := by
  let q := ballotAppendLength B
  let k := ballotAppendRights B
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have Br : (1:ℝ)≤B := by exact_mod_cast bp
  have qr : (q:ℝ)=10000*(B:ℝ)^2 := by simp [q,ballotAppendLength]
  have qp : (0:ℝ)<q := by rw [qr]; positivity
  have grow : (B:ℝ)≤(B:ℝ)^2 := by nlinarith
  have small : 2*(B:ℝ)≤(q:ℝ)/1000 := by nlinarith
  have floorLo := Nat.lt_floor_add_one (criticalTheta*(q:ℝ))
  have floorHi := Nat.floor_le (mul_nonneg tp.le qp.le)
  have lower : criticalTheta*(q:ℝ)+2*B-1<(k:ℝ) := by
    dsimp [k,ballotAppendRights]
    push_cast
    dsimp [q] at floorLo
    linarith
  have upper : (k:ℝ)≤criticalTheta*(q:ℝ)+2*B := by
    dsimp [k,ballotAppendRights]
    push_cast
    dsimp [q] at floorHi
    linarith
  have nTheta := mul_le_mul_of_nonneg_right (show criticalTheta≤1 by linarith [criticalTheta_bounds.2])
    (show (0:ℝ)≤n by positivity)
  have mn : m≤n := by exact_mod_cast (show (m:ℝ)≤n by linarith)
  have Npos : (0:ℝ)<n+q := by positivity
  have thLo := mul_lt_mul_of_pos_right criticalTheta_bounds.1 Npos
  have thHi := mul_lt_mul_of_pos_right criticalTheta_bounds.2 Npos
  have negative : criticalTheta*(n+q:ℝ)<m+k := by nlinarith
  have totalUpper : (m+k:ℝ)<(n+q:ℝ)/4 := by nlinarith
  have less : m+k<n+q := by exact_mod_cast (show (m+k:ℝ)<n+q by nlinarith)
  change m≤n ∧ criticalTheta*↑(n+q)<↑(m+k) ∧ m+k<n+q ∧ ↑(n+q)/(20:ℝ)≤↑(m+k) ∧
    ↑(n+q)/(20:ℝ)≤↑(n+q)-↑(m+k)
  push_cast
  exact ⟨mn,negative,less,by nlinarith,by nlinarith⟩

end
end WAVLTree
