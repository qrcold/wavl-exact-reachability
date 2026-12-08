import WAVLTree.LateWindowFamilySize

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def centeredWords (p : ℝ) (n m : Nat) : Finset (List Bool) :=
  (binaryWords n m).filter (centeredWordFrom p 0)

def centeredGoodMass (p : ℝ) (n m : Nat) : ℝ :=
  ∑ w∈centeredWords p n m,centeredWordProbability p w

/-- A positive net increment gives that many cyclic cuts, in either
orientation of the actual two-increment source path. -/
theorem centeredWords_many_rotations (p : ℝ) (hp1 : p≤1) (n m K : Nat)
    (hK : (K:ℝ)≤p*n-m) : K*n.choose m≤n*(centeredWords p n m).card := by
  let all := binaryWords n m
  let good := centeredWords p n m
  let fiber (w : List Bool) := (range n).filter (fun i => centeredWordFrom p 0 (w.rotate i))
  have enough (w : List Bool) (hw : w∈all) : K≤(fiber w).card := by
    obtain ⟨hl,hc⟩ := (binaryWords_mem n m w).mp hw
    let l := w.map (fun b => if b then p-1 else p)
    have total : (K:ℝ)*1≤l.sum := by
      change (K:ℝ)*1≤centeredWordBalance p w
      rw [centeredWordBalance_count,hl,hc]
      linarith only [hK]
    have bounded : ∀ x∈l,x≤(1:ℝ) := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith only [hp1]
    obtain ⟨I,sub,card,valid⟩ := list_positive_cuts l K 1 (by norm_num) total bounded
    have subset : I⊆fiber w := by
      intro i hi
      apply mem_filter.mpr
      refine ⟨?_,?_⟩
      · simpa only [l,List.length_map,hl] using sub hi
      · intro j hj
        have jb : j≤l.length := by simpa only [l,List.length_map,List.length_rotate] using hj
        have h := valid i hi j jb
        simpa only [l,centeredWordBalance,List.map_rotate,List.map_take,zero_add] using h
    rw [←card]
    exact card_le_card subset
  have each (i : Nat) : (all.filter (fun w => centeredWordFrom p 0 (w.rotate i))).card≤good.card := by
    have sub : ((all.filter (fun w => centeredWordFrom p 0 (w.rotate i))).image (fun w => w.rotate i))⊆good := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨ha,hg⟩ := mem_filter.mp hw
      have props := (binaryWords_mem n m w).mp ha
      apply mem_filter.mpr
      refine ⟨(binaryWords_mem n m _).mpr ⟨?_,?_⟩,hg⟩
      · simpa only [List.length_rotate] using props.1
      · exact ((w.rotate_perm i).count_eq true).trans props.2
    have card := card_le_card sub
    rwa [card_image_of_injective _ (List.rotate_injective i)] at card
  calc
    K*n.choose m=∑ _w∈all,K := by simp [all,binaryWords_card,Nat.mul_comm]
    _ ≤ ∑ w∈all,(fiber w).card := sum_le_sum enough
    _ = ∑ i∈range n,(all.filter (fun w => centeredWordFrom p 0 (w.rotate i))).card := by
      simp only [fiber,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _i∈range n,good.card := sum_le_sum (fun i _ => each i)
    _ = n*good.card := by simp

theorem centeredGoodMass_card (p : ℝ) (n m : Nat) :
    centeredGoodMass p n m=((centeredWords p n m).card:ℝ)*p^m*(1-p)^(n-m) := by
  have each (w : List Bool) (hw : w∈centeredWords p n m) :
      centeredWordProbability p w=p^m*(1-p)^(n-m) := by
    obtain ⟨len,count⟩ := (binaryWords_mem n m w).mp (mem_filter.mp hw).1
    have total := bool_count_total w
    have falseCount : w.count false=n-m := by omega
    rw [centeredWordProbability_counts,count,falseCount]
  unfold centeredGoodMass
  rw [sum_congr rfl each]
  simp only [sum_const,nsmul_eq_mul]
  ring

theorem centeredGoodMass_rotation_lower (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n m K : Nat)
    (hK : (K:ℝ)≤p*n-m) :
    (K:ℝ)*((n.choose m:ℝ)*p^m*(1-p)^(n-m))≤(n:ℝ)*centeredGoodMass p n m := by
  have counted := centeredWords_many_rotations p hp1 n m K hK
  have countedR : (K:ℝ)*(n.choose m:ℝ)≤(n:ℝ)*((centeredWords p n m).card:ℝ) := by exact_mod_cast counted
  have weight : 0≤p^m*(1-p)^(n-m) := mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)
  have paid := mul_le_mul_of_nonneg_right countedR weight
  rw [centeredGoodMass_card]
  nlinarith only [paid]

theorem centeredBinomial_sqrt_lower {p : ℝ} (hp : criticalOrientation p) (n m : Nat)
    (mp : 0<m) (mn : m<n) (C : ℝ) (window : ((m:ℝ)-p*n)^2≤C*n) :
    criticalBinomialLowerConstant C≤(n.choose m:ℝ)*p^m*(1-p)^(n-m)*Real.sqrt (n:ℝ) := by
  have residual : 0<n-m := by omega
  rcases hp with rfl | rfl
  · have sumN : m+(n-m)=n := by omega
    have sumR : (m:ℝ)+((n-m:Nat):ℝ)=n := by exact_mod_cast sumN
    have bound := criticalBinomialMass_sqrt_lower m (n-m) mp residual C (by rw [sumR]; exact window)
    simpa only [criticalBinomialMass,sumN,sumR] using bound
  · have sumN : (n-m)+m=n := by omega
    have sumR : ((n-m:Nat):ℝ)+(m:ℝ)=n := by exact_mod_cast sumN
    have subtract : ((n-m:Nat):ℝ)=(n:ℝ)-m := Nat.cast_sub (by omega)
    have reflected : (((n-m:Nat):ℝ)-criticalTheta*((n-m:Nat)+m:ℝ))^2≤C*((n-m:Nat)+m:ℝ) := by
      rw [sumR,subtract]
      nlinarith only [window]
    have bound := criticalBinomialMass_sqrt_lower (n-m) m residual mp C reflected
    unfold criticalBinomialMass at bound
    rw [sumN,sumR,Nat.choose_symm (by omega)] at bound
    simpa only [sub_sub_cancel,mul_comm,mul_left_comm,mul_assoc] using bound

theorem centeredGoodMass_sqrt_lower {p : ℝ} (hp : criticalOrientation p) (n m K : Nat)
    (mp : 0<m) (mn : m<n) (C : ℝ) (window : ((m:ℝ)-p*n)^2≤C*n)
    (hK : (K:ℝ)≤p*n-m) :
    (K:ℝ)*criticalBinomialLowerConstant C≤
      (n:ℝ)*Real.sqrt (n:ℝ)*centeredGoodMass p n m := by
  have pb := criticalOrientation_bounds hp
  have rotation := centeredGoodMass_rotation_lower p pb.1.le pb.2.le n m K hK
  have scaled := mul_le_mul_of_nonneg_right rotation (Real.sqrt_nonneg (n:ℝ))
  have ordinary := mul_le_mul_of_nonneg_left (centeredBinomial_sqrt_lower hp n m mp mn C window)
    (Nat.cast_nonneg K)
  nlinarith only [scaled,ordinary]

end
end WAVLTree
