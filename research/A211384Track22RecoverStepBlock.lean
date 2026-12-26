import A211384Track22RecoverStepResidue

/-!
# Both sides of the count over one complete residue block
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {J A B m : ℕ}

theorem step_strip (d : ℕ) (hj : 0 < J) (ha : A < m) :
    let S := ∑ i ∈ range d, if J*(A+m*i) < m*d then 1 else 0
    d ≤ J*S + J ∧ J*S ≤ d+J := by
  let T := (range d).filter (fun i => J*(A+m*i) < m*d)
  have hl : range (d/J) ⊆ T := by
    intro i hi
    have hh := mem_range.mp hi
    have h₁ := (Nat.mul_le_mul_left J (show i+1 ≤ d/J by omega)).trans
      (Nat.mul_div_le d J)
    have h₂ := Nat.mul_lt_mul_of_pos_left
      (show A+m*i < m*(i+1) by rw [Nat.mul_succ];omega) hj
    rw [Nat.mul_left_comm] at h₂
    exact mem_filter.mpr ⟨mem_range.mpr (hh.trans_le (Nat.div_le_self ..)),
      h₂.trans_le (Nat.mul_le_mul_left m h₁)⟩
  have hu : T ⊆ range (d/J+1) := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have hx := (Nat.mul_le_mul_left J (show m*i ≤ A+m*i by omega)).trans_lt hh
    rw [Nat.mul_left_comm] at hx
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le hj).mpr (by
        rw [Nat.mul_comm];exact (Nat.lt_of_mul_lt_mul_left hx).le)))
  have h₁ := Nat.mul_le_mul_left J (card_le_card hl)
  have h₂ := Nat.mul_le_mul_left J (card_le_card hu)
  rw [card_range] at h₁ h₂
  rw [Nat.mul_succ] at h₂
  have hh := Nat.div_add_mod d J
  have hv := Nat.mod_lt d hj
  dsimp only
  rw [←card_filter]
  change d ≤ J * #T + J ∧ J * #T ≤ d+J
  omega

theorem step_block (hd : 0 < d) (hm : 0 < m) (hj : 0 < J)
    (hc : d.Coprime B) (A : ℕ) :
    let S := ∑ i ∈ range d, if J*((A+m*B*i)%(m*d)) < m*d then 1 else 0
    d ≤ J*S+J ∧ J*S ≤ d+J := by
  let f := fun i => if J*(A%m+m*i) < m*d then 1 else 0
  have hh (i : ℕ) : (A+m*B*i)%(m*d)=A%m+m*((A/m+B*i)%d) := by
    rw [Nat.mul_assoc,Nat.mod_mul,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hm]
  have hu := step_perm (A:=A/m) hd hc f
  have he : (∑ i ∈ range d, if J*((A+m*B*i)%(m*d)) < m*d then 1 else 0) =
      ∑ j ∈ range d, f j := by
    refine Eq.trans (sum_congr rfl ?_) hu
    intro i _
    rw [hh]
  dsimp only
  rw [he]
  exact step_strip d hj (Nat.mod_lt _ hm)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_strip
#print axioms A211384Rounding.LastFall.step_block
