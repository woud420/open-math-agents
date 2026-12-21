import A211384Track22FiniteGreedyOriginBranchBounds

/-!
# A retained contribution is shared only with incomparable retained multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originBranchElse (D : Nat→Nat) (z i : Nat) := ∏ u∈originPartners z i,D u

theorem origin_branch_single (D : Nat→Nat) (hz : 0<z) (hi : 0< i) (hi₀ : i∣z) (hu : u∣z) (hn : ¬i∣u) :
    originBranch D u ∣ originBranchElse D z i*originBranchMod D i := by
  have hu' := Nat.pos_of_dvd_of_pos hu hz
  have hd : Nat.gcd i u∣u := Nat.gcd_dvd_right ..
  have hi' : Nat.gcd i u∣i := Nat.gcd_dvd_left ..
  have hh : Nat.gcd i u< i :=
    Nat.lt_of_le_of_ne (Nat.le_of_dvd hi hi') (fun h=>hn (by rw [h] at hd;exact hd))
  have he : u.divisors \ (Nat.gcd i u).divisors⊆originPartners z i := by
    intro v hv
    obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp hv
    have hd' := (Nat.mem_divisors.mp hv).1
    have ht := Nat.dvd_trans hd' hu
    have hn' : ¬i∣v := fun h=>hn (Nat.dvd_trans h hd')
    have hm : ¬v∣i := fun h=>hv' (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd h hd',(Nat.gcd_pos_of_pos_left _ hi).ne'⟩)
    by_cases hx : v=z
    · subst v
      exact False.elim (hn' hi₀)
    exact Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
      ⟨ht,Nat.lt_of_le_of_ne (Nat.le_of_dvd hz ht) hx⟩,hn',hm⟩
  apply Nat.dvd_trans (origin_branch_interval D hu' hd)
  exact Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ he)
    ((origin_branch_spec hi).mp (Nat.dvd_refl _) _ (Nat.gcd_pos_of_pos_left _ hi) hh hi')

def originBranchCharge (D : Nat→Nat) (z i : Nat) := ∏ u∈originPartners z i,Nat.gcd (D i) (D u)
def originBranchAfter (D : Nat→Nat) (b u : Nat) := residual (originBranch D u) b

theorem OriginStrip.charge_pos (h : OriginStrip D c) (hz : 0<z) (i : Nat) : 0<originBranchCharge D z i := by
  apply Finset.prod_pos
  intro v hv
  exact Nat.gcd_pos_of_pos_right _ (h.pos
    ((corner_row_iff hz).mp (Finset.mem_filter.mp hv).1).1)

theorem OriginStrip.branch_assign (h : OriginStrip D c) (hz : 0<z) (hi : 0< i) (hi₀ : i∣z)
    (hv : ∀ v∈l,v∣z) (hb : b∣originBranchElse D z i*originBranchMod D i) :
    D i∣originBranchCharge D z i*originAssign l (originBranchAfter D b) i := by
  have h₁ : originPriorLcm l (originBranchAfter D b) i * b ∣ originBranchElse D z i*originBranchMod D i := by
    obtain ⟨s,hs⟩ := hb
    rw [hs,Nat.mul_comm b s]
    apply Nat.mul_dvd_mul_right
    apply Finset.lcm_dvd
    intro v hm
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hm
    have hv' := Nat.pos_of_dvd_of_pos (hv v hm) hz
    rw [originBranchAfter,residual_spec (h.term hv'),Nat.mul_comm,←hs]
    exact origin_branch_single D hz hi hi₀ (hv v hm) (fun h=>Nat.not_le_of_gt hl (Nat.le_of_dvd hv' h))
  have h₂ : D i∣originBranchElse D z i*originAssign l (originBranchAfter D b) i := by
    apply Nat.dvd_of_mul_dvd_mul_right (h.modulus hi)
    rw [origin_branch_mul D i,Nat.mul_comm (originBranchElse D z i),Nat.mul_assoc]
    apply Nat.dvd_trans _ (Nat.mul_dvd_mul_left _ h₁)
    rw [←Nat.mul_assoc,←residual_spec (h.term hi)]
    exact (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) (h.term hi))).mp (Nat.dvd_refl _)
  exact Nat.dvd_trans (dvd_gcd_mul_of_dvd_mul h₂)
    (Nat.mul_dvd_mul_right (origin_gcd_prod _ _ _) _)

theorem OriginStrip.branch_bound (h : OriginStrip D c) (hi : 0< i)
    (hv : ∀ v,0<v → v< i → v∣i → v∈l ∨ originBranch D v∣b) :
    originAssign l (originBranchAfter D b) i∣D i := by
  have hh : originBranchMod D i ∣ originPriorLcm l (originBranchAfter D b) i * b := by
    apply (origin_branch_spec hi).mpr
    intro v h₀ h₁ h₂
    rcases hv v h₀ h₁ h₂ with he|he
    · exact (residual_spec (h.term h₀)).mp (Finset.dvd_lcm
        (f:=originBranchAfter D b) (Finset.mem_filter.mpr ⟨he,h₁⟩))
    exact Nat.dvd_mul_left_of_dvd he _
  rw [originAssign,originBranchAfter,residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) (h.term hi)),
    residual_spec (h.term hi),Nat.mul_assoc,←origin_branch_mul D i]
  exact Nat.mul_dvd_mul_left _ hh

end A211384Rounding
#print axioms A211384Rounding.origin_branch_single
#print axioms A211384Rounding.OriginStrip.branch_assign
#print axioms A211384Rounding.OriginStrip.branch_bound
