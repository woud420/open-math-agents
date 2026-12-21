import A211384Track22FiniteGreedyOriginToll

/-!
# Common factors at incomparable steps cover the unassigned part of each multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originTollStep (z i : Nat) := ∏ u∈originPartners z i,Nat.gcd (multiplier i) (multiplier u)
def originAfter (b u : Nat) := residual (a u) b

theorem origin_toll_pos (hz : 0<z) (i : Nat) : 0<originTollStep z i := by
  apply Finset.prod_pos
  intro v hv
  exact Nat.gcd_pos_of_pos_right _ (mul_pos_of_step
    ((corner_row_iff hz).mp (Finset.mem_filter.mp hv).1).1)

theorem origin_toll_assign (hz : 0<z) (hi : 0< i) (hi₀ : i∣z)
    (hv : ∀ v∈l,v∣z) (hb : b∣originOtherCost z i*modulus i) :
    multiplier i∣originTollStep z i*originAssign l (originAfter b) i := by
  have h₁ : originPriorLcm l (originAfter b) i * b ∣ originOtherCost z i*modulus i := by
    obtain ⟨s,hs⟩ := hb
    rw [hs,Nat.mul_comm b s]
    apply Nat.mul_dvd_mul_right
    apply Finset.lcm_dvd
    intro v hm
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hm
    have hv' := Nat.pos_of_dvd_of_pos (hv v hm) hz
    rw [originAfter,residual_spec (positive hv'),Nat.mul_comm,←hs]
    exact origin_toll_single hz hi hi₀ (hv v hm) (fun h=>Nat.not_le_of_gt hl (Nat.le_of_dvd hv' h))
  have h₂ : multiplier i∣originOtherCost z i*originAssign l (originAfter b) i := by
    apply Nat.dvd_of_mul_dvd_mul_right (modulus_pos i)
    rw [multiplier_eq hi,Nat.mul_comm (originOtherCost z i),Nat.mul_assoc]
    apply Nat.dvd_trans _ (Nat.mul_dvd_mul_left _ h₁)
    rw [←Nat.mul_assoc,←residual_spec (positive hi)]
    exact (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive hi))).mp (Nat.dvd_refl _)
  exact Nat.dvd_trans (dvd_gcd_mul_of_dvd_mul h₂)
    (Nat.mul_dvd_mul_right (origin_gcd_prod _ _ _) _)

theorem origin_toll_bound (hi : 0< i)
    (hv : ∀ v,0<v → v< i → v∣i → v∈l ∨ a v∣b) :
    originAssign l (originAfter b) i∣multiplier i := by
  have hh : modulus i ∣ originPriorLcm l (originAfter b) i * b := by
    apply (part_spec ..).mpr
    intro v h₀ h₁ h₂
    rcases hv v h₀ h₁ h₂ with h|h
    · exact (residual_spec (positive h₀)).mp (Finset.dvd_lcm
        (f:=originAfter b) (Finset.mem_filter.mpr ⟨h,h₁⟩))
    exact Nat.dvd_mul_left_of_dvd h _
  rw [originAssign,originAfter,residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive hi)),
    residual_spec (positive hi),Nat.mul_assoc,←multiplier_eq hi]
  exact Nat.mul_dvd_mul_left _ hh

end A211384Rounding
#print axioms A211384Rounding.origin_toll_assign
#print axioms A211384Rounding.origin_toll_bound
