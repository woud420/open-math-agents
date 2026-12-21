import A211384Track22FiniteOrbitFinalRun

/-!
# Fitting the two deletions whenever their product reaches twice the prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_final_round (hq : 300≤q) (hr : 1<r)
    (hl : r<s) (hm : s<q) (he : 2*q≤r*s) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧ q<u*r ∧ q<v*s ∧ 5*(u*v)≤4*q := by
  obtain ⟨u,hu,ho,h₁,h₂⟩ := odd_above (by omega : 0<r) (Nat.succ_pos q)
  obtain ⟨v,hv,h₃,h₄⟩ := ceil_mul (by omega : 0<s) (Nat.succ_pos q)
  refine ⟨u,v,hu,hv,ho,h₁,h₃,?_⟩
  have h₅ : 3≤r := by
    by_contra! hh
    have := Nat.mul_le_mul_right s (show r≤2 by omega)
    omega
  by_cases hs : q<2*s
  · have h₆ : v≤2 := by
      by_contra! hh
      have := Nat.mul_le_mul_right s (show 3≤v by omega)
      omega
    have h₇ := Nat.mul_le_mul_left (u-2) h₅
    rw [Nat.sub_mul,Nat.sub_mul] at h₇
    have h₈ := Nat.mul_le_mul_left u h₆
    omega
  have h₆ : 4≤r := by
    by_contra! hh
    have := Nat.mul_le_mul_right s (show r≤3 by omega)
    omega
  have h₇ : 24≤s := by
    by_contra! hh
    have := Nat.mul_le_mul (show r≤23 by omega) (show s≤23 by omega)
    omega
  have h₈ := Nat.mul_le_mul (by omega : u*r≤q+2*r) (by omega : v*s≤q+s)
  rw [Nat.mul_mul_mul_comm u r v s] at h₈
  have h₁₀ := Nat.mul_le_mul_left q he
  have h₁₁ := Nat.mul_le_mul_right (q*s) h₆
  have h₁₂ := Nat.mul_le_mul_right (q*r) h₇
  have h₁₃ := Nat.mul_le_mul_right (r*s) hq
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0<r) (by omega : 0<s))
  nlinarith only [h₈,h₁₀,h₁₁,h₁₂,h₁₃,Nat.zero_le (q*(r*s))]

end A211384Rounding
#print axioms A211384Rounding.orbit_final_round
