import A211384Track22FiniteGreedyOriginWideStep

/-!
# The third and fourth multiples both gain a whole base jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_wide_coeff (hz : 200≤z) (hp : 23≤p) (ho : ¬2∣p)
    (hc : 2≤c) (he : c≤3) :
    ∃ u,0<u ∧ ¬2∣u ∧ 16*(c*u)≤15*p ∧ p*z≤u*((c+1)*(z-1)) := by
  obtain ⟨u,hu,ho',ha,hb⟩ := odd_above (by positivity : 0<199*(c+1))
    (by positivity : 0<200*p)
  refine ⟨u,hu,ho',?_,?_⟩
  · rcases (show c=2 ∨ c=3 by omega) with rfl|rfl
    · omega
    by_cases hs : u≤7
    · omega
    by_cases ht : u≤9 <;> omega
  have h₁ : p≤u*(c+1) := by
    rw [Nat.mul_left_comm] at ha
    omega
  have h₂ := Nat.mul_le_mul_right (z-200) h₁
  rw [Nat.mul_left_comm] at ha
  rw [←Nat.mul_assoc u,show z-1=199+(z-200) by omega,Nat.mul_add]
  conv_lhs => rw [show z=200+(z-200) by omega,Nat.mul_add]
  rw [Nat.mul_comm 200,Nat.mul_comm 199] at ha
  exact Nat.add_le_add ha h₂

theorem Peak.origin_wide_round (h : Peak p p z) (hz : 200≤z)
    (hp : 23≤p) (hc : 2≤c) (he : c≤3) :
    a z*a (c*(z-1))<a (z-1)*a ((c+1)*(z-1)) := by
  obtain ⟨u,hu,ho,h₁,h₂⟩ := origin_wide_coeff hz hp (odd_prime_not_even h.pair.left
    (by omega)) hc he
  have h₃ := Nat.mul_lt_mul_of_pos_right (h.origin_wide_step hz hp hu ho (by omega) he h₁ h₂)
    (positive (by omega : 0<z-1))
  rwa [Nat.mul_right_comm,quot,Nat.mul_comm,Nat.mul_comm _ (a (z-1))] at h₃

end A211384Rounding
#print axioms A211384Rounding.origin_wide_coeff
#print axioms A211384Rounding.Peak.origin_wide_round
