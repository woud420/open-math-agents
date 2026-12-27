import A211384Track22RecoverShoreMass

/-!
# Selecting one large fall under a fourfold height bound
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem shore_peak (hz : 0 < z) (ht : z ≤ t) (hl : t ≤ 2*z)
    (he : a (2*t) ≤ 4*a (2*z)) (ha : 12*a z+12*z*k < a t) :
    ∃ i, z < i ∧ i ≤ t ∧ Q 2 i < Q 2 (i-1) ∧ a t ≤ 6*a i ∧ k < a i-a (i-1) := by
  have hh := (jump_cost hz (by decide : 0 < 2) ht).trans (Nat.mul_le_mul_right _ he)
  rw [Nat.mul_comm 4 (a (2*z)),Nat.mul_assoc] at hh
  have hv := Nat.le_of_mul_le_mul_left hh (positive (by omega))
  by_contra! hn
  have hu (i : ℕ) (hi : i ∈ Ioc z t) :
      badJump 2 i ≤ k+minorJump 2 (a t) i := by
    obtain ⟨hx,hy⟩ := mem_Ioc.mp hi
    rw [minorJump]
    split
    · rename_i he'
      by_cases hq : Q 2 i < Q 2 (i-1)
      · rw [badJump,if_pos hq,Nat.add_zero]
        exact hn i hx hy hq he'
      simp [badJump,hq]
    exact Nat.le_add_left ..
  have hw := sum_le_sum hu
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Ioc] at hw
  have hh' := (minor_sum 2 (a t) z t).1
  have hk := Nat.mul_le_mul_right k (show t-z ≤ z by omega)
  rw [Nat.mul_assoc 12 z] at ha
  omega

theorem SlowLoss.shore_cost (h : SlowLoss n z q)
    (ht : 4*t ≤ 3*q) (hi : i ≤ t) (hh : a t ≤ 6*a i) :
    Q 2 i*a t < 24*Q 2 z*a z := by
  have hz := h.high
  have hv := (term_mono (show 2*i ≤ 3*q/2 by omega)).trans_lt
    (h.first.slow_side h.prime (by omega) h.wide h.drop).2
  calc
    _ ≤ Q 2 i*(6*a i) := Nat.mul_le_mul_left _ hh
    _ = 6*a (2*i) := by rw [Nat.mul_left_comm,quot]
    _ < 6*(4*a (2*z)) := Nat.mul_lt_mul_of_pos_left hv (by decide)
    _ = _ := by rw [←quot];ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shore_peak
#print axioms A211384Rounding.LastFall.SlowLoss.shore_cost
