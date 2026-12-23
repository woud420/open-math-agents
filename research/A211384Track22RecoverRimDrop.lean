import A211384Track22RecoverRimHalf

/-!
# Bounds on the remaining half-index fall and the exact descent at equality
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.close_descent (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (ht : 2*t=3*z) (hz : 18 ≤ z)
    (he : ¬ (t+1).Prime) (hu : Q 2 t ≤ Q 2 (t+1)) : Earlier (t+2) := by
  have hh := ((h.close_half hc ht).2 hu).1
  exact ⟨t+1,by omega,by omega,he,by omega,by omega,by
    rw [←a_eq,←a_eq,Nat.add_sub_cancel];exact hh⟩

theorem FirstTilt.close_even (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (ht : 2*t=3*z) (hz : 18 ≤ z)
    (hl : z%4 = 2) (hu : Q 2 t ≤ Q 2 (t+1)) : Earlier (t+2) := by
  apply h.close_descent hc ht hz _ hu
  intro hp
  have := (Nat.dvd_prime hp).mp (by omega : 2 ∣ t+1)
  omega

theorem FirstTilt.close_drop (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (ht : 2*t=3*z) (hz : 18 ≤ z)
    (he : ¬ (t+1).Prime) (hg : ¬ Earlier (t+2)) :
    Q 2 (t+1) < Q 2 t ∧ a (t+1) < Q 2 t*modulus (t+1) ∧
    (Q 2 t-Q 2 (t+1))*a t+(nextJump z+1) =
      Q 2 (t+1)*(a (t+1)-a t) := by
  have hd : Q 2 (t+1) < Q 2 t := Nat.lt_of_not_ge
    (fun hu => hg (h.close_descent hc ht hz he hu))
  have ht' := crossing_limit (by decide : 0 < 2) (by omega : 3 ≤ t+1)
    (by rw [Nat.add_sub_cancel] : Q 2 t ≤ Q 2 (t+1-1)) hd
  refine ⟨hd,ht',?_⟩
  have := Nat.mul_le_mul_right (a t) hd.le
  have := close_half_exact ht hc
  rw [Nat.sub_mul,Nat.mul_sub]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.close_descent
#print axioms A211384Rounding.LastFall.FirstTilt.close_even
#print axioms A211384Rounding.LastFall.FirstTilt.close_drop
