import A211384Track22CofaceSlowDeletion
import A211384Track22FiniteCofaceSlowPlainCube

/-!
# The exceptional factor with its cancelled part and the full slot power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_cancel {U V R F G J M : Nat}
    (h₁ : F*G*U^i≤(V*R)^i) (h₂ : J*R<M*U) (hi : 0< i) (hf : 0<F) (hg : 0<G) :
    F*G*J^i<(V*M)^i := by
  apply Nat.lt_of_mul_lt_mul_right (a:=R^i)
  calc
    _ = F*G*(J*R)^i := by rw [Nat.mul_pow];ring
    _ < F*G*(M*U)^i := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left h₂ (by omega)) (Nat.mul_pos hf hg)
    _ = M^i*(F*G*U^i) := by rw [Nat.mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = _ := by rw [Nat.mul_pow,Nat.mul_pow];ring

theorem Peak.slow_retained (h : Peak p q (r*x)) (hp : 60≤p) (hq : 60≤q)
    (hz : 24≤r*x) (hr : 1<r) (hx : 1<x) (hi : p≤2^i) :
    cofaceFree p (r*x) x*G p r x*slots p q (r*x)^i<
      (Q 3 (r*x)*multiplier (p*q*(r*x)))^i := by
  have ha := h.slow_deletion hp hq hz hr hx hi
  have h₀ : 0< i := by by_contra! he;rw [show i=0 by omega,Nat.pow_zero] at hi;omega
  exact slow_cancel ha (origin_slots_upper (h.crossing (by omega))) h₀
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos (by omega) (by omega))))
    (Nat.gcd_pos_of_pos_left _ (q_pos (by omega) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.slow_cancel
#print axioms A211384Rounding.Peak.slow_retained
