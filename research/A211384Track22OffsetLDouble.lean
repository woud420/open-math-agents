import A211384Track22OffsetLTogether
import A211384Track22OffsetLSurvivor

/-!
# Polynomial range of exact doubling and tripling quotients, including earlier equalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
theorem Prior.offset_polynomial_flat (h : Prior (p*q*z)) (hz : 24≤z)
    (hm : 6*z≤b) (hb : 10000000000≤b)
    (h₁ : 4*b^600000≤p) (h₂ : 4*b^600000*u≤q) (hu : 0<u) (ho : ¬2∣u)
    (hl : Q p (q*z)≤Q p z) :
    Q 2 (u*z)=Q 2 z ∧ Q 3 (u*z)=Q 3 z := by
  obtain ⟨t,ht,hi,hd,hr⟩ := OffsetSieve.rough (by omega : 1<6*z) hm hb
  have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_of_lt ht)) (Nat.le_of_lt ht)
  rw [Nat.mul_assoc 4 _ ((b^100000)^3),←Nat.pow_two,←Nat.pow_mul,←Nat.pow_mul] at hv
  have hx : 2000*z≤b^100000 := by
    have hy := Nat.mul_le_mul (by omega : 2000≤b) (by omega : z≤b)
    rw [←Nat.pow_two] at hy
    exact Nat.le_trans hy (Nat.pow_le_pow_right (by omega) (by decide))
  exact h.offset_rough_flat hz hi ht hx
    (fun r hr' => hr r (Nat.prime_def.mpr ⟨hr'.large,hr'.factors⟩)) hd
    (Nat.le_trans hv h₁) (Nat.le_trans (Nat.mul_le_mul_right _ hv) h₂) hu ho hl

theorem Peak.offset_together (h : Peak p q z) (hz : 24≤z) (hl : p≤q)
    (hm : 6*z≤b) (hb : 10000000000≤b) (hp : 4*b^600000*u≤p)
    (hu : 0<u) (ho : ¬2∣u) :
    Q 2 (u*z)=Q 2 z ∧ Q 3 (u*z)=Q 3 z :=
  h.before.offset_polynomial_flat hz hm hb
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hu) hp)
    (Nat.le_trans hp hl) hu ho (Nat.le_of_lt h.loss)

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_polynomial_flat
#print axioms A211384Rounding.Peak.offset_together
