import A211384Track22CofaceForwardPrice
import A211384Track22OriginTriple

/-!
# A single doubling quotient covers a near prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.forward_square (h : Prior n) (hn : w<n) (hi : 1< i)
    (hp : 1<p) (ho : ¬2∣p) (hl : p*(p*i)≤w) :
    Q p i^2*a i≤a w := by
  have ha := h.origin_join (Nat.zero_lt_of_lt hp) hi (Nat.zero_lt_of_lt hp)
    (.inl ho) (Nat.le_refl _) hl hn
  rwa [←quot p i,←Nat.mul_assoc,←Nat.pow_two] at ha

theorem Prior.forward_double (h : Prior n) (hn : w<n) (hi : 1< i)
    (hl : 6*i≤w) :
    Q 2 i^2*a i≤a w := by
  have ha := h.origin_join (by decide : 0<2) hi (by decide : 0<3)
    (.inr (by decide)) (by omega : 2*i≤3*i) (by omega : 2*(3*i)≤w) hn
  rwa [←quot 2 i,←Nat.mul_assoc,←Nat.pow_two] at ha

theorem Prior.forward_shift (h : Prior n) (hn : w<n) (hi : 1< i)
    (hu : 0<u) (ho : ¬2∣u) (hl : p≤2*u) (hv : 2*(u*u)*i≤w) :
    Q p i^2*a i≤Q 2 i*a w := by
  have hx := Nat.le_trans (Nat.mul_le_mul_right i hl)
    (Nat.le_of_eq (by ac_rfl : 2*u*i=u*(2*i)))
  have ha := h.product hu hu (by omega : 1<2*i) (.inl ho)
    (by rw [show u*(u*(2*i))=2*(u*u)*i by ac_rfl];omega)
  have ht := Nat.le_trans (Nat.mul_le_mul (term_mono hx) (term_mono hx))
    (Nat.le_trans ha (Nat.mul_le_mul_right _ (term_mono
      (by rw [show u*(u*(2*i))=2*(u*u)*i by ac_rfl];exact hv : u*(u*(2*i))≤w))))
  rw [←quot p i,←quot 2 i,←Nat.pow_two,Nat.mul_pow,Nat.pow_two (a i),←Nat.mul_assoc,
    Nat.mul_left_comm (a w),←Nat.mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_right ht (positive (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_square
#print axioms A211384Rounding.Prior.forward_double
#print axioms A211384Rounding.Prior.forward_shift
