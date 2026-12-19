import A211384Track22OffsetLEnvelope
import A211384Track22OffsetLDouble

/-!
# Strict comparison in every polynomial range before a first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
theorem Prior.offset_rigid (h : Prior (p*q*z)) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*w≤q)
    (hq' : 0<q) (hl : Q p (q*z)≤Q p z) :
    OffsetFlat z w ∧ w*z < p*q*z := by
  have hh := Nat.mul_pos (by decide : 0<4) (Nat.pow_pos (by omega : 0<v) (n:=600000))
  refine ⟨fun u hu ho hw => h.offset_polynomial_flat hz hm hb hp
    (Nat.le_trans (Nat.mul_le_mul_left _ hw) hq) hu ho hl,?_⟩
  have ht := Nat.le_mul_of_pos_left w hh
  have hi := Nat.le_mul_of_pos_right 4 (Nat.pow_pos (by omega : 0<v) (n:=600000))
  have := lt_index (by omega : 1<p) hq'
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem Peak.offset_rigid (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*w≤q) :
    OffsetFlat z w ∧ w*z < p*q*z :=
  h.before.offset_rigid hz hm hb hp hq (by have := h.pair.right.large;omega) (Nat.le_of_lt h.loss)

theorem Peak.offset_product_order (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*(576*b^5)≤q)
    (hx : 0<x) (hy : 0<y) (hc : 1<c) (hd : 1<d)
    (hx' : x*z≤b) (hy' : y*z≤b) (hc' : c≤b) (hd' : d≤b)
    (hh : x*z*(y*z)<c*d)
    (hu : (¬2∣d) ∨ (∃ e, ¬2∣e ∧ (d=e*z ∨ d=2*(e*z)))) :
    a (x*z)*a (y*z)<a c*a d := by
  obtain ⟨hs,hl⟩ := h.offset_rigid hz hm hb hp hq
  exact hs.compare h.before h.base hx hy hc hd hx' hy' hc' hd' hh (Nat.le_refl _) hl hu

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_rigid
#print axioms A211384Rounding.Peak.offset_rigid
#print axioms A211384Rounding.Peak.offset_product_order
