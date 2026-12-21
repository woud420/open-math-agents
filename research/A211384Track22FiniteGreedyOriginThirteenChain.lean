import A211384Track22FiniteGreedyOriginThirteenLimit

/-!
# The full chain for the repeated prime thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_short_product (h : Prior n) (hu : 0<u) (hv : 0<v) (hx : 1<x)
    (ho : ¬2∣u ∨ ¬2∣v) (hl : u*(v*x)<n) (ha : i≤u*x) (hb : j≤v*x)
    (hc : u*(v*x)≤r) (hd : x≤s) : a i*a j≤a r*a s :=
  le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb))
    (le_trans (h.product hu hv hx ho hl) (Nat.mul_le_mul (term_mono hc) (term_mono hd)))

theorem Peak.origin_thirteen_chain (h : Peak 13 13 z) (hz : 100≤z)
    (ha : a (z-1)^3<36*a z) :
    a (2*(z-1))*a (z-1)^6<36^3*a (13*z) := by
  let w := z-1
  let d := (13*z+2)/3
  let e := (13*z+4)/5
  let f := (13*z+14)/15
  have hw : z=w+1 := by unfold w;omega
  have hd : 13*z≤3*d ∧ 3*d<13*z+3 := by unfold d;omega
  have he : 13*z≤5*e ∧ 5*e<13*z+5 := by unfold e;omega
  have hf : d≤5*f ∧ 5*f≤d+4 := by unfold f d;omega
  apply origin_thirteen_pay _ h.origin_short_loss (term_mono (by omega)) ha (positive (by omega))
  apply origin_thirteen_cost (T:=a d) (E:=a (56*w)) (D:=a (23*w)) (C:=a (3*w))
    (F:=a (83*w)) _ _ _ _ _ _ (term_mono (by omega)) (positive (by omega))
  · rw [Nat.pow_two]
    exact h.before.origin_short_product (by decide : 0<3) (by decide : 0<3)
      (by omega : 1<d) (.inl (by decide)) (by omega) hd.1 hd.1 (by omega) le_rfl
  · rw [Nat.pow_two]
    exact h.before.origin_short_product (by decide : 0<5) (by decide : 0<5)
      (by omega : 1<f) (.inl (by decide)) (by omega) hf.1 hf.1 (by omega) (by omega)
  · rw [Nat.pow_two]
    exact h.before.origin_short_product (by decide : 0<5) (by decide : 0<5)
      (by omega : 1<e) (.inl (by decide)) (by omega) he.1 he.1 (by omega) (by omega)
  · exact h.before.origin_short_product (by decide : 0<2) (by decide : 0<23)
      (by omega : 1<w) (.inr (by decide)) (by omega) le_rfl le_rfl (by omega) le_rfl
  · exact h.before.origin_short_product (by decide : 0<3) (by decide : 0<56)
      (by omega : 1<w) (.inl (by decide)) (by omega) le_rfl le_rfl (by omega) le_rfl
  exact h.before.origin_short_product (by decide : 0<2) (by decide : 0<83)
    (by omega : 1<w) (.inr (by decide)) (by omega) le_rfl le_rfl (by omega) le_rfl

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_short_product
#print axioms A211384Rounding.Peak.origin_thirteen_chain
