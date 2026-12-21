import A211384Track22FiniteGreedyOriginNineteenLimit

/-!
# Product interpolation through the repeated prime nineteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_nineteen_chain (h : Peak 19 19 z) (hz : 200≤z)
    (ha : a (z-1)^3<36*a z) :
    a (2*(z-1))^3*a (z-1)^4<36^3*a (19*z) := by
  let w := z-1
  let d := (19*z+2)/3
  let e := (19*z+20)/21
  have hw : z=w+1 := by unfold w;omega
  have hd : 19*z≤3*d ∧ 3*d<19*z+3 := by unfold d;omega
  have he : 19*z≤21*e ∧ 21*e<19*z+21 := by unfold e;omega
  apply origin_nineteen_pay _ h.origin_short_loss ha (positive (by omega))
  apply origin_nineteen_calc (C:=a (3*w)) (D:=a (6*w)) (F:=a (45*w))
    (G:=a (90*w)) (H:=a (177*w)) (I:=a d) (J:=a (9*d)) _ _ _ _ _ _ _
    (positive (by omega)) (term_mono (by omega)) (term_mono (by omega))
  · exact h.before.origin_short_product (by decide : 0<2) (by decide : 0<59)
      (by omega : 1<3*w) (.inr (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl
  · exact h.before.origin_short_product (by decide : 0<4) (by decide : 0<45)
      (by omega : 1<2*w) (.inr (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl
  · exact h.before.origin_short_product (by decide : 0<2) (by decide : 0<45)
      (by omega : 1<w) (.inr (by decide)) (by omega) le_rfl le_rfl (by omega) le_rfl
  · exact h.before.origin_short_product (by decide : 0<2) (by decide : 0<3)
      (by omega : 1<w) (.inr (by decide)) (by omega) le_rfl le_rfl (by omega) le_rfl
  · rw [Nat.pow_two]
    exact h.before.origin_short_product (by decide : 0<3) (by decide : 0<3)
      (by omega : 1<d) (.inl (by decide)) (by omega) hd.1 hd.1 (by omega) le_rfl
  · exact h.before.origin_short_product (by decide : 0<3) (by decide : 0<9)
      (by omega : 1<d) (.inl (by decide)) (by omega) hd.1 le_rfl (by omega) le_rfl
  rw [Nat.pow_two]
  exact h.before.origin_short_product (by decide : 0<7) (by decide : 0<7)
    (by omega : 1<e) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_nineteen_chain
