import A211384Track22FiniteGreedyOriginDiagonal

/-!
# A common power from a single chosen left divisor, diagonal on equal sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginAnchor (p q z d i b t w u v : Nat) :=
  IsPrime t ∧ 0<w ∧ b<t^w ∧ (p=q → u=v) ∧ u∣i ∧
  t^w∣residual (cornerRaw p q z u v) d ∧
  CornerSupply p z b (t^w) u ∧ CornerSupply q z b (t^w) v

theorem origin_anchor (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hu : CornerIndex z u) (hv : CornerIndex z v) (he : OriginInside p q i u v)
    (ht : IsPrime t) (hw : 0<w) (hb : 3≤b) (hw' : b<t^w)
    (hd : t^w∣originJoint p q z d u v) :
    ∃ x y, OriginAnchor p q z d i b t w x y := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have h₁ := Nat.dvd_trans hd (Nat.gcd_dvd_left ..)
  have h₂ := Nat.dvd_trans h₁ (residual_dvd ..)
  have h₃ := Nat.dvd_trans (Nat.dvd_trans hd (Nat.gcd_dvd_right ..))
    (corner_charge hp' hq' hu.1 hv.1)
  have h₄ := corner_supply hp hq hz hu hv hb hw' h₂ (Nat.dvd_trans h₃ (Nat.gcd_dvd_left ..))
  have h₅ := corner_supply hq hp hz hv hu hb hw' (by rwa [corner_link_swap])
    (Nat.dvd_trans h₃ (Nat.gcd_dvd_right ..))
  by_cases hh : p=q
  · subst q
    rcases origin_diagonal hp' hu.1 hv.1 ht h₁ with hd|hd
    · exact ⟨u,u,ht,hw,hw',fun _=>rfl,he.1,hd,h₄,h₄⟩
    exact ⟨v,v,ht,hw,hw',fun _=>rfl,he.2 rfl,hd,h₅,h₅⟩
  exact ⟨u,v,ht,hw,hw',fun h=>False.elim (hh h),he.1,h₁,h₄,h₅⟩

theorem OriginAnchor.part (h : OriginAnchor p q z d i b t w u v)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) :
    t^w∣residual (originFoot p q z i) d := by
  obtain ⟨_,_,_,he,hu,hd,h₁,h₂⟩ := h
  have hh := origin_raw_foot hp hq hz hi h₁.1 h₂.1 ⟨hu,fun hw=>by rwa [←he hw]⟩
  have hv := origin_foot_pos hp hq hz hi
  exact Nat.dvd_trans hd (corner_restrict (Nat.pos_of_dvd_of_pos hh hv) hv hh (Nat.dvd_refl _))

theorem OriginAnchor.raw (h : OriginAnchor p q z d i b t w u v) :
    t^w∣cornerRaw p q z u v :=
  Nat.dvd_trans h.2.2.2.2.2.1 (residual_dvd ..)

end A211384Rounding
#print axioms A211384Rounding.origin_anchor
#print axioms A211384Rounding.OriginAnchor.part
#print axioms A211384Rounding.OriginAnchor.raw
