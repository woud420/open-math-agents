import A211384Track22FaceCompare

/-!
# Necessary comparisons of earlier quotients at a two-prime base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

structure FaceCase (p q r s x : Nat) : Prop where
  left : IsPrime r
  right : IsPrime s
  lt : r<s
  positive : 1<x
  base : Face r s x
  first : Face r s (p*x)
  second : Face r s (q*x)
  top : modulus (p*q*(r*(s*x)))=L r s (p*(q*x))
  cancels : value p q (r*(s*x))*value p q x=value p q (r*x)*value p q (s*x)
  bound : Concentrated p q r s x

theorem Peak.face_case (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hi : r<s) (hx : 1<x) (hc : ¬ThreeDistinct (r*(s*x)))
    (ha : a (r*(s*x))=modulus (r*(s*x)))
    (hb : a (p*(r*(s*x)))=modulus (p*(r*(s*x))))
    (hd : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) : FaceCase p q r s x := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht := h.base
  have hu := hr.large
  have hv := hs.large
  have he : Face r s x := by
    have hh := pair_mod hu hv (by omega : 0<x)
    rw [Nat.mul_assoc] at hh
    rw [Face,ha]
    exact Nat.dvd_antisymm (offset_cover_pair hr hs (all_or_extra hr hs (by omega) hc)) hh
  have hf := he.lift h.pair.left hr hs (by omega) hc (by omega) hb
  have hg := he.lift h.pair.right hr hs (by omega) hc (by omega) hd
  have hm := lt_index hp (by omega : 0<r*(s*x))
  have hn := lt_index hq (by omega : 0<p*(r*(s*x)))
  rw [Nat.mul_left_comm q p,←Nat.mul_assoc p q] at hn
  have hn' := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<r*(s*x)))
  rw [←Nat.mul_assoc p q] at hn'
  have h₁ := (he.tie h.before hr hs (by omega) hx (by omega)).2.2.1
  have h₂ := (he.lift_eq h.before h.pair.left hr hs hx hc (by omega) hn hb).2.2.1
  have h₃ := (he.lift_eq h.before h.pair.right hr hs hx hc (by omega) hn' hd).2.2.1
  exact ⟨hr,hs,hi,hx,he,hf,hg,Face.top h.pair.left h.pair.right hr hs (by omega)
    hc (by omega) hf hg,face_value (by omega) (by omega) (by omega) h₁ h₂ h₃,
    h.face_compare hr hs (by omega) hx h₁ h₂ h₃⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.face_case
