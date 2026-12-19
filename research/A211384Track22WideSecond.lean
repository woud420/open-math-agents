import A211384Track22WideOverlap

/-!
# The base modulus at the second peak recovers the opposite equality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem reset_face (hr : IsPrime r) (hs : IsPrime s) (hx : 0<x) (hi : r≠s)
    (hc : ¬ThreeDistinct (r*(s*x))) (ha : a (r*(s*x))=modulus (r*(s*x))) :
    Face r s x := by
  have ht := pair_mod hr.large hs.large hx
  rw [Nat.mul_assoc] at ht
  rw [Face,ha]
  exact Nat.dvd_antisymm (offset_cover_pair hr hs (all_or_extra hr hs hi hc)) ht

theorem opposite_from_second (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (hi : q≠s) (ht : ¬ThreeDistinct (q*(s*x)))
    (ha : a (q*(s*x))=modulus (q*(s*x)))
    (hb : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) :
    Q q (r*x)=Q q (r*(s*x)) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hv := hr.large
  have hw := hs.large
  have hz := h.base
  have hl := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<r*(s*x)))
  rw [←Nat.mul_assoc p q] at hl
  rw [Nat.mul_left_comm q r] at hb hl
  have he := reset_face h.pair.right hs (by omega : 0<x) hi ht ha
  have hu := (he.lift_eq h.before hr h.pair.right hs hx ht hi hl hb).2.2.1
  rwa [Nat.mul_left_comm r s,eq_comm]

theorem second_if_away (h : Peak p q (r*(s*x))) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 1<x) (hi : r≠s) (ho : p≠2 ∨ r≠2) (hn : p≠q)
    (he : Q p (s*x)=Q p (r*(s*x))) (hh : Peak p r (q*(s*x)))
    (ha : a (r*(s*x))=modulus (r*(s*x)))
    (hb : a (q*(r*(s*x)))=modulus (q*(r*(s*x))))
    (hm : PreferThree p q (r*(s*x))) (hc : ¬ThreeDistinct (r*(s*x)))
    (hp : ¬p∣x) (hq : ¬q∣s*x) :
    a (q*(s*x))≠modulus (q*(s*x)) := by
  intro hy
  have ht : ¬ThreeDistinct (q*(s*x)) := fun hw=>hc (hm _ _ _ hh (by ac_rfl) hw)
  have hv : q≠s := fun hv=>hq (by rw [hv];exact Nat.dvd_mul_right ..)
  have hf := opposite_from_second h hr hs hx hv ht hy hb
  have hw := (wide_support h hr hs hx hi ho (by omega) he hf ha hc).2.2.2
  exact hc (hm _ _ _ hw (by ac_rfl) (face_three h.pair.left h.pair.right hx hn hp
    (fun hd=>hq (Nat.dvd_trans hd (Nat.dvd_mul_left ..)))))

end A211384Rounding
#print axioms A211384Rounding.reset_face
#print axioms A211384Rounding.opposite_from_second
#print axioms A211384Rounding.second_if_away
