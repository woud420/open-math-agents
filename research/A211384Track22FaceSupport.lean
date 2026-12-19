import A211384Track22FaceChoose

/-!
# Prime divisors in the equality case for a preferred base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem small_support (hp : IsPrime p) (hq : IsPrime q) (hi : p≠q)
    (hc : ¬ThreeDistinct (p*q*x)) : cover p q x := by
  intro d hd hv
  obtain ⟨t,ht,ht'⟩ := prime_factor hd
  by_cases hh : p=t
  · exact .inl (hh.symm ▸ ht')
  by_cases hh' : q=t
  · exact .inr (hh'.symm ▸ ht')
  exact False.elim (hc ⟨p,q,t,hp,hq,ht,hi,hh,hh',Nat.dvd_trans
    (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..),
    Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..),
    Nat.dvd_trans ht' (Nat.dvd_trans hv (Nat.dvd_mul_left ..))⟩)

theorem FaceCase.pair_cover (k : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (hh : PreferThree p q (r*(s*x))) (hc : ¬ThreeDistinct (r*(s*x)))
    (he : a (p*q*x)=value p q x) : p≠q ∧ cover p q x := by
  have ha := (k.flat h he).2.2
  have hi : p≠q := by
    rintro rfl
    have ht := Nat.mul_lt_mul_of_pos_right (k.repeat_strict h)
      (A211384Rounding.positive (Nat.mul_pos (by have := h.pair.left.large;omega : 0<p)
        (by have := k.positive;omega : 0<x)))
    rw [quot,←Nat.mul_assoc p p x] at ht
    exact Nat.ne_of_lt ht he.symm
  exact ⟨hi,small_support h.pair.left h.pair.right hi (fun ht=>hc
    (hh _ _ _ ha (by ac_rfl) ht))⟩

theorem FaceCase.repeat_cover (k : FaceCase r q r s x) (h : Peak r q (r*(s*x)))
    (hh : PreferThree r q (r*(s*x))) (hc : ¬ThreeDistinct (r*(s*x))) (hi : r≠q) :
    cover r q x := by
  have hv := k.lt
  have he := (h.face_repeat k.left k.right (by omega) k.positive k.first).1
  apply small_support h.pair.left h.pair.right hi
  intro ht
  rw [Nat.mul_comm r q,Nat.mul_assoc q r] at ht
  exact hc (hh _ _ _ he (by ac_rfl) ht)

end A211384Rounding
#print axioms A211384Rounding.small_support
#print axioms A211384Rounding.FaceCase.pair_cover
#print axioms A211384Rounding.FaceCase.repeat_cover
