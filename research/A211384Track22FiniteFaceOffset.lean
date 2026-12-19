import A211384Track22FaceOffset
import A211384Track22FiniteFace

/-!
# Earlier composite descent from offsets at the smaller base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Peak.face_offset_failure (h : Peak p q (r*(s*x))) (hr : Nat.Prime r) (ht : Nat.Prime s)
    (hi : r<s) (hx : 1<x) (hz : 26≤r*(s*x)) (hc : ¬ThreeDistinct (r*(s*x)))
    (hs : (test p q (r*(s*x))).oneSided (a (r*(s*x)-1)+2))
    (hk : 1<k) (hd : 1<d) (he : t=k*x+1) (hp : 6*k*t≤p*r) (hq : 4*k*(d*t)≤q*s)
    (hn : Q s (p*x)*Q r (q*x)*a t≤Q s x*Q r x*(Q k d*a x)) :
    FailedComposite p q (r*(s*x)) ∧ Earlier (p*q*(r*(s*x))) :=
  h.face_failure hr ht hi hx hz hc hs (fun f=>Nat.not_le_of_lt (f.offset h hk hd he hp hq) hn)

theorem Peak.face_square_failure (h : Peak r s (r*(s*x))) (hr : Nat.Prime r) (ht : Nat.Prime s)
    (hi : r<s) (hx : 1<x) (hz : 26≤r*(s*x)) (hc : ¬ThreeDistinct (r*(s*x)))
    (hs : (test r s (r*(s*x))).oneSided (a (r*(s*x)-1)+2))
    (hk : 1<k) (hd : 1<d) (he : t=k*x+1) (hp : 6*k*t≤r*r) (hq : 4*k*(d*t)≤s*s)
    (hn : a t≤Q k d*a x) : FailedComposite r s (r*(s*x)) ∧ Earlier (r*s*(r*(s*x))) :=
  h.face_failure hr ht hi hx hz hc hs (fun f=>Nat.not_le_of_lt (f.square_offset h hk hd he hp hq) hn)

end A211384Rounding
#print axioms A211384Rounding.Peak.face_offset_failure
#print axioms A211384Rounding.Peak.face_square_failure
