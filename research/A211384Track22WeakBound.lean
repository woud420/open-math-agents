import A211384Track22WeakThin

/-!
# The product at a binary first nonincrease is bounded by the lower quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def stopAt (b : Nat) := uniform b+threshold (price (uniform b) b)*2+4

theorem WeakPeak.binary_top (h : WeakPeak 2 q z) (hb : Q 2 z<b) :
    q*z<stopAt b := by
  have hi := h.before
  rw [Nat.mul_assoc] at hi
  exact Nat.lt_of_not_ge fun hx => hi.endpoint (by omega) hx
    (h.thin_top hb) (Nat.lt_of_le_of_lt h.weak hb)


theorem WeakPeak.odd_top (h : WeakPeak p q z) (hp : 3≤p) (hb : Q p z<b) :
    q*z<threshold b*threshold b := by
  have hh := h.pair.right.large
  have hz := h.base
  have hv := lt_index hh (by omega : 0<z)
  have hc : ¬IsPrime (q*z) := fun he =>
    (he.factors z (Nat.dvd_mul_left ..)).elim (by omega) (by omega)
  obtain ⟨r,x,hr,he,hx,hw⟩ := big_factor (by omega : 1<q*z) hc
  have hs := h.deleted hr (.inl (by omega)) hx he
  have hm := lt_index hr.large (by omega : 0<x)
  have hl : p*x<p*q*z := by
    rw [Nat.mul_assoc,he]
    exact Nat.mul_lt_mul_of_pos_left hm (by omega)
  have ht : x<threshold b := Nat.lt_of_not_ge fun he' =>
    Nat.not_lt_of_le (h.before.odd h.pair.left (by omega) b x he' hl)
      (Nat.lt_of_le_of_lt hs hb)
  exact Nat.lt_of_le_of_lt hw (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.le_of_lt ht))
    (Nat.mul_lt_mul_of_pos_right ht (by omega)))

def productLimit (b : Nat) := stopAt b+threshold b*threshold b

theorem WeakPeak.upper (h : WeakPeak p q z) (hb : Q p z<b) : q*z<productLimit b := by
  have hh := h.pair.left.large
  unfold productLimit
  by_cases he : p=2
  · subst p
    have := h.binary_top hb
    omega
  have := h.odd_top (by omega) hb
  omega

end A211384Rounding
#print axioms A211384Rounding.WeakPeak.binary_top
#print axioms A211384Rounding.WeakPeak.odd_top
#print axioms A211384Rounding.WeakPeak.upper
