import A211384Track22Compress

/-!
# An explicit finite range at every fixed base of the first nonincrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def weakCap (z : Nat) :=
  let b := a (32*z)+1
  productLimit b+threshold b

theorem WeakPeak.finite (h : WeakPeak p q z) (hl : p≤q) (hz : z≤k) :
    q*z<weakCap k := by
  have h₀ := h.base
  let b := a (32*k)+1
  change q*z<productLimit b+threshold b
  by_cases he : p≤32
  · have hh := Nat.le_trans (bounded_transfer (p:=p) (by omega : 0<z) hz)
      (term_mono (Nat.mul_le_mul_right k he))
    have := h.upper (by omega : Q p z<b)
    omega
  obtain ⟨t,ht,hn,hd⟩ := h.before.prior.compress (by omega : 32≤p) (by omega) h₀ h.weak
  have hh := Nat.le_trans hd (Nat.le_trans (bounded_transfer (by omega) hz)
    (term_mono (Nat.mul_le_mul_right k (by decide : 16≤32))))
  have hs : t<threshold b := Nat.lt_of_not_ge fun hv =>
    Nat.not_lt_of_le (h.before.odd threePrime (by decide) b t hv hn) (by unfold b;omega)
  omega

theorem WeakPeak.finite_product (h : WeakPeak p q z) (hl : p≤q) (hz : z≤k) :
    p*q*z<weakCap k*weakCap k := by
  have hh := h.finite hl hz
  have := Nat.le_mul_of_pos_right q (by have := h.base;omega : 0<z)
  rw [Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : p≤weakCap k))
    (Nat.mul_lt_mul_of_pos_left hh (by omega))

theorem first_obstruction (h : ¬Prior n) (k : Nat) :
    ∃ p q z, WeakPeak p q z ∧ p≤q ∧ p*q*z<n ∧
      (k<z ∨ p*q*z<weakCap k*weakCap k) := by
  obtain ⟨p,q,z,hp,hl,hm⟩ := weak_peak_exists h
  refine ⟨p,q,z,hp,hl,hm,?_⟩
  by_cases he : k<z
  · exact .inl he
  exact .inr (hp.finite_product hl (by omega))

end A211384Rounding
#print axioms A211384Rounding.WeakPeak.finite
#print axioms A211384Rounding.WeakPeak.finite_product
#print axioms A211384Rounding.first_obstruction
