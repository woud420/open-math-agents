import A211384Track22OffsetKTransfer

/-!
# One coprime comparison forces a reset with three distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FirstWeak.offset_nonpair (h : FirstWeak p q z) (hz : 3≤z)
    (hm : 0<m) (ht : t=2*m*z+1) (hp : 6*(2*m)*t≤p) (hq : 4*(2*m)*(z*t)≤q) :
    ∀ r s, IsPrime r → IsPrime s → t≠r*s := by
  intro r s hr hs he
  have hh := h.offset_four hz hm ht hp hq
  rw [Nat.mul_assoc 2 m] at ht
  have h₁ := Nat.le_mul_of_pos_left (m*z) (by decide : 0<2)
  have h₃ := Nat.le_mul_of_pos_right p (by have := h.pair.right.large;omega : 0<q)
  have h₄ := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
  have := Nat.mul_pos hm (by omega : 0<z)
  have h₅ := Nat.le_mul_of_pos_left t (Nat.mul_pos (by decide : 0<6)
    (Nat.mul_pos (by decide : 0<2) hm))
  have h₆ := A211384Rounding.offset_semi h.before.prior hr hs (he.symm.trans ht) (by omega)
  rw [←ht] at h₆
  exact Nat.not_le_of_lt hh.2 h₆

theorem FirstWeak.offset_before (h : FirstWeak p q z) (hz : 3≤z)
    (hk : 1<k) (ht : t=k*z+1) (hp : 6*k*t≤p) : t<p*q*z := by
  have hb := Nat.lt_trans h.base (lt_index hk (by omega))
  have h₁ := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 6 (by omega : 2≤k))
  have h₂ := Nat.le_mul_of_pos_right p (by have := h.pair.right.large;omega : 0<q)
  have h₃ := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
  omega

theorem FirstWeak.offset_coprime (h : FirstWeak p q z) (hz : 3≤z)
    (hm : 0<m) (ht : t=2*m*z+1) (hp : 6*(2*m)*t≤p) (hq : 4*(2*m)*(z*t)≤q)
    (hr : 1<r) (hd : r∣t) (hc : Nat.Coprime (Q (2*m) z) (Q r z)) :
    2*a (2*m*z)<a t ∧ a t=modulus t ∧ ThreeDistinct t := by
  have hk := Nat.lt_of_lt_of_le (by decide : 1<2) (Nat.le_mul_of_pos_right _ hm)
  have hh := h.offset_all hz hk ht hp hq hr hd
  rw [G,hc.gcd_eq_one,Nat.one_mul,Nat.one_mul] at hh
  have hb := Nat.lt_trans h.base (lt_index hk (by omega))
  have he := Nat.le_antisymm hh.2 (Nat.le_of_dvd (positive (by omega)) (modulus_dvd (by omega)))
  exact ⟨by omega,he,h.before.offset_reset_distinct (by omega) (h.offset_before hz hk ht hp)
    he (h.offset_nonpair hz hm ht hp hq)⟩

end A211384Rounding
#print axioms A211384Rounding.FirstWeak.offset_nonpair
#print axioms A211384Rounding.FirstWeak.offset_before
#print axioms A211384Rounding.FirstWeak.offset_coprime
