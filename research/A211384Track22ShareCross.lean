import A211384Track22SharePrice

/-!
# Both side prices are constrained by the same relative loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.price_pair (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2))
    (hb : (G p q z-H p q z)*b≤G p q z)
    (hp : a (p*z)=modulus (p*z)) (hq : a (q*z)=modulus (q*z)) :
    b*b*a (z-1)<a z := by
  have hz := h.hz
  have ht := top_bound h.hp h.hq hz h.drop
  have hu := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left ht _)) hb
  have h₁ := h.share_price hs hu
  have hv := h.swap.share_price (share_swap hs) (b:=b)
    (by unfold T G C L;unfold T G C L at hu
        rw [Nat.mul_comm q p,Nat.gcd_comm,Nat.lcm_comm];exact hu)
  rw [←reset_quotient hp] at h₁
  rw [←reset_quotient hq] at hv
  have hw := Nat.mul_le_mul_right (a (z-1)) (Nat.mul_le_mul h₁ hv)
  have he : Q p (z-1)*Q q (z-1)*a (z-1)<Q p z*Q q z*a z := by
    have hh := h.previous_bound
    have := (value_top (by have := h.hq;omega) (by omega)).mp h.drop
    rw [value,←quot q z,←Nat.mul_assoc] at this
    omega
  rw [Nat.mul_mul_mul_comm b, Nat.mul_comm (b*b),Nat.mul_assoc] at hw
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hw he)

theorem Prior.price_base (h : Prior n) (hz : 3≤z) (hn : 6*z<n)
    (he : Q 2 (3*z)=Q 2 z) : a z≤Q 3 z*Q 3 z*a (z-1) := by
  have hv := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<z-1) (.inr (by decide)) (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : z≤2*(z-1)))
    (term_mono (by omega : z≤3*(z-1)))) hv
  have hb := term_mono (by omega : 2*(3*(z-1))≤2*(3*z))
  have hh : Q 2 z ≤ Q 3 z := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [quot,quot]
    exact term_mono (by omega)
  rw [←quot 2 (3*z),he,←quot 3 z,←Nat.mul_assoc (Q 2 z)] at hb
  have hi := Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))
  have := Nat.le_trans ha (Nat.mul_le_mul_right _ hi)
  rw [Nat.mul_right_comm (Q 3 z*Q 3 z)] at this
  exact Nat.le_of_mul_le_mul_right this (positive (by omega))

theorem Peak.share_dichotomy (h : Peak p q z) (hz : 3≤z)
    (hs : share p q z (a (z-1)+2))
    (hb : (G p q z-H p q z)*Q 3 z≤G p q z)
    (hn : 6*z<p*q*z) (he : Q 2 (3*z)=Q 2 z) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hc := h.crossing hz
  apply hc.one_side hs
  rintro ⟨hu,hv⟩
  exact Nat.not_lt_of_ge (h.before.price_base hz hn he) (hc.price_pair hs hb hu hv)

theorem Peak.rough_failure (h : Peak p q z) (hz : 24≤z)
    (ht : 1<t) (hh : t<b^3) (hb : 2000*z≤b)
    (hr : ∀ r, IsPrime r → r∣t → b<r) (hd : 6*z∣t-1)
    (h₁ : 4*t*t≤p) (h₂ : 4*t*t*3≤q)
    (hs : share p q z (a (z-1)+2)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hv := Nat.le_mul_of_pos_right (4*t) (by omega : 0<t)
  have hw := Nat.le_mul_of_pos_right p (by have := h.pair.right.large;omega : 0<q)
  have hn := Nat.mul_lt_mul_of_pos_right (by omega : 6<p*q) (by omega : 0<z)
  have hx := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
  have he := (h.before.offset_rough_flat hz ht hh hb hr hd h₁ h₂
    (by decide) (by decide) (Nat.le_of_lt h.loss)).1
  apply h.share_dichotomy (by omega) hs _ hn he
  have hi := h.before.offset_rough_price hz ht hh hb hr (by omega)
  obtain ⟨m,hm⟩ := hd
  have hu := Nat.pos_of_mul_pos_left (by omega : 0<6*z*m)
  have ha : t=6*m*z+1 := by rw [Nat.mul_right_comm 6 m z];omega
  have hl := Nat.mul_le_mul_left (6*m) hz
  rw [Nat.mul_comm _ 24] at hl
  apply Nat.le_of_lt (h.offset_price (by omega) (by omega : 1<6*m) ha _ _ hi)
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 6*(6*m)≤4*t)) h₁
  rw [←Nat.mul_assoc, Nat.mul_assoc 4 (6*m) z]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : 6*m*z≤t)))
    (by omega)

end A211384Rounding
#print axioms A211384Rounding.Crossing.price_pair
#print axioms A211384Rounding.Prior.price_base
#print axioms A211384Rounding.Peak.share_dichotomy
#print axioms A211384Rounding.Peak.rough_failure
