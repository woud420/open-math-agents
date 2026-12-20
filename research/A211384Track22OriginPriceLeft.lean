import A211384Track22OriginPrice

/-!
# The price estimate at a passing first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def PriceJump (p q z : Nat) :=
  4*slots p q z*Q p z*a (z-1)*(a (z-1)+2) <
    (a (z-1)+1+3*slots p q z)*Q p (q*z)*a z

theorem Peak.price_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) : PriceJump p q z := by
  have hc := h.crossing (by omega)
  have hb : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  let U := (test p q z).first (a (z-1)+2)
  have hu : 2*K p z≤U := by
    apply Nat.le_of_not_lt
    intro ht
    have := (h.step_first (by omega) (.inl hs) hf ht).1
    omega
  have ha : T p q z*ridgePrice (a (p*z-1)) (a (q*z-1)) (K p z) (K q z) U <
      G p q z*previousRow p q z*(U-K p z) := hs.2.1 hu
  have hx : a (p*z-1)<U*(a (z-1)+2) := step_side_above hp hb hg
  have h₁ : Q p (z-1)*a (z-1)≤a (p*z-1) := by
    rw [quot];exact term_mono (prev_index hc.hp h.base)
  have h₂ : Q q (z-1)*a (z-1)≤a (q*z-1) := by
    rw [quot];exact term_mono (prev_index hc.hq h.base)
  have h₃ : Q p (z-1)*Q q (z-1)*a (z-1)≤Q p (q*z)*Q q z*a z := by
    rw [Nat.mul_assoc (Q p (q*z)),quot,quot,←Nat.mul_assoc p q]
    exact Nat.le_trans (Nat.le_add_right ..) hc.previous_bound
  have h₄ := step_base_size (by omega : 26≤z)
  have h₅ := hc.hp
  have h₆ := hc.hq
  unfold PriceJump
  rw [reset_quotient hr] at h₃
  rw [reset_quotient hl]
  refine price_bound (by omega) hj (Nat.le_trans h₁ (Nat.le_of_lt hx))
    (by omega) hu ?_ h₃ (Nat.mul_pos (q_pos (by omega) (Nat.mul_pos
      (by omega) (by omega))) (positive (by omega)))
  rw [Nat.mul_assoc (G ..)] at ha
  refine area_scale hc.gpos hc.available (Nat.lt_of_le_of_lt ?_ (Nat.lt_of_lt_of_le ha ?_))
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_right _ h₁)))
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h.row_area hz (.inl hs) hf))

end A211384Rounding
#print axioms A211384Rounding.Peak.price_left
