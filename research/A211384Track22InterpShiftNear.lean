import A211384Track22InterpSplit

/-!
# Two jump costs below nearby odd prime factors
-/
namespace A211384Rounding

variable {q r s x y z n w d i j k m : Nat}

theorem Prior.interp_jump_cost (h : Prior n) (hx : 1<x) (hr : 1<r) (hs : ¬2∣s)
    (hn : s*(r*x)<n) (he : Q s (r*x)=Q s x) :
    a (s*(r*x))*a ((r-1)*x) ≤ a (s*(r*x)-1)*a (r*x) := by
  have hh := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right (by omega : r-1<r) (by omega : 0<x)) (by omega : 0<s)
  have ht := h.interp_move (by omega : 0<s) hx (by omega : 0<r-1) (.inl hs) (by omega)
  rw [←quot s (r*x),he,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_trans ht (term_mono (by omega)))

theorem Prior.interp_jump_pair (h : Prior n) (hx : 1<x) (hr : 1<r) (hl : r<s)
    (ho : ¬2∣r) (ho' : ¬2∣s) (hn : r*(s*x)<n) (he : Q r (s*x)=Q r x)
    (hf : Q s (r*x)=Q s x) (hw : 1<w) (hd : w≤(r-1)*x) (hu : s*x≤k*w) :
    a (r*(s*x))^2≤a (r*(s*x)-1)^2*Q k w := by
  have h₁ := h.interp_jump_cost hx (by omega : 1<s) ho hn he
  have h₂ := h.interp_jump_cost hx hr ho' (by rwa [Nat.mul_left_comm]) hf
  rw [Nat.mul_left_comm s r] at h₂
  have h₃ : a (r*x)≤a ((s-1)*x) := term_mono (Nat.mul_le_mul_right _ (by omega))
  have ha := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hd)) h₂
  have hb := Nat.le_trans (Nat.mul_le_mul_left _ h₃)
      (Nat.le_trans h₁ (Nat.mul_le_mul_left _ (term_mono hu)))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<w))
  rw [Nat.mul_assoc,quot,Nat.pow_two,Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hb)

theorem Prior.interp_jump_move (h : Prior n) (hw : 1<w)
    (hj : 0<j) (hk : 0<k) (ho : ¬2∣k ∨ ¬2∣j)
    (hd : d≤j*w) (hu : k*(j*w)≤y) (hn : y<n)
    (ha : a z^2≤a (z-1)^2*Q k w) :
    a z^2*a d ≤ a (z-1)^2*a y := by
  have hh := h.interp_move hk hw hj ho (Nat.lt_of_le_of_lt hu hn)
  exact Nat.le_trans (Nat.mul_le_mul ha (term_mono hd))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.le_trans hh (term_mono hu)))

theorem Prior.interp_jump_pay (h : Prior (2*(r*(s*y)))) (hr : ¬2∣r)
    (hs : ¬2∣s) (hi : s<2*r) (hy : 1<y) (he : Q r (s*y)=Q r y)
    (ha : a z^2*a (r*y) ≤ a (z-1)^2*a ((2*s-1)*y)) :
    a z ≤ Q 2 (r*(s*y))*a (z-1) := by
  have hu : r*((2*s-1)*y)<2*(r*(s*y)) := by
    rw [Nat.mul_left_comm 2 r,←Nat.mul_assoc 2 s]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega)
      (by omega)) (by omega)
  have hv : s*(s*y)<2*(r*(s*y)) := by
    rw [←Nat.mul_assoc 2 r]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.mul_pos (by omega) (by omega))
  have h₁ := Nat.le_trans (h.interp_move (by omega : 0<r) hy (by omega : 0<2*s-1)
    (.inl hr) hu) (term_mono (Nat.le_of_lt hu))
  have h₂ := h.end_square hs hy (Nat.le_refl (s*y)) hv
  have h₃ := Nat.mul_le_mul_left (Q r y) ha
  rw [Nat.mul_left_comm (Q r y) (a (z-1)^2)] at h₃
  have h₄ := Nat.mul_le_mul (Nat.le_trans h₃ (Nat.mul_le_mul_left _ h₁)) h₂
  rw [←quot r y] at h₄
  have h₅ : a z^2*a (r*(s*y))^2*a y ≤
      (Q 2 (r*(s*y))*a (z-1))^2*a (r*(s*y))^2*a y := by
    refine Nat.le_trans ?_ (Nat.le_trans h₄ ?_)
    · rw [←quot r (s*y),he,Nat.pow_two (Q r y*_)]
      rw [Nat.pow_two (a (s*y))]
      exact Nat.le_of_eq (by ac_rfl)
    rw [←quot 2 (r*(s*y)),Nat.mul_pow,Nat.pow_two (Q 2 _),Nat.pow_two (a (r*(s*y)))]
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_not_lt
  intro hl
  have h₆ := Nat.pow_lt_pow_left hl (by decide : 2≠0)
  exact Nat.not_le_of_lt h₆ (Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right h₅ (positive (by omega)))
    (Nat.pow_pos (positive (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))))))

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_jump_cost
#print axioms A211384Rounding.Prior.interp_jump_pair
#print axioms A211384Rounding.Prior.interp_jump_move
#print axioms A211384Rounding.Prior.interp_jump_pay
