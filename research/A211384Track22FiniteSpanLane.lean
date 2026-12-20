import A211384Track22FiniteSpanLayout

/-!
# A short interval forced by the two rectangles
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanSection (d a b c : Nat) :=
  0<a ∧ 2≤b ∧ 13*c≤d ∧ 3*c≤4*b ∧
  ((d≤150*b ∧ c≤2*a) ∨ (d≤15*b ∧ c≤3*a ∧ 5*c≤6*b) ∨
   (d≤900*b ∧ c≤2*a ∧ 5*c≤6*b))

theorem Prior.span_section (h : Prior n) {i j l : Nat}
    (hi : SpanSection d i j l) (_hh : 6≤d) (hn : d<2*n)
    (hn' : i<n) (hb : 6*w≤a i) (hw : ThirdRange n d (w^2*d^3) 900)
    (hu : a i*a j<w*a l) : SmallerFour n d (w^2*d^3) := by
  obtain ⟨_,hj,hl,h₁,h₂⟩ := hi
  have he : j≤l := Nat.le_of_not_lt fun hf=>Nat.not_lt_of_ge (Nat.mul_le_mul
    (by omega : w≤a i) (term_mono (Nat.le_of_lt hf))) hu
  have hv := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (by omega : w≤2*w))
  obtain ⟨z,hz,hz',hz''⟩ := lane_modulus hj he hb (by omega) hv
  have hs : w*z*z^2≤w^2*d^3 := by
    rw [Nat.mul_assoc,Nat.mul_comm z (z^2),←Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_left (by omega) _)
  have ht := Nat.le_trans (Nat.le_mul_of_pos_right (w*z)
    (Nat.pow_pos (by omega : 0<z) (n:=2))) hs
  have hf := Nat.le_trans (Nat.mul_le_mul_left (w*z)
    (Nat.le_self_pow (by decide : 2≠0) z)) hs
  have ha := Nat.lt_of_lt_of_le hz'' (Nat.mul_le_mul_right _ ht)
  by_cases h₃ : 5*z≤6*j ∧ z≤2*i
  · have hm := h.ratio_four (by omega) h₃.2 h₃.1 (by omega) (hw z (by omega) (by omega)).1 ha
    exact ⟨z,i,j,by omega,by omega,by omega,by omega,.inl h₃.2,
      by omega,by omega,hm,ha⟩
  rcases h₂ with hh|hh|hh
  · have hg := hw.step (by omega : d≤150*z) (by omega : z≤d) (m:=6)
    obtain ⟨y,r,s,hy,hy',hd,he,ho,hr,ht,ha,hx⟩ := h.tenths_down (by omega) (by omega)
      (by omega) (by omega) (by omega) (hg.weaken hf (Nat.le_refl _)) hz''
    exact ⟨y,r,s,by omega,by omega,hd,he,ho,hr,ht,ha,
      Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_right _ hf)⟩
  · have hg := hw.step (by omega : d≤15*z) (by omega : z≤d) (m:=60)
    obtain ⟨y,r,s,hy,hy',hd,he,ho,hr,ht,ha,hx⟩ := h.third_down (by omega) (by omega)
      (by omega) (by omega) (by omega) (hg.weaken hs (Nat.le_refl _)) hz''
    exact ⟨y,r,s,by omega,by omega,hd,he,ho,hr,ht,ha,
      Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_right _ hs)⟩
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.span_section
