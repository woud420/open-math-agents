import A211384Track22OffsetLSevenBorder

/-!
# A four thirds estimate at the upper end of the medium interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seven_cube_upper (h : Prior n) (hp : 61≤p) (hp' : p≤67)
    (hy : 10000≤y) (hu : 6*z≤p*y) (hw : 10*y≤z) (hn : 2*(p*z)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b) (_hh : Q 2 z≤b) (hg : Q 2 (p*z)≤b) :
    Q p y^4≤b^15*Q p z^3 := by
  let d := (p*y+4)/5
  let e := (p*y+2)/3
  have hd : p*y≤5*d ∧ 5*d≤p*y+4 := by unfold d;omega
  have he : p*y≤3*e ∧ 3*e≤p*y+2 := by unfold e;omega
  have h₁ := Nat.mul_le_mul_right y hp
  have h₂ := Nat.mul_le_mul_right y hp'
  have h₃ := Nat.mul_le_mul_left p hw
  rw [Nat.mul_left_comm] at h₃
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (p*y)) hf
  have hv := Nat.mul_le_mul_right (a (p*z)) hg
  rw [quot] at ha hb hv
  have h₄ := h.product (by decide : 0<5) (by decide : 0<5)
    (by omega : 1<d) (.inl (by decide)) (by omega)
  have h₅ := h.product (by decide : 0<3) (by decide : 0<16)
    (by omega : 1<e) (.inl (by decide)) (by omega)
  have h₆ := h.product (by decide : 0<7) (by decide : 0<7)
    (by omega : 1<2*y) (.inl (by decide)) (by omega)
  have h₇ : a d*a z≤b^2*(a (p*y)*a y) := by
    rw [Nat.pow_two,←Nat.mul_mul_mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : d≤7*(2*y)))
      (term_mono (by omega : z≤7*(2*y)))) (Nat.le_trans h₆
      (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) hb) ha))
  have h₈ : a (p*y)*a (5*(5*d))≤b*a (p*z)*a e :=
    Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : p*y≤3*e)) (term_mono (by omega))) (Nat.le_trans h₅
      (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega)) hv)))
  have h₉ : a (p*y)^3*a z≤b*a (p*z)*a e*(b^2*(a (p*y)*a y)) := by
    rw [Nat.pow_succ' (m:=a (p*y)),Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul (term_mono hd.1) (term_mono hd.1)) h₄)))
    rw [←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₈))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h₇
  have h₁₀ := Nat.pow_le_pow_left h₉ 3
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow (b*a (p*z))] at h₁₀
  have he' := h.off_seven_border hp hp' hy (by omega) hc hf
  have h₁₁ := Nat.le_trans h₁₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he'))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<y)) (n:=4))
  rw [←Nat.mul_pow,quot]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<z)) (n:=3))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (positive (by omega : 0<p*y)) (n:=5))
  rw [←Nat.mul_assoc,←Nat.pow_add,show (5+4:Nat)=3*3 by decide,Nat.pow_mul,
    Nat.mul_right_comm (b^15),Nat.mul_assoc _ (Q p z^3),←Nat.mul_pow (Q p z),quot]
  apply Nat.le_trans h₁₁
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul b 2,Nat.mul_pow]
  have hp' := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hc
  apply Nat.le_trans _ (Nat.mul_le_mul_left (a (p*y)^5)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp' (by decide : 12≤15)))))
  rw [show 12=3+3+2*3 by decide,Nat.pow_add,Nat.pow_add,show 5=2+3 by decide,Nat.pow_add,
    Nat.pow_succ (a y) 3, show 2*3=3+3 by decide, Nat.pow_add b 3 3]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.le_refl]

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seven_cube_upper
