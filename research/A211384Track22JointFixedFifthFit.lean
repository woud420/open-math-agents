import A211384Track22JointFixedFifth

/-!
# Placements after a fifth for the middle ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_fifth_product (h : Prior n) (hy : 10000≤y) (hn : 2*(p*y)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b)
    (hi : 0 < i) (hj : 0<j) (ho : ¬2∣i ∨ ¬2∣j) (hv : 1<v)
    (hv' : v≤2*y) (h₁ : e ≤ i*v) (h₂ : z≤j*v) (h₃ : i*(j*v)≤2*(p*y)) :
    a e*a z≤b^3*(a (p*y)*a y) := by
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (p*y)) hf
  have hp := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<y)) hc
  rw [quot] at ha hb
  apply Nat.le_trans (Nat.mul_le_mul (term_mono h₁) (term_mono h₂))
  apply Nat.le_trans (h.product hi hj hv ho (by omega))
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (term_mono h₃) hb)
    (Nat.le_trans (term_mono hv') ha))
  rw [Nat.mul_mul_mul_comm,←Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))

theorem Prior.fixed_fifth_first (h : Prior n) (hy : 10000≤y)
    (hp : 41*y≤p*y) (hu : z≤11*y)
    (hn : 2*(p*y)<n) (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b) (hh : Q 2 z≤b)
    (he : e≤2*z) :
    a e*a z≤b^3*(a (p*y)*a y) := by
  let v := (11*y+6)/7
  have hv : 11*y≤7*v ∧ 7*v≤11*y+6 := by unfold v;omega
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (p*y)) hf
  have hd := Nat.mul_le_mul_right (a z) hh
  rw [quot] at ha hb hd
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono he) hd))
  rw [Nat.mul_assoc,Nat.pow_succ' (m:=b),Nat.mul_assoc b,Nat.pow_two,
    ←Nat.mul_mul_mul_comm]
  apply Nat.mul_le_mul_left
  have ht := term_mono (by omega : z≤7*v)
  apply Nat.le_trans (Nat.mul_le_mul ht ht)
  apply Nat.le_trans (h.product (by decide : 0<7) (by decide : 0<7)
    (by omega : 1<v) (.inl (by decide)) (by omega))
  exact Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) hb)
    (Nat.le_trans (term_mono (by omega)) ha)

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_fifth_product
#print axioms A211384Rounding.Prior.fixed_fifth_first
