import A211384Track22FourOddPair

/-!
# Comparing two dyadic quotients with a common maximum
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fo_pair_dyadic (h : Prior n) (he : HighAt (2*t/3) d)
    (hz : 1<z) (hy : 1<y) (hx : 1000*(2^k*z)≤x) (ht : 2*x+10*(2^k*z)≤t)
    (hg : t+10*(2^k*z)≤3*x ∨ 3*x+10*(2^k*z)≤t)
    (hs : 8*(2^k*y)≤x) (hn : 2*t<n) (ha : Q 2 x≤b) (hb : Q 2 t≤b) :
    Q (2^k) (2*z)*Q (2^k) (2*y)≤(b^2*Q 2 d)^k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Q,Q,Nat.one_mul,Nat.one_mul,Nat.div_self (positive
      (by omega : 0<2*z)), Nat.div_self (positive (by omega : 0<2*y)),Nat.pow_zero]
    exact Nat.le_refl _
  | succ k ih =>
    have h₁ := Nat.le_mul_of_pos_left z (Nat.pow_pos (by decide : 0<2) (n:=k+1))
    have h₂ := Nat.le_mul_of_pos_left y (Nat.pow_pos (by decide : 0<2) (n:=k+1))
    have h₃ := Nat.mul_le_mul_right z (Nat.pow_le_pow_of_le (by decide : 1<2)
      (by omega : k≤k+1))
    have h₄ := Nat.mul_le_mul_right y (Nat.pow_le_pow_of_le (by decide : 1<2)
      (by omega : k≤k+1))
    have hu := ih (by omega) (by omega) (by omega) (by omega)
    obtain ⟨w,hw,hl,hh⟩ := h.fo_pair_fit (by omega) (by omega) (by omega : 90*(2^(k+1)*z)≤x) (by omega) (by omega) hs hn ha hb
    have hv := Nat.le_trans hh (Nat.mul_le_mul_left _ (he.best w hw (by omega)))
    have hm := Nat.mul_le_mul hv hu
    rw [Nat.pow_succ',Nat.mul_assoc 2 (2^k) z,Nat.mul_left_comm 2 (2^k)] at hm
    rw [Nat.mul_assoc 2 (2^k) y,Nat.mul_left_comm 2 (2^k) y] at hm
    rw [Nat.pow_succ',q_mul (Nat.pow_pos (by decide)) (by omega : 0<2*z),
      q_mul (Nat.pow_pos (by decide)) (by omega : 0<2*y),Nat.pow_succ' (m:=b^2*Q 2 d),
      Nat.mul_mul_mul_comm]
    exact hm

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_pair_dyadic
