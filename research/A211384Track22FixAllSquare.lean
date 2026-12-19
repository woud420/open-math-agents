import A211384Track22FixFit

/-!
# Comparing prime quotients across a low grid
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_all_square (h : Prior n) (hf : FixPlan p k m)
    (hh : 1000*(p*p)≤q) (hr : p<r) (hn : 2*(p*(q*r))<n)
    (h₁ : Q 2 r≤b) (h₂ : Q 2 (p*r)≤b)
    (h₃ : Q 2 (q*r)≤b) (h₄ : Q 2 (p*(q*r))≤b) :
    Q p r^2≤b^(2*k+4)*Q p (q*r) := by
  let t := q*r
  let x := 2^k*(2*r)
  let y := 3*m*t+100*x
  obtain ⟨ht,hx,hy,hu⟩ := hf.fit hh hr
  have hk := hf.room
  have hi := Nat.pow_pos (by decide : 0<2) (n:=k)
  have hj := Nat.le_mul_of_pos_left (2*r) hi
  have h₅ := Nat.le_mul_of_pos_left r (by omega : 0<p)
  have h₆ := Nat.le_mul_of_pos_left (y+8*p) hi
  have h₇ : y<n := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right y (8*p))
    (Nat.le_trans h₆ hu)) hn
  have ha := h.fix_last hf.lower hf.upper (by omega : 1<2^k*(2*r))
    (by omega : 1000*(2^k*(2*r))≤q*r) h₇ h₃
  have hv := Nat.mul_le_mul_right r hk
  rw [Nat.mul_assoc] at hv
  obtain ⟨w,_,hw,hb⟩ := h.fix_dyadic_pack (by omega) hv ht hy hu hn h₂ h₃
  have hc := Nat.mul_le_mul_right (a (p*(q*r))) h₄
  rw [quot] at hc
  have hd := Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.le_trans
    (term_mono (by omega : w≤2*(p*(q*r)))) hc))
  have he := Nat.pow_le_pow_left (hf.split (by omega) h₁) 2
  rw [Nat.mul_pow,Nat.mul_pow] at he
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q*r))
  rw [Nat.mul_assoc (b^_),quot]
  apply Nat.le_trans (Nat.mul_le_mul_right _ he)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
  rw [Nat.mul_left_comm _ b]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd))
  rw [←Nat.mul_assoc (b^(2*k)),←Nat.pow_succ,←Nat.mul_assoc b,
    Nat.mul_comm b (b^_),←Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (b^2),
    ←Nat.pow_add]
  exact Nat.le_refl _

theorem Prior.fix_all_balance (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hr : IsPrime r) (hf : FixPlan p k m) (hh : 1000*(p*p)≤q) (hl : p<q)
    (hk : q<r) (hn : 2*(p*(q*r))<n) (hc : Q 2 (p*(q*r))≤b)
    (hm : a (p*(q*r))≤b*modulus (p*(q*r))) :
    Q p r≤b^(2*k+5)*Q p q := by
  have h₀ := hf.room
  have h₁ := Nat.pow_pos (by decide : 0<2) (n:=k)
  obtain ⟨_,h₂,_,h₄⟩ := odd_grid_low h hp hq hr (by omega) (by omega) hk hn hc
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have hx := Nat.le_trans (h.scale twoPrime (by omega : 1<q*r)
    (by omega : 0<p) (.inr (odd_prime_not_even hp (by omega))) hn) hc
  have he := h.fix_all_square hf hh (by omega) hn h₂ h₄ hx hc
  rw [Nat.pow_two] at he
  have ha := three_upper hp hq hr hm
  have hs := square_cancel (q_pos (by omega : 0<p) (by omega : 0<r)) he ha
  rw [←Nat.pow_succ] at hs
  exact hs

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_all_square
#print axioms A211384Rounding.Prior.fix_all_balance
