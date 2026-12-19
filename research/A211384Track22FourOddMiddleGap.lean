import A211384Track22FourOddSquarefree

/-!
# Bounding the middle ratio as the second prime grows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fo_middle_gap (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r s, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      7≤p → p<q → q<r → r<s → w≤q → 2*(p*(q*(r*s)))<n →
      Q 2 (p*(q*(r*s)))≤b → a (p*(q*(r*s)))≤c*modulus (p*(q*(r*s))) →
      r<1000*(p*p)*q := by
  obtain ⟨l,hl⟩ := hg.four_odd_least b c
  obtain ⟨u,hu⟩ := hg.fo_double (b+c)
  obtain ⟨v,hv⟩ := hg.fo_separate (b+c) (4*l+9)
  refine ⟨1000*(l*l)+u+v,?_⟩
  intro n p q r s h hp hq hr hs hh hi hj hk ht hn hc hm
  apply Nat.lt_of_not_ge
  intro he
  have hm' := Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega : c≤b+c))
  have hw := hl n _ _ _ _ h hp hq hr hs hi hj hk hn hc hm
  have ha := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.le_of_lt hw) (Nat.le_of_lt hw))
  have hf := h.fo_grid hp hq hr hs hh hi hj hk hn (by omega : Q 2 (p*(q*(r*s)))≤b+c)
  have h₁ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₂ := Nat.le_mul_of_pos_left s (by omega : 0<q)
  have h₃ := Nat.mul_le_mul_left p (Nat.le_mul_of_pos_left (q*s) (by omega : 0<r))
  rw [Nat.mul_left_comm r q] at h₃
  have h₄ := Nat.mul_le_mul_left p h₂
  have hgap := hu n p r s h hs hh (by omega) hk (by omega) (by omega)
    hf.one hf.two hf.three hf.four
  have h₅ := Nat.mul_le_mul_left q hgap
  rw [Nat.mul_add,Nat.mul_left_comm q 2,Nat.mul_comm q 3] at h₅
  obtain ⟨k,m,hd⟩ := fix_plan (by omega : 5≤p)
  have h₆ := hd.index_le
  have h₇ := hf.balance h hp hq hr hs hi hj hk hd (by omega) he hm'
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<r)) hf.one
  exact Nat.not_le_of_lt (hv n p (q*r) (q*s) h hp hh (by omega) (by omega) (by omega)
    (by omega) hf.five hf.six hf.nine) (Nat.le_trans h₇ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right hb (by omega))))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fo_middle_gap
