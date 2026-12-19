import A211384Track22FixHalf

/-!
# Uniform exclusion when the middle prime is bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fix_transfer (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hs : 11≤p) (hl : p<q) (hk : q<r)
    (hn : 2*(p*(q*r))<n) (hc : Q 2 (p*(q*r))≤b)
    (hm : a (p*(q*r))≤b*modulus (p*(q*r))) :
    ∃ z, q*r≤z ∧ 4*z≤3*(p*(q*r)) ∧ a (2*(p*(q*r)))≤b^3*Q p q*a z := by
  obtain ⟨_,hx,_,_⟩ := odd_grid_low h hp hq hr (by omega) (by omega) hk hn hc
  obtain ⟨z,hz,he,hu⟩ := h.fix_place hs (by omega) (by omega) hn hx
  have ha := Nat.mul_le_mul_right (a (q*r)) (three_upper hp hq hr hm)
  rw [quot, Nat.mul_assoc b,Nat.mul_assoc (Q p q)] at ha
  have hb := Nat.le_trans ha (Nat.mul_le_mul_left b (Nat.mul_le_mul_left (Q p q) hu))
  have hh := Nat.mul_le_mul_right (a (p*(q*r))) hc
  rw [quot] at hh
  refine ⟨z,hz,he,?_⟩
  apply Nat.le_trans (Nat.le_trans hh (Nat.mul_le_mul_left b hb))
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem AboveTwo.fix_small (hg : AboveTwo) (b c k : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r →
      11≤p → p<q → q<r → q≤k →
      2*(p*(q*r))<n → Q 2 (p*(q*r))≤b → a (p*(q*r))≤c*modulus (p*(q*r)) → r<w := by
  obtain ⟨w,hw⟩ := hg ((b+c)^3*a (k*k)) 8 3 (by decide) (by decide)
  refine ⟨w,?_⟩
  intro n p q r h hp hq hr hs hl hj hk hn hc hm
  apply Nat.lt_of_not_ge
  intro ht
  obtain ⟨z,hz,he,hu⟩ := h.fix_transfer hp hq hr hs hl hj hn
    (by omega : Q 2 (p*(q*r))≤b+c) (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega)))
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have hh := Nat.le_trans (bounded_transfer (p:=p) (by omega : 0<q) hk)
    (term_mono (Nat.mul_le_mul_right k (by omega : p≤k)))
  have hv := Nat.le_trans hu (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
  rw [Nat.mul_assoc] at hv
  exact Nat.not_le_of_lt (hw z (2*(p*(q*r))) (by omega) (by omega))
    (by rw [Nat.mul_assoc];exact hv)

end A211384Rounding
#print axioms A211384Rounding.Prior.fix_transfer
#print axioms A211384Rounding.AboveTwo.fix_small
