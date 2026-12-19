import A211384Track22FixBalance

/-!
# A bounded tripling quotient at separated primes in the eleven case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_eleven_placement (hq : 100≤q) (hl : 9*q≤r) :
    ∃ k, 0<k ∧ ¬2∣k ∧ r≤k*(2*q) ∧ 2*(k*(2*q))≤3*r := by
  obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by omega : 0<2*q) (by omega : 0<r)
  exact ⟨k,hk,ho,h₁,by omega⟩

theorem Prior.fix_eleven_away (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hh : 6000≤q) (hl : 9*q≤r)
    (hn : 2*(11*(q*r))<n) (hc : Q 2 (11*(q*r))≤b)
    (hm : a (11*(q*r))≤b*modulus (11*(q*r))) :
    a (22*r)≤b^8*a (9*r) := by
  obtain ⟨h₁,h₂,_,h₄⟩ := odd_grid_low h elevenPrime hq hr (by decide) (by omega) (by omega) hn hc
  have hi := Nat.mul_le_mul_right r hh
  have hj := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have hx := Nat.le_trans (h.scale twoPrime (by omega : 1<q*r)
    (by decide : 0<11) (.inr (by decide)) hn) hc
  have he := h.fix_square hr.large (by decide : 11≤11) (by decide) hi hn h₂ hx hc
  rw [Nat.pow_two] at he
  have ha := three_upper elevenPrime hq hr hm
  have hs := square_cancel (q_pos (by decide : 0<11) (by omega : 0<r)) he ha
  rw [←Nat.pow_succ] at hs
  obtain ⟨k,hk,ho,hu,hv⟩ := fix_eleven_placement (by omega) hl
  have ht := h.row (by decide : 0<6) hk (by omega : 1<2*q) (.inr ho) (by omega)
  have hu' := Nat.mul_le_mul_right (a q) h₁
  rw [quot] at hu'
  have hv' := Nat.mul_le_mul ht hu'
  rw [quot,Nat.mul_left_comm _ b,←Nat.mul_assoc _ (Q 6 (k*(2*q)))] at hv'
  have hw : Q 11 q≤b*Q 6 (k*(2*q)) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
    rw [quot]
    exact Nat.le_trans (term_mono (by omega)) hv'
  have hd := Nat.le_trans hs (Nat.mul_le_mul_left _ hw)
  have hg := Nat.mul_le_mul_left (Q 6 (k*(2*q))) (term_mono hu)
  rw [quot] at hg
  have hh' := Nat.mul_le_mul_right (a r) hd
  rw [quot,Nat.mul_assoc,Nat.mul_assoc] at hh'
  have h₅ := Nat.mul_le_mul_right (a (11*r)) h₄
  rw [quot,show 2*(11*r)=22*r by omega] at h₅
  have h₆ := Nat.le_trans hh' (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_trans hg (term_mono (by omega : 6*(k*(2*q))≤9*r)))))
  exact Nat.le_trans h₅ (Nat.le_trans (Nat.mul_le_mul_left b h₆)
    (Nat.le_of_eq (by rw [Nat.pow_succ b 7,Nat.pow_succ b 6];ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.fix_eleven_placement
#print axioms A211384Rounding.Prior.fix_eleven_away
