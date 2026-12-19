import A211384Track22EvenLowSquare

/-!
# Transport of the square to a product of two primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.even_low_transfer (h : Prior n) (hq : 20≤q) (hp : 12≤p)
    (hn : 2*(2*(p*q))<n) (hc : Q 2 (2*q)≤b)
    (hh : Q 2 (2*(p*q))≤b) (hs : a (2*q)≤b*a (2*q-2)) :
    Q 2 q^2≤b^5*Q 2 (p*q) := by
  have h₀ := Nat.mul_le_mul_right q hp
  have ha := h.even_low_square hq (by omega) hc hs
  have hb := h.tri_move (by decide : 0<3) (by decide) (by omega : 1<4*q)
    (by omega : 0<p*q) (by omega : 3*(p*q+4*q)≤2*(2*(p*q))) hn
  have ht := Nat.mul_le_mul_right (a (2*(p*q))) hh
  rw [quot,←quot 2 (p*q)] at ht
  rw [←Nat.mul_assoc b] at ht
  have he := Nat.le_of_mul_le_mul_right (Nat.le_trans hb ht) (positive (by omega))
  rw [Nat.pow_succ b 4,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ he)

theorem Prior.even_low_balance (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hl : 20≤p) (hk : p<q) (hn : 2*(2*(p*q))<n)
    (hc : Q 2 (2*(p*q))≤b) (hm : a (2*(p*q))≤b*modulus (2*(p*q)))
    (hs : a (2*q)≤b*a (2*q-2)) :
    Q 2 q≤b^6*Q 2 p := by
  have ht := Nat.le_trans (h.scale twoPrime (by omega : 1<2*q)
    (by omega : 0<p) (.inr (odd_prime_not_even hp (by omega)))
    (by rwa [Nat.mul_left_comm p])) (by rw [Nat.mul_left_comm p];exact hc : Q 2 (p*(2*q))≤b)
  have hh := h.even_low_transfer (by omega) (by omega) hn ht hc hs
  rw [Nat.pow_two] at hh
  have ha := square_cancel (q_pos (by decide : 0<2) (by omega : 0<q)) hh
    (three_upper twoPrime hp hq hm)
  rw [←Nat.pow_succ] at ha
  exact ha

theorem Prior.even_low_cut (h : Prior n) (hp : 1<p) (hq : 20≤q)
    (hn : 12*q<n) (hc : Q 2 (2*q)≤b) (hs : a (2*q)≤b*a (2*q-2))
    (hb : Q 2 q≤b^6*Q 2 p) (hk : 0<k) (ho : ¬2∣k) (hl : k*p≤2*q) :
    a (k*p)≤b^9*a (2*q/3) := by
  have ht := h.even_low_third hq hn hc hs (by omega : 3*(2*q/3)≤2*q) (by omega)
  have hi := Nat.mul_le_mul_right (a (2*q/3)) ht
  rw [quot] at hi
  have hh := Nat.le_trans (term_mono (by omega : q≤2*(2*q/3))) hi
  have ha := Nat.mul_le_mul_right (a (k*p)) (h.scale twoPrime hp hk (.inr ho) (by omega))
  have hu := Nat.mul_le_mul_right (a (2*q)) hc
  rw [quot] at ha hu
  have hv := Nat.le_trans ha (Nat.le_trans (term_mono (by omega : 2*(k*p)≤2*(2*q))) hu)
  have he := Nat.mul_le_mul hb hh
  rw [quot] at he
  apply Nat.le_of_mul_le_mul_left _ (q_pos (by decide : 0<2) (by omega : 0<p))
  apply Nat.le_trans hv
  apply Nat.le_trans (Nat.mul_le_mul_left b he)
  apply Nat.le_of_eq
  rw [show 9=1+(6+2) by decide,Nat.pow_add,Nat.pow_add b 6,Nat.pow_one]
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Prior.even_low_transfer
#print axioms A211384Rounding.Prior.even_low_balance
#print axioms A211384Rounding.Prior.even_low_cut
