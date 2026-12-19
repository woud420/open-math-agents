import A211384Track22SevenClose

/-!
# Bounding the relative sevenfold quotients at close primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.close_ratio (h : Prior n) (hq : 1<q) (hr : 1<r)
    (hn : 2*(7*r)<n) (hc : Q 2 q≤b) (hh : Q 2 (7*r)≤b)
    (hw : close_windows q r) :
    a r*Q 7 q≤b^3*Q 7 r*a q := by
  obtain ⟨u,v,hu,hv,h₁,h₂,h₃,h₄,hs,ht,hl⟩ := hw
  have ha := h.close_one hu h₁ h₃ (by decide : 0<5) (by decide) (by omega) hc
  have hb := h.close_one hv h₂ h₄ (by decide : 0<9) (by decide) (by omega) hc
  have hd := close_pair hs ht hl hh
  have hm := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm] at hm
  have hj := Nat.mul_le_mul_right (a (7*q)) hm
  rw [Nat.mul_right_comm (Q 2 (5*u)*Q 2 (9*v))] at hj
  have hk := Nat.le_trans hj (Nat.mul_le_mul_right _ hd)
  rw [←quot 7 q,←quot 7 r] at hk
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<r))
    (positive (by omega : 0<q)))
  rw [Nat.pow_succ,Nat.pow_two]
  apply Nat.le_trans _ (Nat.le_trans hk _)
  · apply Nat.le_of_eq
    ac_rfl
  apply Nat.le_of_eq
  ac_rfl

theorem Prior.close_square (h : Prior n) (hq : 1<q) (hr : 1<r)
    (hn : 2*(7*r)<n) (hc : Q 2 q≤b) (he : Q 2 r≤b) (hh : Q 2 (7*r)≤b)
    (hw : close_windows q r) (hl : 7*q≤4*r) (hd : Q 2 (2*r)≤d) :
    Q 7 q*Q 7 q≤b^4*d*Q 7 r := by
  have ht := h.close_ratio hq hr hn hc hh hw
  have hi := Nat.mul_le_mul_right (a r) he
  rw [quot] at hi
  have hu := Nat.mul_le_mul hd hi
  rw [quot,show 2*(2*r)=4*r by omega] at hu
  have hy := Nat.le_trans (term_mono hl) hu
  have hv := Nat.mul_le_mul_right (Q 7 q) hy
  rw [←quot 7 q] at hv
  have hz := Nat.mul_le_mul_left (d*b) ht
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [Nat.pow_succ b 3]
  apply Nat.le_trans _ (Nat.le_trans hv (Nat.le_trans _ (Nat.le_trans hz _))) <;>
    apply Nat.le_of_eq <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Prior.close_ratio
#print axioms A211384Rounding.Prior.close_square
