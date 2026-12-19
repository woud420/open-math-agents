import A211384Track22JointTailEvery

/-!
# Eliminating an earlier semiprime using a high doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_extra (h : Prior n) (hq : 20≤q) (hr : 7≤r) (hn : 2*(q*r)<n)
    (hd : 1<d) (hh : 8*d≤q) : Q 2 d*(a q*a r)≤3*a (2*(q*r)) := by
  obtain ⟨k,hk,ho,hl,hu⟩ := odd_above (by omega : 0<d) (by omega : 0<q)
  obtain ⟨j,hj,ho',hl',hu'⟩ := odd_above (by decide : 0<2) (by omega : 0<2*(k*d))
  let i := (r+1)/2
  have hi : r≤2*i ∧ 2*i≤r+1 := by unfold i;omega
  have hm : j*(i*2)≤2*(q*r) := by
    have hv := Nat.mul_le_mul (by omega : 3*(j*2)≤8*q) (by omega : 4*i≤3*r)
    rw [Nat.mul_mul_mul_comm 3 _ 4,Nat.mul_mul_mul_comm 8 _ 3,
      show 3*4=12 by decide,show 8*3=24 by decide] at hv
    rw [Nat.mul_comm i 2,←Nat.mul_assoc]
    omega
  have he := h.product hj (by omega : 0<i) (by decide : 1<2) (.inl ho') (by omega)
  have hj' := Nat.mul_le_mul (h.scale twoPrime hd hk (.inr ho)
    (by have := Nat.mul_le_mul_left (j*2) (show 1≤i by omega)
        rw [Nat.mul_one, Nat.mul_assoc j,Nat.mul_comm 2 i] at this
        omega)) (term_mono hl)
  rw [quot] at hj'
  have hf := Nat.mul_le_mul (Nat.le_trans hj' (term_mono hl'))
    (term_mono (by omega : r≤i*2))
  rw [Nat.mul_assoc] at hf
  rw [show a 2=3 by decide,Nat.mul_comm _ 3] at he
  exact Nat.le_trans hf (Nat.le_trans he (Nat.mul_le_mul_left _ (term_mono hm)))

theorem Prior.tail_semi_free (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hl : 7≤r) (hn : 2*(q*r)<n) (hc : Q 2 (q*r)≤b)
    (hd : 1<d) (hh : 8*d≤q) (hs : 20≤q) (hg : 3*(b*b)<Q 2 d) : Q 2 (q*r-1)≤b := by
  have hv := h.tail_extra hs hl hn hd hh
  have := Nat.le_mul_of_pos_right q (by omega : 0<r)
  apply Nat.le_of_not_lt
  intro he
  have hm := step_small (by omega) hc he
  have hi := Nat.le_trans hm (Nat.mul_le_mul_left _ (semi_mod hq hr))
  have hj := Nat.mul_le_mul_right (a (q*r)) hc
  rw [quot] at hj
  have hk := Nat.le_trans hv (Nat.mul_le_mul_left 3 (Nat.le_trans hj (Nat.mul_le_mul_left b hi)))
  rw [←Nat.mul_assoc b,←Nat.mul_assoc 3] at hk
  exact Nat.not_le_of_lt hg (Nat.le_of_mul_le_mul_right hk
    (Nat.mul_pos (positive (by omega)) (positive (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_extra
#print axioms A211384Rounding.Prior.tail_semi_free
