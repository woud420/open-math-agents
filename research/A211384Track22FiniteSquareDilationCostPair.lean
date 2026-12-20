import A211384Track22FiniteSquareDilationDirect

/-!
# A uniform bound for the larger cofactor of two odd prime deletions
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

private theorem odd_position (hp : 3≤p) (hq : p<q) (hx : 0<x)
    (ho : ¬2∣p) (ho' : ¬2∣q) (hz : 40≤q*x) :
    ∃ s t, 0<s ∧ 0<t ∧ ¬2∣s ∧ p≤2*t ∧ 2*(q*x)+8≤s*(2*x) ∧ s*t≤q*p := by
  let t := (p+1)/2
  have ht : 2*t=p+1 := by unfold t;omega
  by_cases hi : 2≤x
  · refine ⟨q+2,t,by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [Nat.add_mul,Nat.mul_left_comm q 2 x]
      omega
    have h₀ := Nat.mul_le_mul_left q (by omega : t+1≤p)
    rw [Nat.mul_succ] at h₀
    rw [Nat.add_mul]
    omega
  rw [show x=1 by omega,Nat.mul_one] at hz
  refine ⟨q+4,t,by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.add_mul,Nat.mul_left_comm q 2 x]
    omega
  have h₀ := Nat.mul_le_mul_left q (by omega : 2*t+t≤2*p)
  rw [Nat.mul_add,Nat.mul_left_comm q 2 t,Nat.mul_left_comm q 2 p] at h₀
  have h₁ := Nat.mul_le_mul_right t hz
  rw [Nat.add_mul]
  omega

theorem Prior.dilation_odd_cost (h : Prior n)
    (hp : 3≤p) (hq : p<q) (hx : 0<x) (ho : ¬2∣p) (ho' : ¬2∣q) (hz : 40≤q*x)
    (hn : 2*(p*(q*x))<n) (hb : 3≤b) (hc : Q 2 (p*(q*x))≤b)
    (ha : a (2*(p*(q*x)))*a x≤b*b*(a (p*x)*a (q*x))) :
    a (2*(q*x)+8)≤b^3*a (q*x) := by
  have h₀ := h.delete_odd_pair hx (by omega) (by omega) ho ho' hn hb hc
  obtain ⟨s,t,hs,ht,hs',ht',hl,hu⟩ := odd_position hp hq hx ho ho' hz
  have h₁ := Nat.mul_le_mul_right x ht'
  have h₂ := Nat.mul_le_mul_right (2*x) hu
  rw [Nat.mul_comm 2 t,Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc,Nat.mul_comm q p,Nat.mul_assoc p q,Nat.mul_left_comm q 2,
    Nat.mul_left_comm p 2] at h₂
  have hm := h.product hs ht (by omega : 1<2*x) (.inl hs') (Nat.lt_of_le_of_lt h₂ hn)
  have hh := Nat.le_trans (Nat.mul_le_mul (term_mono hl) (term_mono h₁))
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (term_mono h₂)))
  have hd := Nat.mul_le_mul_right (a x) h₀
  rw [quot] at hd
  have he := Nat.le_trans hh (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_left_comm _ b] at he
  have hv := Nat.le_trans he (Nat.mul_le_mul_left b ha)
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<p) hx))
  exact Nat.le_trans hv (Nat.le_of_eq (by ring))

end A211384Rounding
#print axioms A211384Rounding.Prior.dilation_odd_cost
