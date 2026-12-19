import A211384Track22FourOddClosePlace

/-!
# Consequence of a bounded quotient ratio at nearby indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fo_close (h : Prior n) (hp : IsPrime p) (hh : 7≤p) (ht : 100≤q)
    (hl : p<q) (hk : 2*q+3≤r) (hr : FoNear p q r) (hn : 2*(p*r)<n)
    (h₁ : Q 2 q≤b) (h₄ : Q 2 (p*r)≤b) (hs : Q p r≤b^k*Q p q) :
    a r≤b^(k+3)*a q := by
  obtain ⟨i,j,u,v,hi',hj',ho,ho',hu,hv,hu',hv',h₂,h₃,h₅,h₆,h₇⟩ :=
    fo_close_place hh (odd_prime_not_even hp (by omega)) hl ht hk hr
  have ha := h.close_one hu hu' h₂ hi' ho (by omega) h₁
  have hb := h.close_one hv hv' h₃ hj' ho' (by omega) h₁
  have hd := tri_disjoint h₅ h₆ h₇
  have he := Nat.mul_le_mul_right (a (p*r)) h₄
  rw [quot] at he
  have hm' := Nat.mul_le_mul hb ha
  rw [Nat.mul_mul_mul_comm] at hm'
  have hi := Nat.mul_le_mul_right (a (p*q)) hm'
  rw [Nat.mul_right_comm (Q 2 (j*v)*Q 2 (i*u))] at hi
  have hf := Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_trans hd he))
  have hg := Nat.mul_le_mul_right (a r) hs
  rw [quot] at hg
  have hk' := Nat.le_trans hf (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg))
  rw [←quot p q] at hk'
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<r))
    (Nat.mul_pos (q_pos (by omega : 0<p) (by omega : 0<q)) (positive (by omega : 0<q))))
  apply Nat.le_trans _ (Nat.le_trans hk' _)
  · exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.pow_succ b (k+2),Nat.pow_succ b (k+1),Nat.pow_succ b k]
  exact Nat.le_of_eq (by ac_rfl)


theorem Prior.fo_limit (h : Prior n) (hp : IsPrime p) (hh : 7≤p) (ht : 100≤q)
    (hl : p<q) (hk : 2*q+3≤r) (hr : FoNear p q r) (hn : 2*(p*r)<n)
    (h₁ : Q 2 q≤b) (h₂ : Q 2 r≤b) (h₄ : Q 2 (p*r)≤b) (hs : Q p r≤b^k*Q p q) :
    Q 3 q≤b^(k+4) := by
  have hu := h.fo_close hp hh ht hl hk hr hn h₁ h₄ hs
  have ha := Nat.mul_le_mul_right (a r) h₂
  rw [quot] at ha
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot,Nat.pow_succ' (m:=b) (n:=k+3),Nat.mul_assoc]
  exact Nat.le_trans (term_mono (by omega : 3*q≤2*r))
    (Nat.le_trans ha (Nat.mul_le_mul_left _ hu))

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_close
#print axioms A211384Rounding.Prior.fo_limit
