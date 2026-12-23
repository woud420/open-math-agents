import A211384Track22RecoverSmoothTwin

/-!
# Large jumps on both sides of three times the lower cofactor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.smooth_cost (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hb : 2 < b)
    (he : x+1=2*3*b) (hc : cover 2 3 (3*b)) :
    a b ≤ a (3*b)-a (3*b-1) ∧
    a b < 2*(a (3*b+1)-a (3*b)) ∧ ¬(3*b+1).Prime := by
  obtain ⟨hv,hu,hl,hh⟩ := h.smooth_rows hp hq hb he hc
  have hd := h.twin_fall hp hq (show 2*(3*b)=x+1 by omega)
  rw [hu] at hd
  have hf := quot 2 (3*b-1)
  rw [show 2*(3*b-1)=x-1 by omega,hv] at hf
  have hm := term_mono (show 2*b ≤ 3*b-1 by omega)
  rw [←quot 2 b] at hm
  have hi := Nat.mul_le_mul_right (a (3*b-1))
    (show Q 2 b+1 ≤ Q 2 (3*b-1) by omega)
  rw [Nat.add_mul,Nat.one_mul,hf] at hi
  have hx := term_mono (show 3*b-1 ≤ 3*b by omega)
  have ht := increases (3*b)
  have ha := Nat.mul_le_mul_right (a (3*b+1)) (show Q 2 (3*b+1)+1 ≤ 2*Q 2 b by omega)
  rw [Nat.add_mul,Nat.one_mul,hh,Nat.mul_assoc,Nat.mul_assoc] at ha
  have hj := Nat.mul_le_mul_left (Q 2 b) hx
  have hy := Nat.mul_le_mul_left (Q 2 b) ht.le
  have hg : a b ≤ a (3*b)-a (3*b-1) := by
    apply Nat.le_of_mul_le_mul_left _ (q_pos (by decide : 0 < 2) (by omega : 0 < b))
    rw [Nat.mul_sub];omega
  have hk : a b < 2*(a (3*b+1)-a (3*b)) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 b)
    rw [Nat.mul_left_comm,Nat.mul_sub (Q 2 b)]
    omega
  refine ⟨hg,hk,fun hh' => ?_⟩
  have h₁ := prime_step (prime_iff.mpr hh') (by omega)
  rw [Nat.add_sub_cancel] at h₁
  have := above (show 1 < b by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.smooth_cost
