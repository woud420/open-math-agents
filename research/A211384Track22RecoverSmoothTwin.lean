import A211384Track22RecoverScaleMultiplier

/-!
# Exact doubling quotients on the two sides of a central two-prime jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.smooth_rows (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hb : 2 < b)
    (he : x+1=2*3*b) (hc : cover 2 3 (3*b)) :
    a (x-1)=Q 2 b*a (3*b) ∧ Q 2 (3*b)=2*Q 2 b ∧
    Q 2 b < Q 2 (3*b-1) ∧
    Q 2 (3*b+1)*a (3*b+1)=2*Q 2 b*a (3*b)+3 := by
  obtain ⟨hr,_,hg,hl⟩ := h.center_cover hp hq hb he hc
  have hh := pair_eq 2 3 b
  rw [hg,Nat.one_mul,←hl,Nat.mul_assoc,quot 3 b] at hh
  have ha := (h.center_price hp hq hr).1
  have hi := positive (show 0 < 3*b by omega)
  have hj := quot 2 (3*b-1)
  rw [show 2*(3*b-1)=x-1 by omega,hh] at hj
  refine ⟨hh,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right hi
    rw [quot,←Nat.mul_assoc 2 3,←he,hr,hh,Nat.mul_assoc]
  · have hv := Nat.mul_lt_mul_of_pos_left (strict_index (show 3*b-1 < 3*b by omega))
      (q_pos (by decide : 0 < 2) (by omega : 0 < b))
    rw [←hj] at hv
    exact Nat.lt_of_mul_lt_mul_right hv
  rw [quot,show 2*(3*b+1)=x+3 by omega,ha,hh,Nat.mul_assoc]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.smooth_rows
