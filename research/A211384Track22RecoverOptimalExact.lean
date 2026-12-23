import A211384Track22RecoverOptimalHalf

/-!
# A constant quotient at the central half leaves only a bounded preceding growth
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.twin_half (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hs : 2*s=x+1)
    (hc : Q 2 s ≤ Q 2 (s+1)) :
    Q 2 s=Q 2 (s+1) ∧ a (s+1)=a s+1 ∧
      (Q 2 s-1)*(a (x-1)-a s) ≤ a s+1 := by
  have hz := h.after_two
  have hx := h.left
  have hl := h.twin_width hp hq hs
  obtain ⟨he,hh,hi⟩ := half_or_drop (by omega) hl hc
  have hv := (h.twin_price hp hq).2.1
  rw [show 2*(s+1)=x+3 by omega,hs] at hi
  rw [hi,←hs,←quot 2 s] at hv
  have ht := q_pos (by decide : 0 < 2) (by omega : 0 < s)
  have hb := Nat.mul_le_mul_left (Q 2 s-1) (term_mono (show s ≤ x-1 by omega))
  have hg := Nat.le_mul_of_pos_left (a s) ht
  refine ⟨he,hh,?_⟩
  rw [Nat.mul_sub,Nat.sub_mul (Q 2 s) 1 (a s),Nat.one_mul]
  rw [Nat.sub_mul (Q 2 s) 1 (a s),Nat.one_mul] at hb
  omega

theorem BestTie.twin_descent (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hs : 2*s=x+1)
    (hc : Q 2 s ≤ Q 2 (s+1)) (hl : 25 ≤ s) (he : ¬(s+1).Prime) :
    Earlier n := by
  have ht := h.floor
  exact ⟨s+1,by omega,by omega,he,by omega,by omega,by
    rw [←a_eq,←a_eq,Nat.add_sub_cancel];exact (h.twin_half hp hq hs hc).2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_half
#print axioms A211384Rounding.LastFall.BestTie.twin_descent
