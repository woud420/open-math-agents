import A211384Track22RecoverOptimalCenter

/-!
# The even step after the larger prime never exceeds the central quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.twin_width (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hs : 2*s=x+1) :
    a (2*(s+1))-a (2*s) ≤ Q 2 s := by
  have hz := h.after_two
  have hx := h.left
  have hv := (h.twin_price hp hq).2.1
  rw [show 2*(s+1)=x+3 by omega,hs]
  have hi := gap (show s ≤ x-1 by omega)
  have he := quot 2 s
  rw [hs] at he
  have hh := q_pos (by decide : 0 < 2) (by omega : 0 < s)
  by_contra! hh'
  have ha := Nat.mul_le_mul_right (a (x-1))
    (show Q 2 s ≤ a (x+3)-a (x+1)-1 by omega)
  have hl := Nat.mul_le_mul_left (Q 2 s) (show a s+2 ≤ a (x-1) by omega)
  rw [Nat.mul_add,he] at hl
  omega

theorem half_or_drop (hs : 0 < s) (hw : a (2*(s+1))-a (2*s) ≤ Q 2 s)
    (hh : Q 2 s ≤ Q 2 (s+1)) :
    Q 2 s=Q 2 (s+1) ∧ a (s+1)=a s+1 ∧ a (2*(s+1))-a (2*s)=Q 2 s := by
  have hi := increases s
  have hc := Nat.mul_le_mul_left (Q 2 s) (show a s+1 ≤ a (s+1) by omega)
  have hv := Nat.mul_le_mul_right (a (s+1)) hh
  rw [Nat.mul_add,Nat.mul_one,quot] at hc
  rw [quot] at hv
  have ha := Nat.eq_of_mul_eq_mul_right (positive (by omega : 0 < s+1))
    (show Q 2 s*a (s+1)=Q 2 (s+1)*a (s+1) by rw [quot 2 (s+1)];omega)
  have hb := Nat.eq_of_mul_eq_mul_left (q_pos (by decide : 0 < 2) hs)
    (show Q 2 s*a (s+1)=Q 2 s*(a s+1) by rw [Nat.mul_add,Nat.mul_one,quot];omega)
  exact ⟨ha,hb,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_width
#print axioms A211384Rounding.LastFall.half_or_drop
