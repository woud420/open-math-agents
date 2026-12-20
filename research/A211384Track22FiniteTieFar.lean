import A211384Track22FiniteTieLaneResult

/-!
# Paying a shorter doubling quotient with a long deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_long_pair (h : Prior n) (hw : 192≤w) (hn : w<n) (hx : 0<x)
    (hq : 6≤q) (hd : q*x≤3*w) : 3*(q*a x)≤a w := by
  let k := q/6
  have hh := Nat.mul_le_mul_right x (show 6*k≤q by unfold k;omega)
  rw [Nat.mul_assoc] at hh
  have he := Nat.le_trans (growth.scale hx k) (term_mono (by omega : k*x≤w/2))
  have hf := Nat.mul_le_mul (h.pack_thirtySeven (by omega : 96≤w/2) (by omega)) he
  rw [quot] at hf
  have hi := Nat.le_trans hf (term_mono (by omega : 2*(w/2)≤w))
  have hu := Nat.mul_le_mul_right (a x) (show 3*q≤37*k by unfold k;omega)
  rw [Nat.mul_assoc,Nat.mul_assoc 37] at hu
  exact Nat.le_trans hu hi

theorem Prior.tie_fifteen_far (h : Prior n) (ht : 600≤t) (hx : 0<x) (hn : 5*(t*x)<n)
    (hy : 0<y) (hq : 6≤q) (hd : q*y≤6*(t*x)) :
    3*Q 2 (15*x)*(q*a y)≤a (5*(t*x)) := by
  let k := (t/12)*2-1
  have hk : 0<k ∧ ¬2∣k ∧ 2*t≤15*k ∧ 30*k≤5*t := by unfold k;omega
  have he := Nat.mul_le_mul_right x hk.2.2.1
  have hf := Nat.mul_le_mul_right x hk.2.2.2
  rw [Nat.mul_assoc,Nat.mul_assoc 15,Nat.mul_left_comm 15 k] at he
  rw [Nat.mul_assoc,Nat.mul_assoc 5,show 30*(k*x)=2*(k*(15*x)) by
    rw [Nat.mul_left_comm k];omega] at hf
  have hv := Nat.mul_le_mul ht hx
  have hh := h.tie_long_pair (by omega : 192≤k*(15*x)) (by omega) hy hq (by omega)
  have hp := h.scale twoPrime (by omega : 1<15*x) hk.1 (.inr hk.2.1) (by omega)
  have hi := Nat.mul_le_mul hp hh
  rw [quot] at hi
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hi (term_mono hf))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_long_pair
#print axioms A211384Rounding.Prior.tie_fifteen_far
