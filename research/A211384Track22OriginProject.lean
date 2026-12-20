import A211384Track22OriginTall

/-!
# Transferring the forced drop to every admissible deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.project_drop (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (hz : 3≤r*x) (ho : p≠2 ∨ ¬2∣r)
    (hf : Q p (r*x)*k<b*Q p (r*x-1)) (hd : 0<d) (hp : p≠2 ∨ ¬2∣d)
    (he : d*(r*x-1)<q*(r*x)) :
    Q p (q*x)*k<b*Q p (d*(r*x-1)) := by
  have hl := h.pair.left.large
  have hh := h.before.scale h.pair.left (by omega : 1<r*x-1) hd hp
    (by rw [Nat.mul_assoc p];exact Nat.mul_lt_mul_of_pos_left he (by omega))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (h.joint_project hr ho hx))
    (Nat.lt_of_lt_of_le hf (Nat.mul_le_mul_left b hh))

theorem Peak.project_fall (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (hz : 3≤r*x) (ho : p≠2 ∨ ¬2∣r)
    (hf : Q p (r*x)*k<b*Q p (r*x-1)) (hd : 0<d) (hp : p≠2 ∨ ¬2∣d)
    (he : d*(r*x-1)≤q*x) :
    k*a (d*(r*x-1))<b*a (q*x) := by
  have hq := h.pair.right.large
  have hh := h.project_drop hr hx hz ho hf hd hp (Nat.lt_of_le_of_lt he
    (Nat.mul_lt_mul_of_pos_left (lt_index hr hx) (by omega)))
  have ht := Nat.mul_lt_mul_of_pos_right hh (positive (Nat.mul_pos hd (by omega : 0<r*x-1)))
  rw [Nat.mul_assoc b,quot] at ht
  apply Nat.lt_of_mul_lt_mul_left (a:=Q p (q*x))
  rw [Nat.mul_left_comm (Q ..) b,quot,←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left _ he)))

theorem Peak.project_rise (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (hz : 3≤r*x) (ho : p≠2 ∨ ¬2∣r)
    (hf : Q p (r*x)*k<b*Q p (r*x-1)) (hd : 0<d) (hp : p≠2 ∨ ¬2∣d)
    (he : d*(r*x-1)<q*(r*x)) (hl : q*x≤d*(r*x-1)) :
    k*a (p*(q*x))<b*a (p*(d*(r*x-1))) := by
  have hq := h.pair.right.large
  have hh := h.project_drop hr hx hz ho hf hd hp he
  rw [←quot p (q*x),←quot p (d*(r*x-1)),←Nat.mul_assoc,Nat.mul_comm k,←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hh
    (positive (Nat.mul_pos (by omega) hx))) (Nat.mul_le_mul_left _ (term_mono hl))

end A211384Rounding
#print axioms A211384Rounding.Peak.project_drop
#print axioms A211384Rounding.Peak.project_fall
#print axioms A211384Rounding.Peak.project_rise
