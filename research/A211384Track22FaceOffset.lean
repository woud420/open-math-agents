import A211384Track22FaceRectangle

/-!
# Transferring small offsets through the exact correction from the three earlier equalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem FaceCase.grouped (f : FaceCase p q r s x) (h : Peak p q (r*(s*x))) :
    Q s x*Q r x*value p q (r*(s*x))=Q s (p*x)*Q r (q*x)*value (p*r) (q*s) x := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hi := f.lt
  have hx := f.positive
  have ht := h.base
  have hm := lt_index hp (by omega : 0<r*(s*x))
  have hn := lt_index hq (Nat.mul_pos (by omega : 0<p) (by omega : 0<r*(s*x)))
  rw [Nat.mul_left_comm q p,←Nat.mul_assoc p q] at hn
  have hv := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<r*(s*x)))
  rw [←Nat.mul_assoc p q] at hv
  exact grouped_product (by omega)
    (f.base.tie h.before f.left f.right (by omega) hx (by omega)).2.2.1
    (f.first.tie h.before f.left f.right (by omega) (Nat.lt_trans hx (lt_index hp
      (by omega))) (by rwa [Nat.mul_left_comm s p,Nat.mul_left_comm r p])).2.2.2
    (f.second.tie h.before f.left f.right (by omega) (Nat.lt_trans hx (lt_index hq
      (by omega))) (by rwa [Nat.mul_left_comm s q,Nat.mul_left_comm r q])).2.2.1

theorem FaceCase.offset (f : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (hk : 1<k) (hd : 1<d) (ht : t=k*x+1)
    (hp : 6*k*t≤p*r) (hq : 4*k*(d*t)≤q*s) :
    Q s x*Q r x*(Q k d*a x)<Q s (p*x)*Q r (q*x)*a t := by
  have hx := f.positive
  have hu := h.pair.left.large
  have hv := h.pair.right.large
  have hr := f.left.large
  have hs := f.right.large
  have h₀ := lt_index hk (by omega : 0<x)
  have he : p*r*(q*s)*x=p*q*(r*(s*x)) := by ac_rfl
  have hh : Prior (p*r*(q*s)*x) := he.symm ▸ h.before
  have h₁ := hh.offset_ratio hx hk hd ht hp hq
  rw [he] at h₁
  have h₂ := (value_top (by omega) (by have := h.base;omega)).mp h.loss
  have h₃ := Nat.mul_lt_mul_of_pos_right h₂ (A211384Rounding.positive (by omega : 0<t))
  have h₄ := Nat.mul_lt_mul_of_pos_left (Nat.lt_trans h₁ h₃)
    (Nat.mul_pos (q_pos (by omega : 0<s) (by omega : 0<x)) (q_pos (by omega : 0<r) (by omega : 0<x)))
  apply Nat.lt_of_mul_lt_mul_right (a:=value (p*r) (q*s) x)
  rw [←Nat.mul_assoc (Q s x*Q r x) (value ..),f.grouped h] at h₄
  rw [←quot (p*r) x] at h₄
  unfold value at *
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le h₄ (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.FaceCase.grouped
#print axioms A211384Rounding.FaceCase.offset
