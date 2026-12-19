import A211384Track22FaceFlat

/-!
# An equality at the small base requires a common factor across opposite terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem face_flat_dvd (hx : 0<x) (hp : 0<p) (hq : 0<q)
    (he : a (p*q*x)=value p q x) (hf : a (p*q*(r*x))=value p q (r*x)) :
    Q r (p*q*x)*Q r x=Q r (p*x)*Q r (q*x) := by
  apply Nat.eq_of_mul_eq_mul_right (A211384Rounding.positive (Nat.mul_pos hp hx))
  have hh : Q r (p*q*x)*value p q x=value p q (r*x) := by
    rw [←he,←hf,quot,Nat.mul_left_comm]
  unfold value at hh
  rw [Nat.mul_left_comm q r,←quot r (q*x),Nat.mul_left_comm (Q p (r*x))] at hh
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at hh
  have ht := Nat.eq_of_mul_eq_mul_right (positive (Nat.mul_pos hq hx)) hh
  rw [←quot p x,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_right_comm (Q r (p*q*x)),
    ht,Nat.mul_assoc (Q r (q*x)),ratio_swap hx,Nat.mul_comm (Q r (p*x)) (Q r (q*x)),
    ←Nat.mul_assoc (Q r (q*x))]

theorem FaceCase.coprime (k : FaceCase p q r s x) (h : Peak p q (r*(s*x))) :
    Nat.Coprime (Q r (p*x)) (Q s (p*x)) ∧ Nat.Coprime (Q r (q*x)) (Q s (q*x)) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hi := k.lt
  have hx := k.positive
  have ht := h.base
  have hu := lt_index hq (Nat.mul_pos (by omega : 0<p) (by omega : 0<r*(s*x)))
  have hv := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<r*(s*x)))
  rw [Nat.mul_left_comm q p,←Nat.mul_assoc p q] at hu
  rw [←Nat.mul_assoc p q] at hv
  exact ⟨(k.first.tie h.before k.left k.right (by omega) (Nat.lt_trans hx
    (lt_index hp (by omega))) (by rwa [Nat.mul_left_comm s p,Nat.mul_left_comm r p])).1,
    (k.second.tie h.before k.left k.right (by omega) (Nat.lt_trans hx
    (lt_index hq (by omega))) (by rwa [Nat.mul_left_comm s q,Nat.mul_left_comm r q])).1⟩

theorem FaceCase.crossed (k : FaceCase p q r s x) (h : Peak p q (r*(s*x)))
    (he : a (p*q*x)=value p q x) :
    ¬Nat.Coprime (Q r (p*x)) (Q s (q*x)) ∨ ¬Nat.Coprime (Q r (q*x)) (Q s (p*x)) := by
  obtain ⟨h₁,h₂,h₃⟩ := k.flat h he
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hx := k.positive
  have hr := face_flat_dvd (by omega) (by omega) (by omega) he h₁
  have hs := face_flat_dvd (by omega) (by omega) (by omega) he h₂
  obtain ⟨hu,hv⟩ := k.coprime h
  by_cases hh : Nat.Coprime (Q r (p*x)) (Q s (q*x))
  · right
    intro hf
    have hd : Nat.Coprime (Q r (p*x)*Q r (q*x)) (Q s (p*x)*Q s (q*x)) :=
      (hu.mul_right hh).mul_left (hf.mul_right hv)
    rw [←hr,←hs] at hd
    have ha := coprime_sub (Nat.dvd_mul_right ..) hd
    have hb := coprime_sub (Nat.dvd_mul_right ..) ha.symm
    have ht := loss_common (by have := k.left.large;omega : 0<r)
      (q:=s) (by have := h₃.base;omega : 0<p*q*x)
    rw [G,hb.symm.gcd_eq_one] at ht
    have := Nat.eq_one_of_dvd_one ht
    have := h₃.big
    omega
  exact .inl hh

theorem FaceCase.repeat_strict (k : FaceCase p p r s x) (h : Peak p p (r*(s*x))) :
    Q p x<Q p (p*x) := by
  have hx := k.positive
  have hs := lt_index k.right.large (by omega : 0<x)
  have ha := h.face_prior hx (Nat.lt_trans hs (lt_index k.left.large (by omega)))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (p*x))
  rw [quot,←Nat.mul_assoc p p x]
  apply Nat.lt_of_le_of_ne ha
  intro he
  have hh := (k.coprime h).1
  exact (k.crossed h he.symm).elim (fun ht=>ht hh) (fun ht=>ht hh)

end A211384Rounding
#print axioms A211384Rounding.face_flat_dvd
#print axioms A211384Rounding.FaceCase.coprime
#print axioms A211384Rounding.FaceCase.crossed
#print axioms A211384Rounding.FaceCase.repeat_strict
