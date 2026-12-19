import A211384Track22ThreeQR

/-!
# Tripling in two disjoint intervals transfers a fivefold quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem tripled_twice (ht : 0<t) (hu : t≤u) (hl : 9*u≤10*t)
    (hc : Q 2 (5*t)≤b) : Q 3 u*Q 3 (3*u)≤b*Q 5 t := by
  apply Nat.le_of_mul_le_mul_right _ (positive ht)
  have hh := Nat.mul_le_mul_left (Q 3 u) (term_mono hu)
  rw [quot] at hh
  have hi := Nat.mul_le_mul_left (Q 3 (3*u)) hh
  rw [quot] at hi
  have hv := Nat.mul_le_mul_right (a (5*t)) hc
  rw [quot] at hv
  rw [Nat.mul_comm (Q 3 u),Nat.mul_assoc,Nat.mul_assoc b,quot]
  exact Nat.le_trans hi (Nat.le_trans (term_mono (by omega)) hv)

theorem five_from_three (hx : 1<x) (hu : u≤2*x) (hl : 5*x≤3*u)
    (hc : Q 2 x≤b) : Q 5 x≤b*Q 3 u := by
  have hh := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hh
  have hi := Nat.mul_le_mul_left (Q 3 u) (Nat.le_trans (term_mono hu) hh)
  rw [quot] at hi
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.mul_comm b,Nat.mul_assoc]
  exact Nat.le_trans (term_mono hl) hi

def fits_five (x t : Nat) :=
  ∃ m u, 0<m ∧ u≤2*x ∧ 5*x≤3*u ∧ t≤m*u ∧ 9*(m*u)≤10*t

theorem Prior.five_transfer (h : Prior n) (hx : 1<x) (ht : 0<t) (hn : 2*(5*t)<n)
    (hc : Q 2 x≤b) (hb : Q 2 (5*t)≤b) (hf : fits_five x t) :
    Q 5 x*Q 5 x≤b^3*Q 5 t := by
  obtain ⟨m,u,hm,hu,hl,hi,he⟩ := hf
  have hv := h.scale threePrime (by omega : 1<u) hm (.inl (by decide)) (by omega)
  have := Nat.le_mul_of_pos_left u hm
  have hw := h.scale threePrime (by omega : 1<m*u) (by decide : 0<3)
    (.inl (by decide)) (by omega)
  have hs := five_from_three hx hu hl hc
  have ha := Nat.le_trans hs (Nat.mul_le_mul_left b hv)
  have hh := Nat.mul_le_mul ha (Nat.le_trans ha (Nat.mul_le_mul_left b hw))
  rw [Nat.mul_mul_mul_comm] at hh
  have hk := Nat.le_trans hh (Nat.mul_le_mul_left _ (tripled_twice ht hi he hb))
  rw [←Nat.mul_assoc (b*b),←Nat.pow_two b,←Nat.pow_succ] at hk
  exact hk

end A211384Rounding
#print axioms A211384Rounding.tripled_twice
#print axioms A211384Rounding.five_from_three
#print axioms A211384Rounding.Prior.five_transfer
