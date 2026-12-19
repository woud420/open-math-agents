import A211384Track22FixEleven

/-!
# Comparing two odd prime quotients up to scale twelve
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_decompose (hx : 1<x) (hp : p≤12) (hc : Q 2 x≤b) :
    Q p x≤b*(Q 3 (2*x)*Q 2 (6*x)) := by
  have ha := Nat.mul_le_mul_right (a x) hc
  rw [quot] at ha
  have hb := Nat.mul_le_mul_left (Q 3 (2*x)) ha
  rw [quot,show 3*(2*x)=6*x by omega] at hb
  have hi := Nat.mul_le_mul_left (Q 2 (6*x)) hb
  rw [quot,show 2*(6*x)=12*x by omega] at hi
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot]
  exact Nat.le_trans (term_mono (Nat.mul_le_mul_right _ hp)) (Nat.le_trans hi
    (Nat.le_of_eq (by ac_rfl)))

theorem Prior.fix_square (h : Prior n) (hx : 1<x) (hp : 11≤p) (hl : p≤12)
    (ht : 6000*x≤t) (hn : 2*(p*t)<n) (hb : Q 2 x≤b) (hc : Q 2 t≤b)
    (hh : Q 2 (p*t)≤b) : Q p x^2≤b^5*Q p t := by
  have hs := Nat.mul_le_mul_right t hp
  have ha := h.fix_two_three (by omega : 1<2*x) (by omega : 1<6*x)
    (by omega : 1000*(2*x)≤t) (by omega) (by omega) hc
  have he : Q 22 t≤b*Q p t := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [quot,Nat.mul_assoc b,quot]
    have hf := Nat.mul_le_mul_right (a (p*t)) hh
    rw [quot] at hf
    exact Nat.le_trans (term_mono (by omega)) hf
  have hi := Nat.pow_le_pow_left (fix_decompose hx hl hb) 2
  rw [Nat.mul_pow] at hi
  have hv := Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.le_trans ha (Nat.mul_le_mul_left _ he)))
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_succ] at hv
  exact hv

theorem elevenPrime : IsPrime 11 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<11) hd
  have hu := Nat.pos_of_dvd_of_pos hd (by decide)
  have h : ∀ k, k≤11 → k∣11 → k=1 ∨ k=11 := by
    intro k hh
    have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 :=
      by omega
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact h d hl hd

end A211384Rounding
#print axioms A211384Rounding.fix_decompose
#print axioms A211384Rounding.Prior.fix_square
#print axioms A211384Rounding.elevenPrime
