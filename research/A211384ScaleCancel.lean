import A211384ScaleFirst
import A211384GreedyDivide

/-!
# The common spacing of two successive multipliers

For n=dp with p an odd prime, put K=a(d), X=a(p), Z=a(p−1).
Set U=a(dp)/X and B=a(d(p−1))/Z. Both U and B are divisible by
L=K/gcd(K,XZ). If K does not divide U, then U and B cannot agree.
At a bad dp either U≥L Z+d, or a(dp)−a(d(p−1))≥U+L Z.
No divisibility of p−1 by d−1 is needed.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p L : ℕ}

def spacing (d p : ℕ) := missing (a d) (a p*a (p-1))

theorem spacing_both (hd : 2≤d) (p : ℕ) :
    spacing d p ∣ mult d p ∧ spacing d p ∣ mult d (p-1) := by
  have h₀ := pos d (by omega)
  constructor
  · apply (lift_iff h₀).mp
    rw [mul_right_comm,mul_comm (a p),←mult_eq]
    exact dvd_mul_of_dvd_left (term_dvd (dvd_mul_right ..)) _
  apply (lift_iff h₀).mp
  rw [mul_assoc,mul_comm (a (p-1)),←mult_eq]
  exact dvd_mul_of_dvd_right (term_dvd (dvd_mul_right ..)) _

theorem spacing_jump (hu : Bad (d*p)) (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime)
    (hl : L∣mult d p) (hl' : L∣mult d (p-1)) (hn : ¬a d∣mult d p) :
    L*a (p-1)+d ≤ mult d p ∨
    mult d p+L*a (p-1) ≤ a (d*p)-a (d*(p-1)) := by
  have h₀ := window_test hp hd hu
  have h₁ : d ≤ a (d*p)-a (d*(p-1)) := h₀.1
  have h₂ : a d ∣ a (d*p)-a (d*(p-1)) := h₀.2.2.1
  have h₃ := OMA.A211384.prime_increment p hp hp'
  rw [mult_eq d p,mult_eq d (p-1),h₃,mul_add,mul_one] at h₁ h₂ ⊢
  rcases lt_trichotomy (mult d p) (mult d (p-1)) with h|h|h
  · have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hl' hl)
    have h₅ := Nat.mul_le_mul_right (a (p-1))
      (show mult d p+L≤mult d (p-1) by omega)
    rw [add_mul] at h₅
    omega
  · rw [←h,Nat.add_sub_cancel_left] at h₂
    exact (hn h₂).elim
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hl hl')
  have h₅ := Nat.mul_le_mul_right (a (p-1))
    (show mult d (p-1)+L≤mult d p by omega)
  rw [add_mul] at h₅
  omega

theorem cancel_jump (hu : Bad (d*p)) (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime)
    (hn : ¬a d∣mult d p) :
    spacing d p*a (p-1)+d ≤ mult d p ∨
    mult d p+spacing d p*a (p-1) ≤ a (d*p)-a (d*(p-1)) := by
  obtain ⟨hl,hl'⟩ := spacing_both hd p
  exact spacing_jump hu hd hp hp' hl hl' hn

theorem cancel_product (hu : Bad (d*p)) (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime)
    (hs : mult d p < spacing d p*a (p-1)+d)
    (hw : window d p < mult d p+spacing d p*a (p-1)) :
    a d∣mult d p := by
  by_contra hn
  have h := (cancel_jump hu hd hp hp' hn).resolve_left hs.not_ge
  exact hw.not_ge (h.trans (window_test hp hd hu).2.1)

end A211384Global
#print axioms A211384Global.cancel_jump
#print axioms A211384Global.cancel_product
