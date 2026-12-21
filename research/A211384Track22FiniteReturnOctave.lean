import A211384Track22FiniteReturnLogGridFinal
import A211384Track22JointSpacing

/-!
# Charging the separation between successive odd divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_octave_step (h : Prior n) (hd : 1<d)
    (hu : 0<u) (hv : u+2*d≤v) (hn : 2*v<n)
    (hc : Q 2 v≤b) : Q 2 d*a u ≤ b*a v := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) hu
  have hm := h.scale twoPrime hd hi (.inr ho) (by omega)
  have ht := Nat.mul_le_mul hm (term_mono h₁)
  rw [quot] at ht
  have hh := Nat.mul_le_mul_right (a v) hc
  rw [quot] at hh
  exact Nat.le_trans ht (Nat.le_trans (term_mono (by omega)) hh)

theorem return_octave_spacing (hu : w=r*u) (hv : w=s*v)
    (hr : 1<r) (hs : 1<s) (hl : s<r) (hb : r≤b)
    (hd : 2*d*b^2≤w) : u+2*d≤v := by
  have hh := Nat.mul_le_mul (show s≤b by omega) hb
  rw [←Nat.pow_two] at hh
  have ht := Nat.le_trans (Nat.mul_le_mul_left (2*d) hh) hd
  have hm := Nat.mul_le_mul_right w (show s+1≤r by omega)
  rw [Nat.succ_mul] at hm
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0<s) (by omega : 0<r))
  rw [Nat.mul_add,Nat.mul_assoc,←hu,Nat.mul_comm (s*r) (2*d),Nat.mul_comm s r,
    Nat.mul_assoc r,←hv]
  rw [Nat.mul_comm s r] at ht
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.return_octave_step
#print axioms A211384Rounding.return_octave_spacing
