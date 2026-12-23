import A211384Track22RecoverPulseUpper

/-!
# Cost of a fixed relative jump at consecutive multiples
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def surge (i b p : ℕ) := b*a (p*(i-1)) < a (p*i)
def costly (i b p : ℕ) := a (p*i) ≤ b*(a (p*i)-a (p*i-1))

theorem costly_multiplier (hi : 1 < i) (hp : 1 < p) (hc : costly i b p) :
    multiplier (p*i) ≤ b := by
  have ht := lt_index hp (by omega : 0 < i)
  have hg := step_le (by omega : 3 ≤ p*i)
  have hs := Nat.mul_le_mul_left b (show a (p*i)-a (p*i-1) ≤ modulus (p*i) by omega)
  have hu : a (p*i) ≤ b*modulus (p*i) := le_trans hc hs
  rw [←multiplier_eq (by omega : 0 < p*i)] at hu
  exact Nat.le_of_mul_le_mul_right hu (modulus_pos _)

theorem costly_sum (hi : 1 < i) (hh : ∀ p, r < p → p ≤ r+s → costly i b p) :
    (b+s)*a (r*i) ≤ b*a ((r+s)*i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hc := hh (r+s+1) (by omega) (by omega)
    unfold costly at hc
    have hg := ih (fun p hl hu => hh p hl (by omega))
    have ht : (r+s)*i ≤ (r+s+1)*i-1 := by rw [Nat.add_mul _ 1,Nat.one_mul];omega
    have hv := Nat.mul_le_mul_left b (term_mono ht)
    have hk := term_mono (Nat.mul_le_mul_right i (show r ≤ r+s+1 by omega))
    have hs := Nat.mul_le_mul_left b (term_mono (Nat.sub_le ((r+s+1)*i) 1))
    rw [Nat.mul_sub] at hc
    rw [←Nat.add_assoc,Nat.add_mul _ 1,Nat.one_mul,←Nat.add_assoc r]
    omega

theorem costly_double (hi : 1 < i) (hb : 0 < b)
    (hh : ∀ p, r < p → p ≤ r+b → costly i b p) :
    2*a (r*i) ≤ a ((r+b)*i) := by
  have ht := costly_sum hi hh
  rw [show b+b=b*2 by omega,Nat.mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_left ht hb

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.costly_multiplier
#print axioms A211384Rounding.LastFall.costly_sum
#print axioms A211384Rounding.LastFall.costly_double
