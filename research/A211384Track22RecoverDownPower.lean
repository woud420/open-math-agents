import A211384Track22RecoverDownEight
import A211384Track22FiniteEndSmallStart

/-!
# An inverse square bound for every prime power in the interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.down_power_small (h : FirstTie n z x y)
    (hp : p.Prime) (hi : 8838 ≤ p*p^k) (hl : p*p^k < n) (hs : p ≤ 256) :
    8*p^2 * modulus (p*p^k) ≤ a (p*p^k) := by
  let b := p*p^k/2
  have hh : 4419 ≤ b := by unfold b;omega
  have hx : 2*b ≤ p*p^k := by unfold b;omega
  have hc := double_record
  have hg := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473)
    (by omega : 3*1473 ≤ b) (by omega)
  have hv := Nat.pow_le_pow_left hs 2
  have ha := Nat.mul_le_mul (show 8*p^2 ≤ Q 2 b by omega)
    (term_mono (show p^k ≤ b by
      have := Nat.mul_le_mul_right (p^k) hp.two_le
      unfold b
      omega))
  rw [quot] at ha
  rw [power_modulus (prime_iff.mpr hp)]
  exact ha.trans (term_mono hx)

theorem FirstTie.down_power_large (h : FirstTie n z x y)
    (hp : p.Prime) (hi : 8838 ≤ p*p^k) (hl : p*p^k < n) (hs : 256 < p) :
    8*p^2 * modulus (p*p^k) ≤ a (p*p^k) := by
  rw [power_modulus (prime_iff.mpr hp)]
  cases k with
  | zero =>
    rw [pow_zero, Nat.mul_one,show a 1=1 by decide,Nat.mul_one,pow_two]
    rw [pow_zero,Nat.mul_one] at hi hl
    exact (by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ (by omega : 8 ≤ p) :
      8*(p*p) ≤ p*p*p).trans (h.prior.small_cube (by omega) hl)
  | succ k =>
    have hv : p ≤ p^(k+1) := Nat.le_self_pow (by omega) _
    have hf := Nat.mul_le_mul_right (p^(k+1)) hp.two_le
    have hw := (h.previous (by decide : 1 < 2) (by omega : 2*2 ≤ p)
      (by omega : 3*2 ≤ 2*p^(k+1)) hl (by
        rw [Nat.add_mul,Nat.one_mul, Nat.mul_left_comm, Nat.mul_comm _ 2]
        omega)).resolve_right (by omega)
    have ht := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 50)
      (by omega : 3*50 ≤ p^(k+1)) (by omega)
    have hh := binary_at_fifty
    have hd := Nat.mul_le_mul_right (a (p^(k+1))) (show 24 ≤ Q 2 (p^(k+1)) by omega)
    rw [quot] at hd
    have hg := Nat.mul_le_mul (h.prior.small_square (by omega : 58 ≤ p) (by omega)) hd
    rw [show a 2=3 by decide] at hw
    rw [Nat.mul_left_comm (p*p)] at hg
    rw [pow_two p, Nat.mul_assoc 8]
    omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.down_power_small
#print axioms A211384Rounding.LastFall.FirstTie.down_power_large
