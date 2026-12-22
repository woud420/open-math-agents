import A211384Track22ActualLoss

/-!
# Estimating each proper divisor against the first slow power
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstSlow.initial (h : FirstSlow b c d i j) (hu : u^(i-d) ≤ weight b c i) :
    u^(j-d) ≤ weight b c j := by
  apply (Nat.pow_le_pow_iff_left (by have := h.start; omega : i-d ≠ 0)).mp
  rw [←Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  exact (Nat.pow_le_pow_left hu _).trans
    (h.rising.order h.start le_rfl h.late.le le_rfl)

theorem Critical.forbid (h : Critical b c d i j t) (hk : i ≤ k) (hl : k+2 ≤ j)
    (hx : x ≤ b^k) (hu : u^(j-d) ≤ weight b c j ^ (j-k-2)) :
    u*a x < modulus t := by
  apply lt_of_not_ge
  intro hm
  exact (h.toFirstSlow.single hk (by omega) hx hu hl).not_ge
    (h.heavy.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)))

theorem Critical.cut (h : Critical b c d i j t) (hk : i+k ≤ j)
    (hl : 2 ≤ k) (hx : b^k*x ≤ t)
    (hs : u ≤ v^(k-2)) (hv : v^(i-d) ≤ weight b c i) : u*a x < modulus t := by
  have hy := hx.trans_lt h.hi
  have he : b^j = b^k * b^(j-k) := by rw [←Nat.pow_add,show k+(j-k)=j by omega]
  rw [he] at hy
  apply h.forbid (show i ≤ j-k by omega) (by omega) (Nat.lt_of_mul_lt_mul_left hy).le
  have hu := Nat.pow_le_pow_left hs (j-d)
  rw [←Nat.pow_mul,Nat.mul_comm (k-2),Nat.pow_mul] at hu
  rw [show j-(j-k)-2=k-2 by omega]
  exact hu.trans (Nat.pow_le_pow_left (h.initial hv) _)

theorem Critical.middle (h : Critical b c d i j t) (hk : i+2 ≤ j)
    (hx : x ≤ b^i) (hu : u ≤ v^(j-i-2)) (hv : v^(i-d) ≤ weight b c i) :
    u*a x < modulus t := by
  apply h.forbid le_rfl hk hx
  have ht := Nat.pow_le_pow_left hu (j-d)
  rw [←Nat.pow_mul,Nat.mul_comm (j-i-2),Nat.pow_mul] at ht
  exact ht.trans (Nat.pow_le_pow_left (h.initial hv) _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstSlow.initial
#print axioms A211384Rounding.LastFall.Critical.forbid
#print axioms A211384Rounding.LastFall.Critical.cut
#print axioms A211384Rounding.LastFall.Critical.middle
