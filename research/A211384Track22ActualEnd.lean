import A211384Track22ActualBlock

/-!
# Lower bound on the entire modulus and finite product exclusions
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem Critical.level (h : Critical b c d i j t)
    (hv : v^(i-d) ≤ weight b c i) (hl : d+2 ≤ j) : v^(j-d-2) < c*modulus t := by
  apply lt_of_not_ge
  intro hm
  have ha := h.initial hv
  have hh := Nat.pow_lt_pow_left h.slow (by decide : 2 ≠ 0)
  have hg := Nat.pow_le_pow_left hm (j-d)
  have hv' := (Nat.pow_le_pow_left h.heavy (j-d))
  rw [Nat.mul_pow,←Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul] at hv'
  rw [←Nat.pow_mul,Nat.mul_comm (j-d-2),Nat.pow_mul] at hg
  have hy := hg.trans (Nat.pow_le_pow_left ha (j-d-2))
  have hs := (hv'.trans (Nat.mul_le_mul_left _ hy)).trans_lt
    (Nat.mul_lt_mul_of_pos_right hh (Nat.pow_pos h.pos))
  rw [←Nat.pow_add,show 2+(j-d-2)=j-d by omega] at hs
  exact lt_irrefl _ hs

theorem binary_level (h : Binary j t) :
    200000^(j-5) < credit*modulus t := by
  have hl := h.late
  exact h.level seed_power (by omega)

theorem binary_box (h : Binary j t) {u v : ℕ}
    (hp : IsPrime p) (hq : IsPrime q) (he : p*q=t)
    (hu : p ≤ u) (hv : q ≤ v)
    (hc : credit*(a u*a v) ≤ 200000^(j-5)) : False := by
  have hm := semi_mod hp hq
  rw [he] at hm
  have hd := hm.trans (Nat.mul_le_mul (term_mono hu) (term_mono hv))
  exact (binary_level h).not_ge ((Nat.mul_le_mul_left _ hd).trans hc)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Critical.level
#print axioms A211384Rounding.LastFall.binary_level
#print axioms A211384Rounding.LastFall.binary_box
