import A211384Track22RecoverPulse

/-!
# All divisors outside the progression are covered by smaller powers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def rootProduct (i k : ℕ) := ∏ r ∈ Finset.range i, a ((r+1)^k)

theorem rootProduct_pos (i k : ℕ) : 0 < rootProduct i k :=
  Finset.prod_pos fun r _ => positive (Nat.pow_pos (by omega : 0 < r+1))

theorem cover_power (hi : 1 < i) (hk : 0 < k)
    (hb : ∀ p, 0 < p → multiplier (p*i) ≤ b) :
    a (i^k) ∣ b.factorial^((i^k).log2+1)*rootProduct (i/2) k := by
  apply bounded_mult_cover hb (Nat.pow_pos (by omega))
  intro d hd hn
  obtain ⟨hv,hl⟩ := proper_power_root hi hk hd hn
  have hp := Nat.gcd_pos_of_pos_left d (by omega : 0 < i)
  have hh := Finset.dvd_prod_of_mem (fun r => a ((r+1)^k))
    (Finset.mem_range.mpr (by omega : i.gcd d-1 < i/2))
  rw [Nat.sub_add_cancel hp] at hh
  exact dvd_trans (divides hv) hh

theorem cover_short (hi : 1 < i) (hk : 0 < k)
    (hb : ∀ p, 0 < p → multiplier (p*i) ≤ b) :
    a (i^k) ≤ 2^(b.factorial*(i*k)) * a ((i/2)^k)^i := by
  have hu := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos b))
    (rootProduct_pos ..)) (cover_power hi hk hb)
  refine hu.trans (Nat.mul_le_mul ?_ ?_)
  · have ht : (i^k).log2 < i*k := by
      rw [Nat.log2_lt (Nat.pow_pos (by omega : 0 < i)).ne',Nat.pow_mul]
      exact Nat.pow_lt_pow_left Nat.lt_two_pow_self hk.ne'
    rw [Nat.pow_mul]
    exact (Nat.pow_le_pow_right (Nat.factorial_pos b) ht).trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  refine le_trans (b:=a ((i/2)^k)^(i/2)) ?_
    (Nat.pow_le_pow_right (positive (Nat.pow_pos (by omega))) (by omega))
  rw [show a ((i/2)^k)^(i/2) = (∏ _r ∈ Finset.range (i/2), a ((i/2)^k)) by
    rw [Finset.prod_const,Finset.card_range]]
  exact Finset.prod_le_prod' (fun r hr => term_mono
    (Nat.pow_le_pow_left (Finset.mem_range.mp hr) _))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.rootProduct_pos
#print axioms A211384Rounding.LastFall.cover_power
#print axioms A211384Rounding.LastFall.cover_short
