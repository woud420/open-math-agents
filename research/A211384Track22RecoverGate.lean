import A211384Track22RecoverFrontParity

/-!
# The exact rounding criterion at every quotient level
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def gate (p i b : ℕ) : ℕ := b / K p i * K p i

theorem gate_dvd (p i b : ℕ) : K p i ∣ gate p i b :=
  Nat.dvd_mul_left _ _

theorem gate_le (p i b : ℕ) : gate p i b ≤ b :=
  Nat.div_mul_le_self _ _

theorem gate_iff (hp : 1 < p) (hi : 3 ≤ i) :
    b < Q p i ↔ gate p i b * a i ≤ a (p*i-1) := by
  constructor
  · exact fun hb => recover_floor hp hi (gate_dvd p i b) ((gate_le p i b).trans_lt hb)
  intro hh
  have hk := pitch_pos hp (by omega : 0 < i)
  have hv := positive (by omega : 0 < i)
  rw [gate, Nat.mul_assoc] at hh
  have hg := (Nat.le_div_iff_mul_le (Nat.mul_pos hk hv)).mpr hh
  rw [quotient_formula hp hi]
  exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_of_le hg)

theorem gate_before (hp : 1 < p) (hi : 3 ≤ i) :
    Q p i ≤ b ↔ a (p*i-1) < gate p i b * a i := by
  rw [←not_lt,gate_iff hp hi,not_le]

theorem gate_one (hp : 1 < p) (hi : 3 ≤ i) :
    gate p i b * (a (i-1)+1) ≤ a (p*i-1) →
    a (p*i-1) < gate p i b * (a (i-1)+2) →
    (b < Q p i ↔ a i = a (i-1)+1) := by
  intro hg hs
  rw [gate_iff hp hi]
  constructor
  · intro hh
    have := Nat.lt_of_mul_lt_mul_left (hh.trans_lt hs)
    have := gap (Nat.sub_le i 1)
    omega
  intro he
  rwa [he]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gate_dvd
#print axioms A211384Rounding.LastFall.gate_le
#print axioms A211384Rounding.LastFall.gate_iff
#print axioms A211384Rounding.LastFall.gate_before
#print axioms A211384Rounding.LastFall.gate_one
