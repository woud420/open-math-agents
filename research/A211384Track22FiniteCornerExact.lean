import A211384Track22FiniteCornerCell

/-!
# The exact denominator as an lcm over pairs of proper divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerPairs (z : Nat) := z.properDivisors ×ˢ z.properDivisors

theorem corner_row_iff (hz : 0<z) : i∈z.properDivisors ↔ CornerIndex z i := by
  rw [Nat.mem_properDivisors]
  exact ⟨fun h=>⟨Nat.pos_of_dvd_of_pos h.1 hz,h.2,h.1⟩,fun h=>⟨h.2.2,h.2.1⟩⟩

theorem corner_pairs_iff (hz : 0<z) :
    (i,j)∈cornerPairs z ↔ CornerIndex z i ∧ CornerIndex z j := by
  rw [cornerPairs,Finset.mem_product,corner_row_iff hz,corner_row_iff hz]

theorem CornerCovered.extend (h : CornerCovered p q z i j b) (hd : b∣c) :
    CornerCovered p q z i j c :=
  Nat.dvd_trans h (Nat.mul_dvd_mul_right hd _)

theorem corner_raw_spec (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerRaw p q z i j∣b ↔ CornerCovered p q z i j b :=
  residual_spec (Nat.mul_pos (positive (Nat.mul_pos hp hi.1))
    (positive (Nat.mul_pos hq hj.1)))

theorem corner_raw_need (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) :
    cornerRaw p q z i j∣requirement p q z :=
  corner_restrict (Nat.mul_pos (positive (Nat.mul_pos hp hi.1)) (positive (Nat.mul_pos hq hj.1)))
    (Nat.mul_pos (positive (Nat.mul_pos hp hz)) (positive (Nat.mul_pos hq hz)))
    (Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left _ hi.2.2))
      (divides (Nat.mul_dvd_mul_left _ hj.2.2))) (Nat.dvd_refl _)

theorem corner_exact (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z=(cornerPairs z).lcm (fun u=>cornerRaw p q z u.1 u.2) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  apply Nat.dvd_antisymm
  · apply corner_finish hp hq hz ha hb
    intro i j hi hj
    exact (corner_raw_spec hp' hq' hi hj).mp
      (Finset.dvd_lcm ((corner_pairs_iff hz).mpr ⟨hi,hj⟩))
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  exact corner_raw_need hp' hq' hz hi hj

end A211384Rounding
#print axioms A211384Rounding.corner_row_iff
#print axioms A211384Rounding.corner_pairs_iff
#print axioms A211384Rounding.CornerCovered.extend
#print axioms A211384Rounding.corner_raw_spec
#print axioms A211384Rounding.corner_raw_need
#print axioms A211384Rounding.corner_exact
