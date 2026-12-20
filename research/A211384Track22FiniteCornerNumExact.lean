import A211384Track22OriginCornerPrice
import A211384Track22FiniteCornerWitnessDescent

/-!
# Exact numerator from earlier values and one deletion per prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def primeRows (z : Nat) := z.properDivisors.filter (fun i=>(z/i).Prime)

theorem prime_rows_iff (hz : 0<z) : i∈primeRows z ↔ PrimeCut z i := by
  rw [primeRows,Finset.mem_filter,corner_row_iff hz]
  rw [←prime_iff,PrimeCut]

theorem corner_num_exact (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    cornerNum p q z=(primeRows z).lcm (cutNum p q z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  apply Nat.dvd_antisymm
  · apply corner_num_finish hp hq hz he ha hb
    intro r w hr hw
    have hw' := Nat.pos_of_mul_pos_left (show 0<r*w by omega)
    have hi : CornerIndex z w :=
      ⟨hw',by rw [hw];exact lt_index hr.large hw',by rw [hw];exact Nat.dvd_mul_left ..⟩
    exact Finset.dvd_lcm ((prime_rows_iff hz').mpr (prime_cut_of_eq hr hw hi))
  apply Finset.lcm_dvd
  intro w hw
  exact cut_num_dvd hp' hq' hz' ((prime_rows_iff hz').mp hw).1

theorem corner_num_attained (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (ht : IsPrime t) (hd : t^k∣cornerNum p q z) :
    ∃ w, PrimeCut z w ∧ t^k∣cutNum p q z w := by
  obtain ⟨r,w,c,hr,hw,hw',hm,hc⟩ := rung_clean_modulus hp hq hz he ha hb ht
  refine ⟨w,prime_cut_of_eq hr hw hw',?_⟩
  apply (hc.pow_left k).dvd_of_dvd_mul_left
  apply Nat.dvd_trans hd
  apply (residual_spec (Nat.mul_pos (positive (Nat.zero_lt_of_lt hz)) (modulus_pos _))).mpr
  rw [hm,Nat.mul_left_comm (a z),Nat.mul_assoc c]
  apply Nat.mul_dvd_mul_left
  exact (residual_spec (Nat.mul_pos (positive (Nat.zero_lt_of_lt hz))
    (positive (Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_of_lt hp.large)
      (Nat.zero_lt_of_lt hq.large)) hw'.1)))).mp (Nat.dvd_refl _)

end A211384Rounding
#print axioms A211384Rounding.prime_rows_iff
#print axioms A211384Rounding.corner_num_exact
#print axioms A211384Rounding.corner_num_attained
