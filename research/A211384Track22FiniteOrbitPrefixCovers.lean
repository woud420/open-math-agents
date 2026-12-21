import A211384Track22FiniteOrbitPrefixCap
import A211384Track22FiniteTieFundStep

/-!
# A prime occurring once charges only the multiplier at its deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_other_covers (hp : 0<p) (hz : 0<z) (hi : i∈primeRows z)
    (hr : ¬z/i∣i) (hj : 0<j) (hl : j< i) (hd : j∣i) :
    a (p*j)∣orbitOther p z i*a z := by
  obtain ⟨⟨_,_,hi'⟩,_⟩ := (prime_rows_iff hz).mp hi
  obtain ⟨w,⟨hw,hv⟩,hd'⟩ := prime_cut_above (show CornerIndex i j from ⟨hj,hl,hd⟩)
  let r := z/i
  have hz' : z=r*i := (Nat.div_mul_cancel hi').symm
  have hw' : z=i/w*(r*w) := by
    rw [Nat.mul_left_comm,Nat.div_mul_cancel hw.2.2]
    exact hz'
  have hs := Nat.mul_pos (Nat.pos_of_mul_pos_right (by omega : 0<r*i)) hw.1
  have h₀ : r*w∈primeRows z := by
    apply (prime_rows_iff hz).mpr
    exact prime_cut_of_eq hv hw' ⟨hs,by rw [hw'];exact lt_index hv.large hs,
      by rw [hw'];exact Nat.dvd_mul_left ..⟩
  have h₁ : r*w≠i := fun h=>hr (show r∣i by exact ⟨w,h.symm⟩)
  have h₂ : cofaceFree p z (r*w)∣orbitOther p z i :=
    Finset.dvd_lcm (f:=cofaceFree p z) (Finset.mem_erase.mpr ⟨h₁,h₀⟩)
  exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p (Nat.dvd_mul_left_of_dvd hd' r)))
    ((residual_spec (positive (Nat.mul_pos hp hs))).mp h₂)

theorem orbit_unique_divides (hp : IsPrime p) (hz : 1<z) (hi : i∈primeRows z)
    (hr : ¬z/i∣i) (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    orbitUnique p z i∣multiplier (p*i) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hx := ((prime_rows_iff hz').mp hi).1
  rw [(orbit_unique_greedy hp hz hi he ha).2.1]
  exact tie_fund_charge hp hx.1 (Nat.dvd_mul_left_of_dvd (divides hx.2.2) _)
    (fun _ hj hl hd=>orbit_other_covers (Nat.zero_lt_of_lt hp.large) hz' hi hr hj hl hd)

end A211384Rounding
#print axioms A211384Rounding.orbit_other_covers
#print axioms A211384Rounding.orbit_unique_divides
