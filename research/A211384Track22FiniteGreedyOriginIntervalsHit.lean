import A211384Track22FiniteGreedyOriginIntervalsPairs

/-!
# Every valuation level in a shared private row is covered by a collision
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_band_off (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z)
    (hu : 0<u) (hk : k∈originBand b t u) (hh : originQuadRest p b i t l≤k) :
    ∀ j∈l,j≠i → ¬u∣p*j := by
  intro j hj hne hd
  have hx := Nat.mul_pos hp ((prime_rows_iff hz).mp (hl hj)).1.1
  have hv := origin_leaf_positive hp hz (Finset.Subset.trans (Finset.erase_subset i l) hl) b
  exact Nat.not_le_of_gt (origin_band_under hu hx hd hk) (le_trans
    (joint_value_dvd (origin_damped_pos (by decide) hx) hv
      (Finset.dvd_lcm (f:=originLeafD p b) (Finset.mem_erase.mpr ⟨hne,hj⟩)) t) hh)

theorem origin_band_meet (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q)
    (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l)
    (hh : max ((originFull z b).factorization t)
      (max (originQuadRest p b i t l) (originQuadRest q b i t l))≤k)
    (hw : k<min (originQuadHit p b i t) (originQuadHit q b i t)) :
    ∃ v∈originBandPairs p q z l i,k∈originBand b t v.1 ∧ k∈originBand b t v.2 := by
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨u,hu,hu',hk⟩ := origin_band_source (Nat.mul_pos hp' hi'.1) (lt_min_iff.mp hw).1
  obtain ⟨v,hv,hv',hm⟩ := origin_band_source (Nat.mul_pos hq' hi'.1) (lt_min_iff.mp hw).2
  have h₀ : Nat.gcd (p*i) (q*i)=i := by
    rw [Nat.gcd_mul_right,((Nat.coprime_primes (prime_iff.mp hp) (prime_iff.mp hq)).mpr hne).gcd_eq_one]
    simp
  have hx := (max_le_iff.mp hh).1
  have hy := (max_le_iff.mp (max_le_iff.mp hh).2).1
  refine ⟨(u,v),Finset.mem_union.mpr (.inl (origin_band_enter hp' hq' hz hl hi hu'
    (origin_band_off hp' hz hl hu hk hy) (.inl hv') ?_ ?_)),hk,hm⟩
  · intro hd
    have hh' : u∣i := h₀ ▸ Nat.dvd_gcd hu' (Nat.dvd_trans hd hv')
    exact Nat.not_le_of_gt (origin_band_under hu hz (Nat.dvd_trans hh' hi'.2.2) hk) hx
  intro hd
  have hh' : v∣i := h₀ ▸ Nat.dvd_gcd (Nat.dvd_trans hd hu') hv'
  exact Nat.not_le_of_gt (origin_band_under hv hz (Nat.dvd_trans hh' hi'.2.2) hm) hx

end A211384Rounding
#print axioms A211384Rounding.origin_band_meet
