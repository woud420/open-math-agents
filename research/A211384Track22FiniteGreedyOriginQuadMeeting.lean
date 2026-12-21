import A211384Track22FiniteGreedyOriginQuadSource

/-!
# An excess in the same row forces two incomparable sources when the directions differ
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginQuadPair (p q z b t : Nat) (l : Finset Nat) (i : Nat) :=
  ∃ u v n,0<u ∧ 0<v ∧ (u∣p*i ∧ ∀ j∈l,j≠i → ¬u∣p*j) ∧
    (v∣q*i ∨ ∃ j∈l,j≠i ∧ v∣p*q*j) ∧
    ¬u∣v ∧ ¬v∣u ∧ 0<n ∧ b<t^n ∧ t^n∣multiplier u ∧ t^n∣multiplier v ∧
    u<p*q*z ∧ v<p*q*z

theorem origin_quad_shared (hu : OriginQuadSource b t k x u) (hv : OriginQuadSource b t k y v)
    (ht : IsPrime t) : ∃ n,0<n ∧ b<t^n ∧ t^n∣multiplier u ∧ t^n∣multiplier v := by
  let n := (Nat.lcmUpto b).factorization t+1
  have hh : ¬t^n∣Nat.lcmUpto b := by
    rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (Nat.lcmUpto_pos b).ne']
    exact Nat.not_succ_le_self _
  exact ⟨n,Nat.succ_pos _,Nat.lt_of_not_ge (fun h=>hh (tie_lcm_dvd
    (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) h)),
    ((prime_iff.mp ht).pow_dvd_iff_le_factorization (mul_pos_of_step hu.1).ne').mpr hu.2.2.2,
    ((prime_iff.mp ht).pow_dvd_iff_le_factorization (mul_pos_of_step hv.1).ne').mpr hv.2.2.2⟩

theorem origin_quad_meet (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q)
    (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hh : max (originQuadRest p b i t l) (originQuadRest q b i t l) <
      min (originQuadHit p b i t) (originQuadHit q b i t))
    (hw : originQuadHit 1 b i t<min (originQuadHit p b i t) (originQuadHit q b i t)) :
    OriginQuadPair p q z b t l i := by
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have h₀ := max_lt hh hw
  obtain ⟨u,hu⟩ := origin_quad_source (Nat.mul_pos hp' hi'.1) (lt_min_iff.mp h₀).1
  obtain ⟨v,hv⟩ := origin_quad_source (Nat.mul_pos hq' hi'.1) (lt_min_iff.mp h₀).2
  obtain ⟨n,hn,hb,h₁,h₂⟩ := origin_quad_shared hu hv ht
  have h₃ : ¬u∣i := by
    intro hd
    have hx := hu.high hi'.1 hd
    have hl' := le_max_right (max (originQuadRest p b i t l) (originQuadRest q b i t l))
      (originQuadHit 1 b i t)
    rw [originQuadHit,originLeafD,Nat.one_mul] at hl' hx
    exact Nat.not_le_of_gt hx hl'
  have h₄ : ¬v∣i := by
    intro hd
    have hx := hv.high hi'.1 hd
    have hl' := le_max_right (max (originQuadRest p b i t l) (originQuadRest q b i t l))
      (originQuadHit 1 b i t)
    rw [originQuadHit,originLeafD,Nat.one_mul] at hl' hx
    exact Nat.not_le_of_gt hx hl'
  have h₅ : Nat.gcd (p*i) (q*i)=i := by
    rw [Nat.gcd_mul_right,((Nat.coprime_primes (prime_iff.mp hp) (prime_iff.mp hq)).mpr hne).gcd_eq_one]
    simp
  refine ⟨u,v,n,hu.1,hv.1,⟨hu.2.1,hu.exclusive hp' hz hl
    (le_trans (le_max_left ..) (le_max_left ..))⟩,.inl hv.2.1,?_,?_,hn,hb,h₁,h₂,?_,?_⟩
  · exact fun h=>h₃ (h₅ ▸ Nat.dvd_gcd hu.2.1 (Nat.dvd_trans h hv.2.1))
  · exact fun h=>h₄ (h₅ ▸ Nat.dvd_gcd (Nat.dvd_trans h hu.2.1) hv.2.1)
  · exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hp' hi'.1) hu.2.1)
      (Nat.mul_lt_mul_of_le_of_lt (Nat.le_mul_of_pos_right _ hq') hi'.2.1 (Nat.mul_pos hp' hq'))
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hq' hi'.1) hv.2.1)
    (Nat.mul_lt_mul_of_le_of_lt (Nat.le_mul_of_pos_left _ hp') hi'.2.1 (Nat.mul_pos hp' hq'))

end A211384Rounding
#print axioms A211384Rounding.origin_quad_meet
