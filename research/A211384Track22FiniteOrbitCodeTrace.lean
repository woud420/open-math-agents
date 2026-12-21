import A211384Track22FiniteOrbitCodeDivisors

/-!
# Tracing the full valuation up to the chain length error
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_trace (hq : IsPrime q) (hz : 0<z) (b u : Nat) (hx : 0<x) (hd : x∣z) :
    ∃ v, v∣x ∧ (v=1 ∨ v∈orbitCodeSites q z b u) ∧
      (a (q*x)).factorization u ≤ (a z).factorization u+
        (cofaceFree q z v).factorization u+(x.log2+2)*(Nat.lcmUpto b).factorization u := by
  let m := (Nat.lcmUpto b).factorization u
  let w := (a z).factorization u
  have hq' := Nat.zero_lt_of_lt hq.large
  by_cases he : w+(x.log2+2)*m<(a (q*x)).factorization u
  · have ha := joint_value_dvd (positive hx) (positive hz) (divides hd) u
    have hh : (a x).factorization u≤w+m := le_trans ha (Nat.le_add_right ..)
    let l := (a (q*x)).factorization u-((x.log2+2)*m+1)
    have hl : w≤l := by unfold l;omega
    have hk : l+m+(x.log2+1)*m<(a (q*x)).factorization u := by
      unfold l
      rw [Nat.add_mul,Nat.two_mul,Nat.add_mul,Nat.one_mul]
      rw [Nat.add_mul,Nat.two_mul] at he
      omega
    obtain ⟨v,hv,h₁,h₂,h₃⟩ := origin_raised_supply hq hx u _ m
      (le_trans hh (Nat.add_le_add_right hl m)) hk
    have hu : Nat.Prime u := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_prime _ hn] at h₃
      omega
    have h₄ := positive (Nat.mul_pos hq' hv)
    have h₅ := coface_free_pos (z:=z) hq' hv
    have h₆ : (cofaceFree q z v).factorization u=(a (q*v)).factorization u-w :=
      joint_value_residual h₄ (positive hz) _
    have h₇ : (a (q*x)).factorization u≤w+(cofaceFree q z v).factorization u+
        (x.log2+2)*m := by
      unfold l at h₂;omega
    exact ⟨v,h₁,.inr (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans h₁ hd,hz.ne'⟩,
      (hu.pow_dvd_iff_le_factorization (mul_pos_of_step (Nat.mul_pos hq' hv)).ne').mpr h₃,
      (hu.pow_dvd_iff_le_factorization h₅.ne').mpr (by change m+1≤_;omega)⟩),h₇⟩
  exact ⟨1,one_dvd _,.inl rfl,by unfold w m at he;omega⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_code_trace
