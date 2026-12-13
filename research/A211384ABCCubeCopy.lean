import A211384ABCLocate
import A211384BridgePowerTwist

/-!
# Where the last three copies of a prime cube must enter

The term at p+1 has exactly three copies. Each higher power up to
six either already divides the doubling quotient at p−1 or enters
through a later rounding multiplier at a multiple of q.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Research Finset Filter
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 30000

theorem cube_copy :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^3 →
        let E := a q
        let W := a (2*(p-1))/a (p-1)
        large_five p ∨ E^20<(a p)^9 ∨
        (a (p+1)).factorization r=3 ∧ (a (p^2-1)).factorization r=6 ∧
        (∀ k : ℕ, 4≤k → k≤6 → r^k ∣ W ∨
        ∃ t : ℕ, 3≤ t ∧ t ∣ 2*(p-1) ∧ r^k ∣ a (t*q) ∧
          (∀ j : ℕ, j ∣ 2*(p-1) → j< t → ¬r^k ∣ a (j*q)) ∧
          3 ≤ (modulus (t*q)).factorization r ∧
          (modulus (t*q)).factorization r < k ∧
          k ≤ (modulus (t*q)).factorization r + copies r (t*q) ∧
          (r^(k-(modulus (t*q)).factorization r)-1)*modulus (t*q) ≤ a (t*q-1)) := by
  filter_upwards [cube_fresh_half,eventually_ge_atTop 7] with p hc hp₀ hp hu q r hq hpq hr he E W
  let K := a (p-1)/a (q-1)
  rcases hc hp hu q r hq hpq hr he with hm|⟨H,_,_,_,_,_,h₀,_,_,h₁,_,hs⟩
  · exact .inl hm
  right
  rcases hs with hs|⟨_,_,_,_,_,_,_,_,_,_,h₂,_⟩
  · exact .inl hs
  right
  have hy : ¬r ∣ a (p-1) := fun h => h₀ (dvd_mul_of_dvd_right h _)
  have hy₀ := pos (p-1) (by omega)
  have hk : K ∣ a (p-1) := Nat.div_dvd_of_dvd (term_dvd (show q-1∣p-1 from ⟨2,by omega⟩))
  have hk₀ : 0<K := Nat.pos_of_dvd_of_pos hk hy₀
  have hK : ¬r ∣ K := fun h => hy (h.trans hk)
  have h₃ : (a (p+1)).factorization r=3 := by
    change a (p+1)=K*a q at h₂
    rw [h₂,Nat.factorization_mul hk₀.ne' (pos q hq.pos).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hK,zero_add,he,Nat.Prime.factorization_pow hr]
    simp
  refine ⟨h₃,h₁,?_⟩
  intro k hk₁ hk₂
  by_cases h : r^k ∣ W
  · exact .inl h
  right
  have h₄ : ¬r^k ∣ a (2*(p-1)) := by
    have hh : a (2*(p-1))=a (p-1)*W :=
      (Nat.mul_div_cancel' (term_dvd (dvd_mul_left _ 2))).symm
    rw [hh]
    exact fun h' => h (((hr.coprime_iff_not_dvd.mpr hy).pow_left k).dvd_of_dvd_mul_left h')
  have h₅ : r^k ∣ a (p^2-1) := by
    have h₅ := Nat.ordProj_dvd (a (p^2-1)) r
    rw [h₁] at h₅
    exact (pow_dvd_pow _ hk₂).trans h₅
  have h₆ : ¬r^k ∣ a (p+1) := by
    rw [hr.pow_dvd_iff_le_factorization (pos _ (by omega : 0<p+1)).ne',h₃]
    omega
  obtain ⟨t,ht,ht',ht₁,ht₂,ht₃⟩ := first_power hq hpq (by omega) hr h₅ h₆ h₄
  refine ⟨t,ht,ht',ht₁,ht₂,?_,ht₃⟩
  have hq' := hq.pos
  have h₇ : q < t*q := by simpa using Nat.mul_lt_mul_of_pos_right (show 1<t by omega) hq'
  have h₈ : r^3 ∣ modulus (t*q) := by
    rw [←he]
    exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,h₇⟩)
  have h₉ : modulus (t*q)≠0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    exact fun i hi => (pos i (Nat.pos_of_dvd_of_pos
      (Nat.mem_properDivisors.mp hi).1 (by omega))).ne'
  exact (hr.pow_dvd_iff_le_factorization h₉).mp h₈

#print axioms cube_copy
end A211384Bridge
