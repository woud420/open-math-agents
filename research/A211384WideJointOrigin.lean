import A211384WideJointMass
import A211384LowMass

/-!
# Rounding origins of all primes occurring exactly once

A prime appearing only once in a product of consecutive terms
cannot come from a divisor with two multiples in their index interval.
For its unique term a(n) take the least divisor d of n which contains
the prime. The rounding multiplier at d is forced to supply it exactly
once. The prefix through earlier divisors and every other sampled term
miss this prime.
-/

namespace A211384Wide
open A211384ABC A211384Research Finset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2000000

variable {r d b M n : ℕ}

theorem unique_source {S : Finset ℕ} (hs : ∀ i∈S, 0< i)
    (hr : r.Prime) (hd : r∣∏ i∈S,a i) (hm : (∏ i∈S,a i).factorization r≤1) :
    ∃ n∈S, r∣a n ∧ ∀ j∈S, r∣a j → n=j := by
  have ht : 0<∏ i∈S,a i := prod_pos fun i hi => pos _ (hs i hi)
  obtain ⟨n,hn,h₁⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff a).mp hd
  refine ⟨n,hn,h₁,fun j hj h₂ => ?_⟩
  by_contra h
  have h₃ := dvd_prod_of_mem a (show j∈S.erase n from mem_erase.mpr ⟨Ne.symm h,hj⟩)
  have h₄ : r^2∣∏ i∈S,a i := by
    rw [sq,←mul_prod_erase S a hn]
    exact mul_dvd_mul h₁ (h₂.trans h₃)
  have := (hr.pow_dvd_iff_le_factorization ht.ne').mp h₄
  omega

theorem least_source (hr : r.Prime) (hn : 0<n) (hd : r∣a n) :
    ∃ d∈n.divisors, r∣a d ∧ ¬r∣before n d ∧ (3≤d → r∣round d) := by
  let s := n.divisors.filter (fun i => r∣a i)
  have hs : s.Nonempty := ⟨n,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩,hd⟩⟩
  obtain ⟨d,hmem,hmin⟩ := exists_min_image s id hs
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hmem
  have h₂ : ¬r∣before n d := by
    intro h
    obtain ⟨i,hi,hh⟩ := A211384LowMass.of_lcm hr h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hi
    exact h₄.not_ge (hmin _ (mem_filter.mpr ⟨h₃,hh⟩))
  refine ⟨d,h₀,h₁,h₂,fun hh => ?_⟩
  rw [recurrence d hh] at h₁
  exact (hr.dvd_mul.mp h₁).resolve_right (fun h => h₂ (h.trans (A211384LowMass.earlier h₀)))

theorem single_multiple (h : n∈Ico b M) (hn : 0<n) (hd : d∣n)
    (hu : ∀ j∈Ico b M,d∣j → n=j) : n<b+d ∧ M≤n+d ∧ M-b<2*d := by
  obtain ⟨hn₀,hn₁⟩ := mem_Ico.mp h
  have h₀ := Nat.pos_of_dvd_of_pos hd hn
  have h₁ : n<b+d := by
    by_contra! h'
    have := hu (n-d) (mem_Ico.mpr ⟨by omega,by omega⟩) (Nat.dvd_sub hd dvd_rfl)
    omega
  have h₂ : M≤n+d := by
    by_contra! h'
    have := hu (n+d) (mem_Ico.mpr ⟨by omega,h'⟩) (dvd_add hd dvd_rfl)
    omega
  exact ⟨h₁,h₂,by omega⟩

def origins (b M n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => 3≤d ∧ n<b+d ∧ M≤n+d

theorem interval_origin (hb : 0<b) (hM : b+4≤M)
    (hr : r∈light (∏ i∈Ico b M,a i) 1 1) :
    ∃ n∈Ico b M, ∃ d∈origins b M n, M-b<2*d ∧ r∣round d ∧
      ¬r∣before n d ∧ r∣mass (round d) (before n d) 1 ∧
      (∀ j∈Ico b M, r∣a j → n=j) := by
  obtain ⟨hp,hd,_,he⟩ := A211384LowMass.mem (by decide : 0<1) hr
  have hs (i : ℕ) (hi : i∈Ico b M) : 0< i := hb.trans_le (mem_Ico.mp hi).1
  obtain ⟨n,hn,h₀,hu⟩ := unique_source hs hp hd he
  obtain ⟨d,hd',h₁,h₂,h₃⟩ := least_source hp (hs n hn) h₀
  have h₄ := (Nat.mem_divisors.mp hd').1
  obtain ⟨h₅,h₆,h₇⟩ := single_multiple hn (hs n hn) h₄
    (fun j hj hj' => hu j hj (h₁.trans (term_dvd hj')))
  have h₈ : 3≤d := by omega
  have h₉ : 0<∏ i∈Ico b M,a i := prod_pos fun i hi => pos _ (hs i hi)
  have h₁₀ := (A211384LowMass.round_dvd h₈).trans
    ((term_dvd h₄).trans (dvd_prod_of_mem a hn))
  exact ⟨n,hn,d,mem_filter.mpr ⟨hd',h₈,h₅,h₆⟩,h₇,h₃ h₈,h₂,
    A211384LowMass.inherit h₉ h₁₀ hp (h₃ h₈) h₂ he,hu⟩

#print axioms interval_origin
end A211384Wide
