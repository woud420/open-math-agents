import A211384Reflect19Relative

/-!
# Excluding small numbers of prime factors

If n is a least tight counterexample with a(n) a prime power, it is
either a product of at most two primes or has at least 38 distinct
prime divisors.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {r E : ℕ}

theorem power_count (h : Tight n) (he : ¬Earlier n) (hl : 3≤n.primeFactorsList.length)
    (hr : r.Prime) (hs : a n=r^E) : 38 ≤ n.primeFactors.card := by
  have hm := h.bad.1
  have hn : n≠0 := by omega
  have hE : 0<E := by
    have : n ≤ a n := increasing.id_le n
    by_contra! hh
    rw [show E=0 by omega,pow_zero] at hs
    omega
  let D := n.primeFactorsList.map (relative r E)
  have hp : D.Pairwise Incomparable := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_forall_sublist.mpr
    intro p q hsub
    have hd := hsub.prod_dvd_prod
    rw [Nat.prod_primeFactorsList hn,List.prod_cons,List.prod_cons,List.prod_nil,mul_one,mul_comm] at hd
    have hp := Nat.prime_of_mem_primeFactorsList (hsub.subset (by simp : p∈[p,q]))
    have hq := Nat.prime_of_mem_primeFactorsList (hsub.subset (by simp : q∈[p,q]))
    exact relative_pair h he hl hr hs hp hq hd
  have hu : ∀ d∈D, Allow d ∧ E%d=0 := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn).mp hp
    exact exponent_allowed h he hl hr hs hp hd
  have hh : (D.map (fun d => E/d)).sum = E := by
    have h₀ := exp_total h hr hs (dvd_of_eq (Nat.prod_primeFactorsList hn))
    rw [Nat.prod_primeFactorsList hn,hs] at h₀
    apply Eq.trans _ ((Nat.pow_right_inj hr.one_lt).mp h₀).symm
    unfold D
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn).mp hp
    exact (relative_exact h hr hs hp hd).2.2
  have hx : n.primeFactorsList.Nodup := by
    have h₀ := List.pairwise_map.mp hp
    apply List.Pairwise.imp _ h₀
    intro p q hpq
    exact fun ht => hpq.1 (by rw [ht])
  have ht := unit_sum hE hu hp hh
  rw [←Nat.toFinset_factors,List.toFinset_card_of_nodup hx]
  simpa [D] using ht

end A211384Reflect19
#print axioms A211384Reflect19.power_count
