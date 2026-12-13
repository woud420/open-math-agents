import A211384CompositeCube
import A211384ABCTwo

/-!
# Light primes at composite unit steps

A unit step with at least three prime factors in the index has a large
product of primes occurring once or twice outside the term at its
least prime factor. For a product of two primes the same conclusion
holds with multiplicity at most three. No restriction is imposed on
the factorization of the sequence values.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 1600000

variable {A B S n p : ℕ}

theorem budget (hb : 0<B) (ha : A=B+1) (hd : S∣A*B)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L A) (k : ℕ) :
    (((k:ℝ)+1)*999/1000-2)*L A + ((k:ℝ)+1)*(L S-L (radical S)) <
      k*(L S+L (mass (A*B) S k)) := by
  have hA : 0<A := by omega
  have hab := Nat.mul_pos hA hb
  have hs := Nat.pos_of_dvd_of_pos hd hab
  obtain ⟨T,he⟩ := hd
  have hT := Nat.pos_of_mul_pos_left (show 0<S*T by rwa [←he])
  have h₀ := log_radical_bound (1/1000) (by norm_num) (by norm_num) B 1 A
    hb (by decide) ha.symm (by simp) ht
  rw [mul_one,mul_comm B A] at h₀
  change (1-1/1000)*L A < L (radical (A*B)) at h₀
  have h₁ := mass_estimate (A:=A) (B:=B) (X:=S) (Y:=1) hT (by simpa)
    (by rw [mul_one];exact he) k
  rw [gain,mul_one] at h₁
  have h₂ := rad_mul hs hT
  rw [←he] at h₂
  have h₃ := congrArg L he
  rw [lmul hA hb,lmul hs hT] at h₃
  linarith only [h₀,h₁,h₂,h₃,lmono hb (show B≤A by omega),
    mul_le_mul_of_nonneg_left h₀.le (Nat.cast_nonneg (α:=ℝ) k)]

theorem budget_plain (hb : 0<B) (ha : A=B+1) (hd : S∣A*B)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L A) (k : ℕ) :
    (((k:ℝ)+1)*999/1000-2)*L A < k*(L S+L (mass (A*B) S k)) := by
  have hs := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (show 0<A by omega) hb)
  exact lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr (rad_le hs)))) (budget hb ha hd ht k)

theorem mass_two (hb : 0<B) (ha : A=B+1) (hd : S∣A*B)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L A) (hs : S^5≤A^2) :
    A < mass (A*B) S 2 ^ 11 := by
  have hs₀ := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (show 0<A by omega) hb)
  have h₀ := budget_plain hb ha hd ht 2
  have h₁ := lmono (pow_pos hs₀ 5) hs
  by_contra! h₂
  have h₃ := lmono (pow_pos (mass_pos ..) 11) h₂
  rw [lpow,lpow] at h₁
  rw [lpow] at h₃
  norm_num at h₀ h₁ h₃
  linarith only [h₀,h₁,h₃,lpos (show 1<A by omega)]

theorem mass_three (hb : 0<B) (ha : A=B+1) (hd : S∣A*B)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L A) (hs : S^2≤A) :
    A < mass (A*B) S 3 ^ 7 := by
  have hs₀ := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (show 0<A by omega) hb)
  have h₀ := budget_plain hb ha hd ht 3
  have h₁ := lmono (pow_pos hs₀ 2) hs
  by_contra! h₂
  have h₃ := lmono (pow_pos (mass_pos ..) 7) h₂
  rw [lpow] at h₁ h₃
  norm_num at h₀ h₁ h₃
  linarith only [h₀,h₁,h₃,lpos (show 1<A by omega)]

theorem min_cube (hn : 1<n) (hc : ¬n.Prime)
    (hs : ¬(n/n.minFac).Prime) : n.minFac^3≤n := by
  have h₁ := Nat.minFac_le_div (by omega : 0<n) hc
  have h₂ := Nat.minFac_prime (show n≠1 by omega)
  have h₃ := Nat.minFac_prime (show n/n.minFac≠1 by have := h₂.two_le;omega)
  have h₄ := Nat.minFac_le_of_dvd h₃.two_le
    ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
  have h₅ := Nat.minFac_sq_le_self (show 0<n/n.minFac from h₂.pos.trans_le h₁) hs
  rw [pow_succ]
  exact (Nat.le_div_iff_mul_le h₂.pos).mp ((Nat.pow_le_pow_left h₄ _).trans h₅)

theorem composite (hn : 9≤n) (hc : ¬n.Prime) (hu : a n=a (n-1)+1)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L (a n)) :
    let M := fun k => mass (a n*a (n-1)) (a n.minFac) k
    a n < M 3 ^ 7 ∧ (¬ (n/n.minFac).Prime → a n < M 2 ^ 11) := by
  have hp := Nat.minFac_prime (show n≠1 by omega)
  have h₁ : a n.minFac ∣ a n*a (n-1) :=
    dvd_mul_of_dvd_left (term_dvd (Nat.minFac_dvd _)) _
  have hb := pos (n-1) (by omega)
  refine ⟨mass_three hb hu h₁ ht ?_,fun hs =>
    mass_two hb hu h₁ ht (cube_floor hp (min_cube (by omega) hc hs))⟩
  by_cases h₂ : n.minFac=2
  · rw [h₂,show (a 2)^2=9 by decide]; exact hn.trans (increasing.id_le _)
  exact (square_floor hp (by have := hp.two_le;omega)).trans
    (increasing.monotone (Nat.minFac_sq_le_self (by omega) hc))

theorem eventually_composite :
    ∀ᶠ n : ℕ in atTop, ¬n.Prime → a n=a (n-1)+1 →
      let M := fun k => mass (a n*a (n-1)) (a n.minFac) k
      a n < M 3 ^ 7 ∧ (¬ (n/n.minFac).Prime → a n < M 2 ^ 11) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 9,
    h.eventually (eventually_ge_atTop (heightThreshold (1/1000) : ℝ))] with n hn ht hc hu
  exact composite hn hc hu (ht.trans (lmono (by omega) (increasing.id_le n)))

#print axioms eventually_composite

end A211384Composite
