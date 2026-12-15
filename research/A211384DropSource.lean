import A211384DropScale

/-!
# Each odd prime power must already occur at another proper divisor
-/
namespace A211384Drop
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

private theorem max_member {n r : ℕ} (hn : 3≤n) (hr : r.Prime) :
    ∃ p∈n.primeFactors, ∀ k : ℕ, r^k ∣ M n → r^k ∣ a (n/p) := by
  have h₀ : n.primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  obtain ⟨p,hp,hpm⟩ := Finset.exists_max_image n.primeFactors
    (fun q => (a (n/q)).factorization r) h₀
  refine ⟨p,hp,?_⟩
  have ht : ∀ q∈n.primeFactors, 0<a (n/q) := by
    intro q hq
    obtain ⟨h,h',_⟩ := Nat.mem_primeFactors.mp hq
    exact pos _ (Nat.div_pos (Nat.le_of_dvd (by omega) h') h.pos)
  have h₁ : M n ∣ ((a (n/p)) * ∏ q ∈ n.primeFactors, (a (n/q))/r^((a (n/q)).factorization r)) := by
    apply from_cofactors (by omega)
    intro q hq
    have h₂ := (hr.pow_dvd_iff_le_factorization (ht q hq).ne').mpr (le_refl _)
    have h₃ := Nat.mul_dvd_mul ((hr.pow_dvd_iff_le_factorization (ht p hp).ne').mpr (hpm q hq))
      (Finset.dvd_prod_of_mem (fun q => (a (n/q))/r^((a (n/q)).factorization r)) hq)
    rwa [Nat.mul_div_cancel' h₂] at h₃
  have h₂ : r.Coprime (∏ q ∈ n.primeFactors, (a (n/q))/r^((a (n/q)).factorization r)) := by
    apply Nat.Coprime.prod_right
    intro q hq
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have h₃ := (hr.pow_dvd_iff_le_factorization (ht q hq).ne').mpr (le_refl _)
    have h₄ := Nat.mul_dvd_mul_left (r^(a (n/q)).factorization r) h
    rw [Nat.mul_div_cancel' h₃,←pow_succ] at h₄
    have := (hr.pow_dvd_iff_le_factorization (ht q hq).ne').mp h₄
    omega
  exact fun k h => (h₂.pow_left k).dvd_of_dvd_mul_right (h.trans h₁)

theorem old {n r : ℕ} (hn : 3≤n) (hv : mult 2 n=2) (hw : 2 < mult 2 (n-1))
    (hr : r.Prime) (hr' : 2<r) :
    ∃ p∈n.primeFactors, ¬r∣mult 2 (n/p) ∧
      ∀ k : ℕ, r^k∣a (2*n) → r^k∣a (n/p) := by
  obtain ⟨p,hp,ht⟩ := max_member hn hr
  have hv' : a (2*n) ∣ 4*M n := by
    obtain ⟨s,hs,ha,hl,_⟩ := falling hn (by decide : 0<2) (by decide : 0<1) hv hw
    rw [mult_eq 2 n,hv,ha,←mul_assoc]
    have hl' : s≤2 := by omega
    have h₄ : 2*s∣4 := by interval_cases s <;> decide
    exact Nat.mul_dvd_mul_right h₄ _
  have h₀ : r.Coprime 4 := by
    exact (hr.coprime_iff_not_dvd.mpr (show ¬r∣2 from
      fun h => hr'.not_ge (Nat.le_of_dvd (by decide) h))).pow_right 2
  have hh (k : ℕ) (h : r^k∣a (2*n)) : r^k∣a (n/p) :=
    ht k ((h₀.pow_left k).dvd_of_dvd_mul_left (h.trans hv'))
  refine ⟨p,hp,?_,hh⟩
  intro h
  obtain ⟨hl,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have h₁ := pos _ (Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) hd) hl.pos)
  have h₂ := (hr.pow_dvd_iff_le_factorization h₁.ne').mpr (le_refl _)
  have h₃ := Nat.mul_dvd_mul h h₂
  rw [←pow_succ',←mult_eq] at h₃
  have := (hr.pow_dvd_iff_le_factorization h₁.ne').mp (hh _
    (h₃.trans (term_dvd (Nat.mul_dvd_mul_left 2 (Nat.div_dvd_of_dvd hd)))))
  omega

#print axioms old
end A211384Drop
