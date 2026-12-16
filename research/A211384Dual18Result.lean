import A211384Dual18Seven

/-!
# Dichotomy for a first quotient two

If all earlier doubling quotients at indices at least eight are at
least four, some pair grows sevenfold or every deletion has quotient
in {4,5,6}, with all three attained. In the latter case the index is
odd and each complementary factor is 15, 21 or exceeds 2500000.

Without the four floor, the analogous fivefold test leaves only odd
indices with all deletions at three or four.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q n : ℕ}

theorem six_rows (hf : A211384Jump17.Failure 2 8 4 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) (hs : ¬Grows d 7) :
    Six d (largeRows d) := by
  have hd := low_double (le_trans (by decide : 7≤8) hf.start) hv
  have hw := hf.prior (d-1) (by omega) (by omega)
  have h₀ := (first_case hf hv he).1
  exact ⟨stripped hd hv (by omega) he (by rw [mult_eq,hv,h₀]),
    low_rows hf le_rfl,small_iff.mp hs⟩

theorem odd_seven (hf : A211384Jump17.Failure 2 8 4 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) (hs : ¬Grows d 7) :
    ¬2∣d ∧ Six d d.primeFactors ∧ Triad d d.primeFactors ∧
      ∀ p∈d.primeFactors, (d/p=15 ∨ d/p=21 ∨ 2500000<d/p) := by
  have hd := low_double (le_trans (by decide : 7≤8) hf.start) hv
  have hw := hf.prior (d-1) (by omega) (by omega)
  have h₀ := six_rows hf hv he hs
  have ho : ¬2∣d := by
    intro hd'
    have hp : 2∈largeRows d := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd',by omega⟩,by omega⟩
    have := h₀.all_rows hp
    have hl := half_nine (m:=d/2) (by omega)
      (by rw [Nat.mul_div_cancel' hd'];exact hv) (by rwa [show 4*(d/2)=2*d by omega])
    omega
  have hb (p) (hp : p∈d.primeFactors) : 8≤d/p := by
    by_contra! hh
    have := small_rows hd hv (by omega) he hp hh
    have hx := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    exact ho ((by omega : 2∣d/p).trans hx)
  have hh : largeRows d=d.primeFactors :=
    Finset.filter_true_of_mem (fun p hp => hb p hp)
  rw [hh] at h₀
  refine ⟨ho,h₀,h₀.mandatory,?_⟩
  intro p hp
  have h₁ := h₀.all_rows hp
  have h₂ := hb p hp
  by_cases hsmall : d/p=15 ∨ d/p=21
  · omega
  refine .inr (.inr ?_)
  by_contra! hh'
  have hx := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₃ : 155≤d/p := by
    by_contra! h'
    have h₄ : ∀ i : Fin 155, 8≤ i.val → ¬2∣i.val → table5 (2*i.val)/table5 i.val ≤ 6 →
        i.val=9 ∨ i.val=15 ∨ i.val=17 ∨ i.val=19 ∨ i.val=21 ∨ i.val=23 ∨ i.val=25 := by
      decide +kernel
    have hx' := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    have h₅ : ¬2∣d/p := fun h => ho (h.trans hx')
    have h₆ := h₄ ⟨d/p,h'⟩ h₂ h₅
    change table5 (2*(d/p))/table5 (d/p) ≤ 6 → _ at h₆
    unfold mult at h₁
    rw [←table_eq (2*(d/p)) (by omega) (by omega),
      ←table_eq (d/p) (by omega) (by omega)] at h₁
    have h₇ := h₆ (by omega)
    have h₈ := Nat.prime_of_mem_primeFactors hp
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk,_⟩ := h₀.mandatory
    have h₉ := Nat.dvd_of_mem_primeFactors hi
    have h₁₀ := Nat.dvd_of_mem_primeFactors hj
    have h₁₁ := Nat.dvd_of_mem_primeFactors hk
    have h₁₂ := Nat.prime_of_mem_primeFactors hi
    have h₁₃ := Nat.prime_of_mem_primeFactors hj
    have h₁₄ := Nat.prime_of_mem_primeFactors hk
    rw [←hx] at h₉ h₁₀ h₁₁
    have h₁₅ : ∀ r, r.Prime → r ∣ p*(d/p) → r=p ∨ r∈(d/p).primeFactors := by
      intro r hr hr'
      exact (hr.dvd_mul.mp hr').imp ((Nat.prime_dvd_prime_iff_eq hr h₈).mp)
        (fun h => Nat.mem_primeFactors.mpr ⟨hr,h,by omega⟩)
    have hi' := h₁₅ i h₁₂ h₉
    have hj' := h₁₅ j h₁₃ h₁₀
    have hk' := h₁₅ k h₁₄ h₁₁
    have h₁₆ (m : ℕ) (hm : d/p=m) {b : ℕ} (heq : m.primeFactors={b}) : False := by
      rw [hm,heq] at hi' hj' hk'
      simp only [Finset.mem_singleton] at hi' hj' hk'
      omega
    rcases h₇ with h|h|h|h|h|h|h
    · exact h₁₆ _ h (b:=3) (by decide +kernel)
    · exact hsmall (.inl h)
    · exact h₁₆ _ h (b:=17) (by decide +kernel)
    · exact h₁₆ _ h (b:=19) (by decide +kernel)
    · exact hsmall (.inr h)
    · exact h₁₆ _ h (b:=23) (by decide +kernel)
    exact h₁₆ _ h (b:=5) (by decide +kernel)
  have h₄ := initial_forty h₃ hh'
  rw [mult_eq] at h₄
  rcases h₁ with hu|hu|hu <;> rw [hu] at h₄ <;> omega

end A211384Dual18
#print axioms A211384Dual18.odd_seven
