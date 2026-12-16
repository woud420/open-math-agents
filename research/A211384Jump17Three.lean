import A211384Jump17Small
import A211384Jump17Two
import A211384Jump17Wide

/-!
# The first shortened interval requires at least three distinct prime factors
unless a prime-scale decrease has already occurred.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q x y k K r d l m : ℕ}

theorem close_case (hr₀ : 1<r) (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hq' : q<2*p)
    (hr : 12000≤p*r) (he : ¬Decrease (2*(p*q*r))) (h : Cap p q r 262143) : False := by
  have hl := hp.two_le
  have hl' := hq.two_le
  have ht := A211384Jump17.single he h hp.pos hq.pos (by omega)
    (x:=2*p-1) (by omega) (.inl (by omega)) (by
      rw [←mul_assoc 2,←mul_assoc 2]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) hq.pos) (by omega))
  have he' : ¬Decrease (2*(q*p*r)) := by rwa [mul_comm q p]
  have ht' := A211384Jump17.single he' h.swap hq.pos hp.pos (by omega)
    (x:=2*q-1) (by omega) (.inl (by omega)) (by
      rw [←mul_assoc 2,←mul_assoc 2]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) hp.pos) (by omega))
  refine clash he ht ht' hr
    (Nat.mul_le_mul_right _ (by omega)) ?_ ?_
  · rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
  rw [←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right (by have := Nat.mul_le_mul_right q hl; omega) (by omega)

theorem no_cap_strong (hf : p≠2 ∨ q≠5) (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hr : 1<r)
    (hm : 2500000<p*q*r) (he : ¬Decrease (2*(p*q*r))) (h : Cap p q r 262143) : False := by
  by_cases hu : 64≤q
  · exact wide hp hu hr hm he h
  have hr' : 24000≤p*r := by
    have := Nat.mul_le_mul_left (p*r) (show q≤64 by omega)
    rw [mul_right_comm] at this
    omega
  by_cases hp₂ : p=2
  · subst p
    by_cases h₅ : q=5
    · omega
    by_cases h₁₁ : q=11
    · subst q;exact A211384Jump17.eleven (by omega) he h
    exact binary_cases hq ho h₅ h₁₁ (by omega) he h
  have hp₃ : 3≤p := by have := hp.two_le;omega
  by_cases hq' : 11≤q
  · exact odd_cases hp hq hp₃ hq' ho (by omega) hm he h
  by_cases hq₀ : q<2*p
  · exact close_case hr hp hq ho hq₀ (by omega) he h
  have h₀ : p=3 ∧ q=7 := by
    have h₁ : q≠6 := by rintro rfl; revert hq; decide
    have h₂ : q≠8 := by rintro rfl; revert hq; decide
    have h₃ : q≠9 := by rintro rfl; revert hq; decide
    have h₄ : q≠10 := by rintro rfl; revert hq; decide
    omega
  obtain ⟨rfl,rfl⟩ := h₀
  have h₁ := A211384Jump17.interval he h (by decide) hr (l:=2) (by decide)
    (x:=5) (y:=4) (by decide) (by decide) (.inl (by decide)) (.inl (by decide))
    (by omega) (by omega) (by decide)
  have h₂ := A211384Jump17.interval he h (by decide) hr (l:=3) (by decide)
    (x:=4) (y:=3) (by decide) (by decide) (.inl (by decide)) (.inr (by decide))
    (by omega) (by omega) (by decide)
  exact clash he h₁ h₂ (by omega) (by omega) (by omega) (by omega)

theorem pair_bound (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hr : 1<r)
    (hm : 2500000<p*q*r) (he : ¬Decrease (2*(p*q*r))) :
    511*(a (p*r)*a (q*r)) < a (2*(p*q*r)-2)*a r := by
  by_cases hf : p≠2 ∨ q≠5
  · exact (Nat.mul_le_mul_right _ (show 511≤262143 by decide)).trans_lt
      (lt_of_not_ge (no_cap_strong hf hp hq ho hr hm he))
  push Not at hf
  obtain ⟨rfl,rfl⟩ := hf
  exact lt_of_not_ge (A211384Jump17.five (by omega) he)

theorem no_cap (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hr : 1<r)
    (hm : 2500000<p*q*r) (he : ¬Decrease (2*(p*q*r))) (h : Cap p q r 2) : False :=
  (pair_bound hp hq ho hr hm he).not_ge
    (h.trans (Nat.mul_le_mul_right _ (show 2≤511 by decide)))

theorem First.another (hf : First m) (he : ¬Decrease (2*m))
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (ho : p<q) :
    ∃ t ∈ m.primeFactors, t≠p ∧ t≠q := by
  have hm := hf.large
  obtain ⟨hp',hp₀,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq',hq₀,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨r,rfl⟩ := (Nat.coprime_primes hp' hq').mpr ho.ne |>.mul_dvd_of_dvd_of_dvd hp₀ hq₀
  have hr : 1<r := by
    by_contra! hh
    interval_cases r
    · omega
    rw [mul_one] at hf he
    exact hf.no_semi he hp' hq'
  by_contra! h
  exact no_cap hp' hq' ho hr hm he (no_other hf he hp' hq' (by omega)
    (fun t ht => or_iff_not_imp_left.mpr (h t ht)))

theorem First.three (hf : First m) (he : ¬Decrease (2*m)) : 3≤ m.primeFactors.card := by
  have hm := hf.large
  obtain ⟨p,hp,h₀⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  have hp' := Nat.mem_primeFactors.mpr ⟨hp,h₀,by omega⟩
  obtain ⟨q,hq,hpq⟩ : ∃ q ∈ m.primeFactors, q≠p := by
    by_contra! h
    have h₁ : m.primeFactors={p} :=
      Finset.ext fun t => by
        simp only [Finset.mem_singleton]
        exact ⟨h t,by rintro rfl;exact hp'⟩
    have h₂ := Nat.prod_primeFactors_pow_factorization (show m≠0 by omega)
    rw [h₁,Finset.prod_singleton] at h₂
    exact hf.not_power hp _ h₂
  obtain ⟨t,ht,htp,htq⟩ : ∃ t ∈ m.primeFactors, t≠p ∧ t≠q := by
    rcases hpq.lt_or_gt with h|h
    · obtain ⟨t,ht,h₁,h₂⟩ := hf.another he hq hp' h
      exact ⟨t,ht,h₂,h₁⟩
    exact hf.another he hp' hq h
  have hs : ({t,q,p} : Finset ℕ) ⊆ m.primeFactors := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  have hc := Finset.card_le_card hs
  simpa [htp,htq,hpq] using hc

end A211384Jump17
#print axioms A211384Jump17.no_cap_strong
#print axioms A211384Jump17.pair_bound
#print axioms A211384Jump17.no_cap
#print axioms A211384Jump17.First.another
#print axioms A211384Jump17.First.three
