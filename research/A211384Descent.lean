import A211384OddSquare
import A211384HalfMillion

/-!
# Descent to the square inside a prime-power unit step

If p² divides n and p²−1 divides n−1, both predecessor terms divide
the one at n−1. In particular the base of the prime power cannot divide
a(p²−1). But the rounding gap at p², modulo a(p)−1, is a power of the
base with exponent reduced modulo the exponent at p. Only 1 survives.
-/

namespace A211384Descent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

private theorem gap {r s t x : ℕ} (hr : r.Prime) (ht : 0 < t) (hs : 0 < s)
    (hd : r^t-1 ∣ x) (hl : x < r^s) (hu : r^s ≤ x+r^t) (hx : ¬ r ∣ x) :
    r^s = x+1 := by
  let k := s%t
  have hk : k < t := Nat.mod_lt _ ht
  have h₃ : r^k < r^t := Nat.pow_lt_pow_right hr.one_lt hk
  have h₄ : 1 ≤ r^k := Nat.one_le_pow _ _ hr.pos
  have h₅ : r^k ≤ r^s := Nat.pow_le_pow_right hr.pos (Nat.mod_le ..)
  have hm : r^t-1 ∣ r^s-r^k := by
    have h := Nat.pow_sub_one_dvd_pow_sub_one r (dvd_mul_right t (s/t))
    have hpow : r^s = r^(t*(s/t))*r^k := by rw [← pow_add,Nat.div_add_mod]
    rw [hpow]
    simpa [Nat.sub_mul] using dvd_mul_of_dvd_left h (r^k)
  have hn : r^s-x ≡ r^k [MOD r^t-1] := by
    have h := (Nat.modEq_iff_dvd' (show r^s-x ≤ r^s by omega)).mpr
      (by rwa [show r^s-(r^s-x)=x by omega] : r^t-1 ∣ r^s-(r^s-x))
    exact h.trans ((Nat.modEq_iff_dvd' h₅).mpr hm).symm
  have hne : ¬ r ∣ r^s-x := by
    intro h
    have hh := Nat.dvd_sub (dvd_pow_self r hs.ne') h
    rw [show r^s-(r^s-x)=x by omega] at hh
    contradiction
  have hl' : r^s-x < r^t := by
    by_contra! h
    exact hne ((show r^s-x=r^t by omega).symm ▸ dvd_pow_self _ ht.ne')
  have hh : r^s-x = r^k := by
    rcases le_total (r^s-x) (r^k) with h|h
    · by_contra he
      have := Nat.le_of_dvd (by omega : 0 < r^k-(r^s-x)) ((Nat.modEq_iff_dvd' h).mp hn)
      omega
    · by_contra he
      have := Nat.le_of_dvd (by omega : 0 < r^s-x-r^k) ((Nat.modEq_iff_dvd' h).mp hn.symm)
      omega
  have hk0 : k = 0 := by
    by_contra hk'
    exact hne (hh.symm ▸ dvd_pow_self r hk')
  rw [hk0,pow_zero] at hh
  omega

theorem local_square {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : p^2 ∣ n) (hd' : p^2-1 ∣ n-1)
    (hn : IsPrimePow (a (p^2))) (hu : a n = a (n-1)+1) :
    a (p^2) = a (p^2-1)+1 := by
  obtain ⟨r,s,hr,hs0,he⟩ := (isPrimePow_nat_iff _).mp hn
  have hs := he.symm
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp
    (show a p ∣ r^s by rw [← hs]; exact term_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have h₀ : 3 ≤ p^2 := by nlinarith
  have ht0 : 0 < t := by
    have hge : p ≤ a p := increasing.id_le p
    by_contra! h
    rw [show t=0 by omega,pow_zero] at ht
    omega
  rw [hs]
  apply gap hr ht0 hs0
  · rw [← ht,OMA.A211384.prime_increment p hp3 hp,Nat.add_sub_cancel]
    exact term_dvd (by simpa using Nat.sub_dvd_pow_sub_pow p 1 2)
  · rw [← hs]
    exact increasing (by omega)
  · rw [← hs,← ht,← show modulus (p^2) = a p by
      simpa [modulus] using prime_power_lcm (k:=1) hp]
    exact step_bound _ h₀
  · intro h
    have h₁ := h.trans (term_dvd hd')
    have h₂ : r ∣ a (n-1)+1 := by
      rw [← hu]
      exact (dvd_pow_self r hs0.ne').trans (he.symm ▸ term_dvd hd)
    exact hr.not_dvd_one ((Nat.dvd_add_right h₁).mp h₂)

theorem square {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : p^2 ∣ n) (hd' : p^2-1 ∣ n-1)
    (hn : IsPrimePow (a n)) (hu : a n = a (n-1)+1) :
    a (p^2) = a (p^2-1)+1 ∧ IsPrimePow (a (p^2)) := by
  obtain ⟨r,v,hr,hv,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow hr).mp
    (show a (p^2) ∣ r^v by rw [he]; exact term_dvd hd)
  have hl : 0 < s := by
    have h₀ : 3 ≤ p^2 := by nlinarith
    have hge : p^2 ≤ a (p^2) := increasing.id_le (p^2)
    by_contra! h
    rw [show s=0 by omega,pow_zero] at hs
    omega
  have hv' := (isPrimePow_nat_iff _).mpr ⟨r,s,hr,hl,hs.symm⟩
  exact ⟨local_square hp hp3 hd hd' hv' hu,hv'⟩

theorem even_exponent {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k)
    (hn : IsPrimePow (a (p^(2*k)))) (hu : a (p^(2*k)) = a (p^(2*k)-1)+1) :
    a (p^2) = a (p^2-1)+1 ∧ ∃ m : ℕ, 2 ≤ m ∧ a (p^2) = (a p)^m := by
  obtain ⟨h₁,h₂⟩ := square hp hp3 (pow_dvd_pow p (by omega : 2 ≤ 2*k))
    (Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right 2 k)) hn hu
  exact ⟨h₁,A211384OddSquare.exact_power hp hp3 h₂ h₁⟩

/-- The descended square is itself a counterexample, so the finite
prefix excludes this pattern even at arbitrarily large indices. -/
theorem earlier {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd : p^2 ∣ n)
    (hd' : p^2-1 ∣ n-1) (hn : IsPrimePow (a n)) (hu : a n = a (n-1)+1) :
    500 < p ∧ 250000 < p^2 ∧ ¬ (p^2).Prime ∧
    IsPrimePow (a (p^2)) ∧ a (p^2) = a (p^2-1)+1 := by
  obtain ⟨h₁,h₂⟩ := square hp hp3 hd hd' hn hu
  have ht : 100 < p := lt_of_not_ge (fun h => no_small_square hn hp hp3 h hd)
  have hsq := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
  have hnp : ¬ (p^2).Prime := by
    intro h
    have hdiv := (Nat.dvd_prime h).mp (dvd_pow_self p (by decide : 2 ≠ 0))
    have : p < p^2 := by nlinarith
    omega
  have hl : 250000 < p^2 := by
    by_contra! h
    have := (A211384Stream.bounded (by omega : 1 < p^2) hnp h).mp h₁
    omega
  have hp' : 500 < p := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  exact ⟨hp',hl,hnp,h₂,h₁⟩

theorem minimal {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd : p^2 ∣ n)
    (hd' : p^2-1 ∣ n-1) (hn : IsPrimePow (a n)) (hu : a n = a (n-1)+1)
    (hmin : ∀ i : ℕ, 26 ≤ i → i < n → ¬ i.Prime → IsPrimePow (a i) →
      a i ≠ a (i-1)+1) : n = p^2 := by
  obtain ⟨_,hl,hc,hv,hs⟩ := earlier hp hp3 hd hd' hn hu
  have hn0 : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,show a 0=0 by decide] at hu
    omega
  exact le_antisymm (le_of_not_gt (fun h => hmin _ (by omega) h hc hv hs))
    (Nat.le_of_dvd hn0 hd)

end A211384Descent
