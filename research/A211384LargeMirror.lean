import A211384ShiftedCrossing

/-!
# Many shifted crossings force a large individual common divisor

For 2 ≤ s with p+s prime and s² < p, write U=a(p−s), V=a(p−s+1),
A=a(p+s), B=a(p+s−1) and X=a(p). The adjacent multipliers u and
u+1 both differ from the corresponding U,V by less than A−U.
After multiplying these differences by the respective gcds they
are divisible by U,V. If V≥U+2, at least one difference is nonzero.

Suppose also p−s is prime, X prime, and 2U ≥ X−1. The shifted
crossings indexed by primes from p+s through p+r, r(s+r) ≤ p−s,
give K(A−U) < U for their count K. Hence one of gcd(U,A),gcd(V,B)
must be strictly larger than K.
-/

namespace A211384LargeMirror
open Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Joint A211384ShiftedCrossing

set_option maxHeartbeats 1600000

def tail (p s r : ℕ) := (shifts p r).filter (fun t => s ≤ t)

private theorem unique {U A u D K : ℕ}
    (hu : 0 < U) (hd : U ∣ A*u) (hg : U.gcd A ≤ K)
    (h₁ : u ≤ U+D) (h₂ : U ≤ u+D) (h₃ : K*D < U) :
    u=U := by
  have hpos := Nat.gcd_pos_of_pos_left A hu
  have hc := Nat.coprime_div_gcd_div_gcd hpos
  have hl : U / U.gcd A ∣ u := by
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hpos
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact hd
  have hr : U / U.gcd A ∣ U := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have hbig : D < U / U.gcd A := Nat.lt_of_mul_lt_mul_left
    (show U.gcd A * D < U.gcd A * (U/U.gcd A) by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
      exact (Nat.mul_le_mul_right D hg).trans_lt h₃)
  rcases lt_trichotomy u U with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hr hl)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hl hr)
    omega

theorem either {p s K : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hs' : s^2 < p)
    (ht : (p+s).Prime) (he : a (p^2) = (a p)^2)
    (hj : a (p-s)+2 ≤ a (p-(s-1))) (hc : K*(a (p+s)-a (p-s)) < a (p-s)) :
    K < (a (p-s)).gcd (a (p+s)) ∨ K < (a (p-(s-1))).gcd (a (p+s-1)) := by
  have hs₁ : s < p := by nlinarith
  have hp3 : 3 ≤ p := by nlinarith
  have hu₀ := positive (p-s) (by omega)
  have hv₀ := positive (p-(s-1)) (by omega)
  have hv := increasing (show p-(s-1) < p by omega)
  have ha := increasing (show p < p+s by omega)
  obtain ⟨u,hu,hu',h₁,h₂,h₃,_⟩ := adjacent hp hp3 he hs hs' ht
  have h₄ : a (p-(s-1)) ∣ a (p+s-1)*(u+1) := by
    rw [← h₂]
    apply term_dvd
    rw [Nat.pow_two_sub_pow_two]
    exact dvd_mul_left ..
  have hg := (residues hp hp3 he (by omega) hs').2.1
  have hu₁ : 2*a p ≤ a (p+s)+u := by
    by_contra! hh
    have h' : (a p)^2 < a (p+s)*u+a p := by unfold gap at hg; omega
    have h'' := Nat.mul_le_mul_left (a (p+s)) (show u+a (p+s)+1 ≤ 2*a p by omega)
    have hsq : 2*a p*a (p+s) ≤ (a p)^2+(a (p+s))^2 := by
      have hde : a (p+s) = a p + (a (p+s)-a p) := by omega
      rw [hde]
      nlinarith
    nlinarith
  by_contra! h
  have hu'':= unique hu₀ h₃ h.1 (by omega) (by omega) hc
  have hv' := unique hv₀ h₄ h.2 (D:=a (p+s)-a (p-s))
    (by omega) (by omega) (by omega)
  omega

private theorem no_even {p s : ℕ} (hp : p.Prime) (hp37 : 37 ≤ p)
    (hs : 2 ≤ s) (hs' : s^2 < p) (ht : (p+s).Prime)
    (hmin : ∀ j : ℕ, 26 ≤ j → j < p^2 → ¬ j.Prime → a j ≠ a (j-1)+1) :
    a (p-s)+2 ≤ a (p-(s-1)) := by
  have hs₁ : s+25 ≤ p := by
    by_cases h : s ≤ 12
    · omega
    · nlinarith
  have h₁ := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h₂ := Nat.odd_iff.mp (ht.odd_of_ne_two (by omega))
  have h₃ : ¬ (p-(s-1)).Prime := by
    intro h
    have h₄ := Nat.odd_iff.mp (h.odd_of_ne_two (by omega))
    omega
  have hp' : p ≤ p^2 := by nlinarith
  have hh := hmin _ (by omega) (by omega) h₃
  rw [show p-(s-1)-1=p-s by omega] at hh
  have := increasing (show p-s < p-(s-1) by omega)
  omega

theorem minimal {p s K : ℕ} (hp : p.Prime) (hp37 : 37 ≤ p)
    (hs : 2 ≤ s) (hs' : s^2 < p) (ht : (p+s).Prime) (he : a (p^2) = (a p)^2)
    (hc : K*(a (p+s)-a (p-s)) < a (p-s))
    (hmin : ∀ j : ℕ, 26 ≤ j → j < p^2 → ¬ j.Prime → a j ≠ a (j-1)+1) :
    K < (a (p-s)).gcd (a (p+s)) ∨ K < (a (p-(s-1))).gcd (a (p+s-1)) :=
  either hp hs hs' ht he (no_even hp hp37 hs hs' ht hmin) hc

theorem symmetric {p s r : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hs' : s^2 < p)
    (ht : (p+s).Prime) (ht' : (p-s).Prime) (hx : (a p).Prime)
    (hhalf : a (p-1) ≤ 2*a (p-s)) (hr : s ≤ r) (hr' : r*(s+r) ≤ p-s)
    (he : a (p^2) = (a p)^2) :
    #(tail p s r) < (a (p-s)).gcd (a (p+s)) ∨
      #(tail p s r) < (a (p-(s-1))).gcd (a (p+s-1)) := by
  have hs₁ : s+3 ≤ p := by nlinarith
  have hi : 3 ≤ p-s := by omega
  have ho : 2 ∣ p-s+1 := by
    have h := Nat.odd_iff.mp (ht'.odd_of_ne_two (by omega))
    omega
  have hn := OMA.A211384.even_after_prime (p-s+1) (by omega) ho (by simpa using ht')
  rw [Nat.add_sub_cancel] at hn
  have h := increasing (show p-s < p-s+1 by omega)
  have hj : a (p-s)+2 ≤ a (p-(s-1)) := by
    rw [show p-(s-1)=p-s+1 by omega]
    omega
  have hcop : ∀ j, 0 < j → j < p → (a j).Coprime (a p) := by
    intro j hj hj'
    exact (hx.coprime_iff_not_dvd.mpr (fun hd => (increasing hj').not_ge
      (Nat.le_of_dvd (positive j hj) hd))).symm
  have hj' : a (p-s)-a (p-s-1) ≤ a (p-s) / (a (p-s)).gcd (a (p-1)) := by
    rw [OMA.A211384.prime_increment _ hi ht',Nat.add_sub_cancel_left]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left ..))
      (Nat.gcd_pos_of_pos_left _ (by omega))
  obtain ⟨h₁,h₂⟩ := ends hp (by omega) (by omega) he hhalf (hcop _ ht'.pos (by omega))
    (hcop _ (by omega) (by omega)) hj'
  have h₃ : offset p (p-s) r ≤ p-s := by
    rw [offset,Nat.sub_sub_self (by omega : s ≤ p)]
    exact hr'
  have ht₁ := shifted (by omega) (by omega) (by omega) h₃ hp h₁ h₂
  have ht₂ : ∑ _ ∈ tail p s r, (a (p+s)-a (p-s)) ≤
      ∑ t ∈ tail p s r, (a (p+t)-a (p-s)+1) := by
    apply sum_le_sum
    intro t ht
    have := increasing.monotone (Nat.add_le_add_left (mem_filter.mp ht).2 p)
    omega
  rw [sum_const,smul_eq_mul] at ht₂
  exact either hp hs hs' ht he hj
    ((ht₂.trans (sum_le_sum_of_subset (filter_subset ..))).trans_lt ht₁)

end A211384LargeMirror
