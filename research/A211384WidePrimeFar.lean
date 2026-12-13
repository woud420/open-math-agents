import A211384WidePrimeThin
import A211384BoxConclusion

/-!
# Simple prime factors absent from all small divisor terms

Let n=qt, with p<q prime and t<p. For fixed m and integer R>1 with
R^(m+1)≤k(p), discard n whose gcd with lcm(1,...,R) exceeds R^m.
If q≤pR, all the new divisors up to pR then divide q times that gcd.
Their contributions are controlled by one term of size at most √A.
If q>pR there are no divisors between p and pR.
-/

namespace A211384Wide
open A211384ABC A211384Box Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2000000

variable {p q t R m : ℕ}

theorem covered_index (hp : 0<p) (hq : p<q) (hq' : q.Prime)
    (ht : 0<t) (ht' : t<p)
    {d : ℕ} (hd : d∣q*t) (hd₀ : p<d) (hd' : d≤p*R) :
    q≤p*R ∧ d∣q*smoothPart (q*t) R := by
  have h₀ : q∣d := by
    by_contra h
    have h₁ := (hq'.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd
    exact hd₀.not_ge ((Nat.le_of_dvd ht h₁).trans ht'.le)
  refine ⟨(Nat.le_of_dvd (by omega) h₀).trans hd',?_⟩
  obtain ⟨j,rfl⟩ := h₀
  have hj : j≤R := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right j hq.le).trans hd') hp
  exact mul_dvd_mul dvd_rfl (small_divisor (Nat.mul_pos hq'.pos ht)
    ((dvd_mul_left ..).trans hd) hj)

theorem far_split (hp : 0<p) (hq : p<q) (hq' : q.Prime)
    (ht : 0<t) (ht' : t<p) :
    lateCharge (q*t) p ∣ (if q≤p*R then a (q*smoothPart (q*t) R) else 1) *
      lateCharge (q*t) (p*R) := by
  apply A211384LowMass.mass_dvd
  intro r hr
  obtain ⟨h₀,h₁,h₂,h₃⟩ := A211384LowMass.mem (early_pos _ _) hr
  have h₄ := pos _ (Nat.mul_pos hq'.pos ht)
  by_cases h : r∣earlyCost (q*t) (p*R)
  · obtain ⟨d,hd,hd'⟩ := ((Nat.prime_iff.mp h₀).dvd_finsetProd_iff a).mp h
    obtain ⟨h₅,h₆⟩ := mem_filter.mp hd
    obtain ⟨h₅,h₇⟩ := mem_Ioc.mp h₅
    have h₈ : p<d := by
      by_contra! hn
      exact h₂ (hd'.trans (dvd_prod_of_mem a (show d∈early (q*t) p from
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₅,hn⟩,h₆⟩)))
    obtain ⟨h₉,h₁₀⟩ := covered_index hp hq hq' ht ht' h₆ h₈ h₇
    rw [ite_eq_left h₉]
    exact dvd_mul_of_dvd_left (hd'.trans (term_dvd h₁₀)) _
  exact dvd_mul_of_dvd_right (A211384LowMass.inherit h₄ dvd_rfl h₀ h₁ h h₃) _

theorem far_large (hp : 0<p) (hq : p<q) (hq' : q.Prime)
    (ht : 0<t) (ht' : t<p) (hR : R^(m+1)≤k p) (hs : smoothPart (q*t) R≤R^m)
    (ha : a (k p*p)^2≤a (p^2))
    (hc : a (p^2)^3<lateCharge (q*t) p^4) :
    a (p^2)<lateCharge (q*t) (p*R)^4 := by
  let x := if q≤p*R then a (q*smoothPart (q*t) R) else 1
  have h₀ : 0<x := by
    unfold x
    split
    · exact pos _ (Nat.mul_pos hq'.pos (smooth_pos ..))
    decide
  have h₁ : x^2≤a (p^2) := by
    unfold x
    split
    · next h =>
      have h₂ : q*smoothPart (q*t) R≤k p*p := calc
        _ ≤ p*R*R^m := Nat.mul_le_mul h hs
        _ = R^(m+1)*p := by rw [pow_succ];ring
        _ ≤ _ := Nat.mul_le_mul_right _ hR
      exact (Nat.pow_le_pow_left (increasing.monotone h₂) 2).trans ha
    rw [one_pow]
    exact pos _ (by positivity)
  have h₂ : lateCharge (q*t) p≤x*lateCharge (q*t) (p*R) :=
    Nat.le_of_dvd (Nat.mul_pos h₀ (late_pos ..)) (far_split hp hq hq' ht ht')
  by_contra! h'
  apply hc.not_ge
  apply (Nat.pow_le_pow_left h₂ 4).trans
  rw [mul_pow,show 4=2*2 by decide,pow_mul x]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) h').trans_eq (by ring)

#print axioms far_large
end A211384Wide
