import A211384WideWindow
import A211384WideSearch

/-!
# Effective obstruction at a square

At a square whose last p terms occupy width W, compare multiples
of two inside the window. A rough t bounds the lcm at one of the
compared indices by a small power of a term at scale p^(2−1/300).
No regularity assumption on a or the placement of primes is needed.
-/

namespace A211384Wide
open Finset A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1500

theorem rough_modulus {p t : ℕ} (hp : 2^147≤p) (ht : 1<t) (ht' : t≤p^2)
    (h : ∀ q∈t.primeFactors, p/4<q^290) :
    ∃ y, 0<y ∧ y^300 < p^599 ∧ t.properDivisors.lcm a ≤ a y^600 := by
  let w := p/4
  have hw : 2^145≤w := by unfold w;omega
  have hp₀ : 100≤p := by omega
  have hp₁ : p≤5*w := by unfold w;omega
  have h₀ : p^580 ≤ w^600 := by
    calc
      _ ≤ (5*w)^580 := Nat.pow_le_pow_left hp₁ _
      _ = (5^29)^20 * w^580 := by rw [mul_pow,←pow_mul]
      _ ≤ w^20 * w^580 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (le_trans (by decide : 5^29≤2^145) hw) _)
      _ = _ := by rw [←pow_add]
  have h₁ : t^290≤w^600 := (Nat.pow_le_pow_left ht' _).trans (by rw [←pow_mul];exact h₀)
  have h₂ := Sieve.rough_card hw (show 0<t by omega) h₁ h
  let r := t.minFac
  have hr := Nat.minFac_prime (show t≠1 by omega)
  have hd : r∣t := Nat.minFac_dvd t
  have hpr : r∈t.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩
  have h₃ : p<r^300 := by
    have h₄ : 5≤r^10 := (by decide : 5≤2^10).trans (Nat.pow_le_pow_left hr.two_le _)
    have h₅ : w<r^290 := h r hpr
    rw [show 300=10+290 by decide,pow_add]
    exact lt_of_le_of_lt hp₁ (Nat.mul_lt_mul_of_le_of_lt h₄ h₅ (pow_pos hr.pos _))
  let y := t/r
  have hy : 0<y := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hr.pos
  have h₄ : y^300 < p^599 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p)
    calc
      y^300 * p < y^300*r^300 := Nat.mul_lt_mul_of_pos_left h₃ (by positivity)
      _ = t^300 := by rw [←mul_pow,Nat.div_mul_cancel hd]
      _ ≤ (p^2)^300 := Nat.pow_le_pow_left ht' _
      _ = p^599*p := by rw [←pow_mul,←pow_succ]
  have h₅ : 0<∏ q∈t.primeFactors,a (t/q) := by
    apply prod_pos
    intro q hq
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hq
    exact pos _ (Nat.div_pos (Nat.le_of_dvd (by omega) hd') hp'.pos)
  have h₆ := Nat.le_of_dvd h₅ (lcm_dvd_of_cofactors (fun q hq => dvd_prod_of_mem _ hq)
    (show 0<t by omega))
  refine ⟨y,hy,h₄,h₆.trans ?_⟩
  calc
    _ ≤ ∏ _ ∈ t.primeFactors,a y := by
      apply prod_le_prod
      intro q hq
      obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hq
      exact SuperGrowth.increasing.monotone
        (Nat.div_le_div_left (Nat.minFac_le_of_dvd hp'.two_le hd') hr.pos)
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (pos _ hy) h₂

theorem power_gap {p : ℕ} (hp : 2^147≤p) :
    a (lower p) ≤ window p ∨ a (p^2) ≤ (a (half p)+1)*window p ∨
      ∃ y, 0<y ∧ y^300<p^599 ∧ a (lower p)^2 < a (p^2)*a y^600 := by
  obtain ⟨h₀,h₁,_,h₃,h₄⟩ := bounds (show 100≤p by omega)
  obtain ⟨t,hit,htj,ht⟩ := Sieve.rough_interval (show 2^145≤p/4 by omega) (lower p)
  rw [h₁] at htj
  refine (quotient_cost (by decide : 0<2) (by omega) hit htj h₃ h₄
    (by unfold window;omega)).imp_right (Or.imp_right fun h => ?_)
  obtain ⟨y,hy,hy',hm⟩ := rough_modulus hp (show 1<t by omega) (by omega) ht
  exact ⟨y,hy,hy',h.trans_le (Nat.mul_le_mul_left _ hm)⟩

theorem power_width {p : ℕ} (hp : 2^147≤p) :
    a (p^2) ≤ (a (half p)+1)*window p ∨
      ∃ y, 0<y ∧ y^300<p^599 ∧ a (lower p)^2 < a (p^2)*a y^600 := by
  rcases power_gap hp with h|h|h
  · have h₀ := (bounds (show 100≤p by omega)).2.1
    have h₁ := SuperGrowth.increasing.monotone (show lower p≤half p by omega)
    by_cases h₂ : a (p^2) ≤ (a (half p)+1)*window p
    · exact Or.inl h₂
    right
    refine ⟨1,by decide,by rw [one_pow]; exact Nat.one_lt_pow (by decide) (by omega),?_⟩
    have h₃ := Nat.mul_le_mul (show a (lower p)≤a (half p)+1 by omega) h
    rw [sq (a (lower p))]
    exact (h₃.trans_lt (lt_of_not_ge h₂)).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos (pos _ (by decide)) _))
  · exact Or.inl h
  exact Or.inr h

#print axioms power_width
end A211384Wide
