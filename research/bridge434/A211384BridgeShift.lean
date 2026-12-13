import A211384BridgeZero
import A211384ShiftQuotient

/-!
# Every discrepancy at a small prime factor is nonzero for polynomial H

When q^1601 ≤ p, equality forces the width from cp to c(p+1)
to be at most Y. The translated prime-box estimate puts that width
strictly above p^D X whenever H ≤ p^(2D), for any fixed D.
-/

namespace A211384Bridge
open Filter Finset A211384LowMass A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

theorem nonvanishing (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ H : ℕ, 0 < H → H ≤ p^(2*D) →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      ∀ q ∈ (p^2-1).primeFactors, q^1601 ≤ p →
        0 < error p H ((p^2-1)/q) (anchor p q) := by
  filter_upwards [A211384Shift.zero_polynomial D,eventually_ge_atTop 3]
    with p h hp3 hp H hH hH' ha hb q hq hq'
  obtain ⟨hq₀,hq₁,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨R,hR⟩ := term_dvd (Nat.div_dvd_of_dvd hq₁)
  rw [mul_comm] at hR
  by_contra! he
  have he' := Nat.eq_zero_of_le_zero he
  have h₀ := (zero_anchor hp hH hq hR hb he').1
  let c := anchor p q
  have hc : p-1 = q*c := by
    rw [show c = (p-1)/q by simp [c,anchor,h₀],Nat.mul_div_cancel' h₀]
  have hd : (p^2-1)/q = c*(p+1) := by
    apply Nat.eq_of_mul_eq_mul_left hq₀.pos
    rw [Nat.mul_div_cancel' hq₁,← mul_assoc,← hc,Nat.sub_mul,mul_add,mul_one,one_mul,← sq]
    have : p ≤ p^2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    omega
  have hw := (zero_shape hp.pos hH (quot_pos hq) hR hb he').2.2
  rw [hd] at hw
  exact hH'.not_gt (h q c H R hq' hc ha hw)

def cost (p H q : ℕ) := error p H ((p^2-1)/q) (anchor p q) / a (anchor p q)

theorem smooth_bound (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let N := p^2-1
      let S := a p*a (p-1)
      ∃ H : ℕ, 1 < H ∧ a N = a (p-1)*(a p*H+1) ∧
        (H ≤ p^(2*D) → (∀ q ∈ active N S 6, q^1601 ≤ p) →
        a (p^2) < (mass (a (p-1)*H+1) S 6 *
          (terminal N S 6 * ∏ q ∈ active N S 6, cost p H q)) ^ 100) := by
  filter_upwards [charge_product,nonvanishing D,eventually_ge_atTop 3]
    with p h₀ h₁ hp3 hp hu N S
  obtain ⟨H,hh,hb,hbound⟩ := h₀ hp hu
  refine ⟨H,hh,hb,?_⟩
  intro hH hs
  have ha : a (p^2) = a p*(a (p-1)*H+1) := by
    rw [hu,hb,OMA.A211384.prime_increment _ hp3 hp]
    ring
  have he : (∏ q ∈ active N S 6, charge p H q) = ∏ q ∈ active N S 6, cost p H q := by
    apply prod_congr rfl
    intro q hq
    have hp' := h₁ hp H (by omega) hH ha hb q (mem_filter.mp hq).1 (hs q hq)
    simp only [charge,limit,cost,ite_eq_right hp'.ne']
  rw [← he]
  exact hbound

end A211384Bridge

#print axioms A211384Bridge.nonvanishing
#print axioms A211384Bridge.smooth_bound
