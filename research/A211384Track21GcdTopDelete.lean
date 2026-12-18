import A211384Track21GcdTopExact

/-!
# The deleted base has coprime coefficients

Once the modulus reaches Q_p(x), it contains the entire product.
This forces gcd(Q_p(x),Q_r(x))=1. The earlier p q rectangle
and the r p rectangle at q x are exact.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem TopBase.small_coprime (h : TopBase p q (r*x))
    (hr : r.Prime) (hrq : r<q) (ho : ¬2∣p ∨ ¬2∣r)
    (hx : 1<x) (hz : 26≤r*x)
    (hs : ∀ s ∈ (r*x).primeFactors, s≠p → s=r)
    (hb : 2*upperG p q (r*x) ≤ factorG p q (r*x))
    (hp : narrow p (r*x)) (hq : narrow q (r*x))
    (hn : ¬Bad (r*x)) :
    factorG p r x=1 ∧ upperG p r x=2 ∧
    mult q (p*x)=mult q x ∧ mult r (p*(q*x))=mult r (q*x) := by
  obtain ⟨_,he,h₀,h₁,h₂,_⟩ := h.small_exact hr hrq ho hx hz hs hb hp hq hn
  have hx₀ : 0<x := by omega
  have h₃ : mult p x * a (r*x) ∣ pairBase p r x := by
    rw [←he,pitch_eq h.hp.one_lt (by omega)]
    apply A211384Drop.from_cofactors (Nat.mul_pos h.hp.pos (Nat.mul_pos hr.pos hx₀))
    intro s hs'
    by_cases hsp : s=p
    · rw [hsp,Nat.mul_div_cancel_left _ h.hp.pos]
      exact Nat.dvd_lcm_right ..
    obtain ⟨hs₀,hd,_⟩ := Nat.mem_primeFactors.mp hs'
    have hv := (hs₀.dvd_mul.mp hd).resolve_left
      (fun hh => hsp ((Nat.prime_dvd_prime_iff_eq hs₀ h.hp).mp hh))
    rw [hs s (Nat.mem_primeFactors.mpr ⟨hs₀,hv,by omega⟩) hsp,mul_left_comm,
      Nat.mul_div_cancel_left _ hr.pos]
    exact Nat.dvd_lcm_left ..
  have h₄ := Nat.mul_dvd_mul_left (factorG p r x) h₃
  rw [mul_comm (factorG ..) (pairBase ..),←pair_budget] at h₄
  have h₅ : factorG p r x=1 := Nat.eq_one_of_dvd_one
    (Nat.dvd_of_mul_dvd_mul_right
      (Nat.mul_pos (h.hp.pos.trans_le (mult_lower hx₀ p)) (pos _ (Nat.mul_pos hr.pos hx₀)))
      (by rw [one_mul];exact h₄))
  have h₆ := upperG_eq h.hp.pos hr.pos hx₀
  rw [mul_assoc p r,mult_eq p (r*x),h₂,mul_assoc 2,pair_budget,h₅,mul_one] at h₆
  have h₇ := A211384Direct20.factor_identity q p hx₀
  rw [←h₀,mul_comm (mult q x)] at h₇
  have h₈ := A211384Direct20.factor_identity r p (Nat.mul_pos h.hq.pos hx₀)
  rw [mul_left_comm r q,←h₁,mul_comm (mult r (q*x))] at h₈
  exact ⟨h₅,Nat.eq_of_mul_eq_mul_right (pairBase_pos h.hp.pos hr.pos hx₀) h₆,
    Nat.eq_of_mul_eq_mul_left (h.hp.pos.trans_le (mult_lower hx₀ _)) h₇.symm,
    Nat.eq_of_mul_eq_mul_left (h.hp.pos.trans_le (mult_lower (Nat.mul_pos h.hq.pos hx₀) _)) h₈.symm⟩

end A211384Track20
#print axioms A211384Track20.TopBase.small_coprime
