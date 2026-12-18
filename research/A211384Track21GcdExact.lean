import A211384Track21GcdReduction

/-!
# Recovering the multiplier from the earlier common factors
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}

theorem deletion_exact (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    reducedSide p q r t * missing (a (p*q*t)) (pairBase p q (r*t))=upperG p q t := by
  apply Nat.eq_of_mul_eq_mul_left (pairBase_pos hp hq ht)
  rw [←mul_assoc,reducedSide_eq hp hq hr ht,sideCommon,←gcd_pairBase hp hq hr ht,
    missing,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),mul_comm (pairBase ..),
    upperG_eq hp hq ht]

theorem deletion_div (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    missing (a (p*q*t)) (pairBase p q (r*t))=upperG p q t/reducedSide p q r t := by
  have he := deletion_exact hp hq hr ht
  have hs := upperG_pos hp hq ht
  rw [←he] at hs
  rw [←he,Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right hs)]

theorem carry_reduced (hp : 0<p) (hq : 0<q) :
    pairCarry p q z=z.properDivisors.lcm
      (fun t => upperG p q t/reducedSide p q (z/t) t) := by
  apply Finset.lcm_congr rfl
  intro t ht
  have ht₀ := Nat.pos_of_mem_properDivisors ht
  obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp ht
  have h := deletion_div hp hq (Nat.div_pos hl.le ht₀) ht₀
  rwa [Nat.div_mul_cancel hd] at h

theorem upperG_decomposition (hp : p.Prime) (hq : q.Prime) (hz : 0<z) :
    upperG p q z=pairCarry p q z*(a (p*q*z)/M (p*q*z)) := by
  apply Nat.eq_of_mul_eq_mul_left (pairBase_pos hp.pos hq.pos hz)
  rw [mul_comm _ (upperG ..),upperG_eq hp.pos hq.pos hz]
  exact pair_at_product hp hq hz

theorem First.deletion_bound (h : First p q (r*t)) (hr : 1<r) (ht : 0<t) :
    reducedSide p q r t∣upperG p q t ∧
    upperG p q t / reducedSide p q r t ∣ pairCarry p q (r*t) ∧
    upperG p q t < reducedSide p q r t * factorG p q (r*t) := by
  have hr₀ : 0<r := by omega
  have he := deletion_exact h.hp.pos h.hq.pos hr₀ ht
  have hd : missing (a (p*q*t)) (pairBase p q (r*t)) ∣ pairCarry p q (r*t) := by
    apply Finset.dvd_lcm (f:=fun u => missing (a (p*q*u)) (pairBase p q (r*t)))
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by simpa using Nat.mul_lt_mul_of_pos_right hr ht⟩
  have hc := pairCarry_pos h.hp h.hq (Nat.mul_pos hr₀ ht)
  have hs := upperG_pos h.hp.pos h.hq.pos ht
  rw [←he] at hs
  refine ⟨⟨_,he.symm⟩,by rw [←deletion_div h.hp.pos h.hq.pos hr₀ ht];exact hd,?_⟩
  rw [←he]
  exact Nat.mul_lt_mul_of_pos_left ((Nat.le_of_dvd hc hd).trans_lt h.carry_lt)
    (Nat.pos_of_mul_pos_right hs)

end A211384Track20
#print axioms A211384Track20.carry_reduced
#print axioms A211384Track20.upperG_decomposition
#print axioms A211384Track20.First.deletion_bound
