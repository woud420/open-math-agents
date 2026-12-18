import A211384Track21GcdLocal

/-!
# Earlier gcd ratios sharing one upper bound
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}

theorem deletion_missing (hp : 0<p) (hq : 0<q) (hr : 0<r) (ht : 0<t) :
    missing (upperG p q t) (sideG p q r t) ∣
      missing (a (p*q*t)) (pairBase p q (r*t)) := by
  apply (lift_iff (upperG_pos hp hq ht)).mp
  apply Nat.dvd_of_mul_dvd_mul_right (pairBase_pos hp hq ht)
  rw [upperG_eq hp hq ht,mul_right_comm (sideG ..)]
  have h₀ := Nat.mul_dvd_mul_right (sideG_dvd hp hq hr ht)
    (missing (a (p*q*t)) (pairBase p q (r*t)))
  rw [missing,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at h₀
  exact h₀

theorem deletion_dvd (hp : 0<p) (hq : 0<q) (hr : 1<r) (ht : 0<t) :
    missing (upperG p q t) (sideG p q r t) ∣ pairCarry p q (r*t) := by
  apply (deletion_missing hp hq (by omega) ht).trans
  have hl : t<r*t := by simpa using Nat.mul_lt_mul_of_pos_right hr ht
  exact Finset.dvd_lcm (f:=fun u => missing (a (p*q*u)) (pairBase p q (r*t)))
    (Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,hl⟩)

/-- Removing any divisor of the base makes the earlier upper gcd divide
the lcm of the two side gcds times a common factor strictly below G. -/
theorem First.gcd_bound (h : First p q (r*t)) (hr : 1<r) (ht : 0<t) :
    upperG p q t ∣ sideG p q r t * pairCarry p q (r*t) ∧
    factorG p q t ≤ upperG p q t ∧
    upperG p q t < sideG p q r t * factorG p q (r*t) := by
  have h₀ := (lift_iff (upperG_pos h.hp.pos h.hq.pos ht)).mpr
    (deletion_dvd h.hp.pos h.hq.pos hr ht)
  have hs := sideG_pos h.hp.pos h.hq.pos (by omega : 0<r) ht
  have hc := pairCarry_pos h.hp h.hq (Nat.mul_pos (by omega : 0<r) ht)
  exact ⟨h₀,h.prior_upperG ht (by simpa using Nat.mul_lt_mul_of_pos_right hr ht),
    (Nat.le_of_dvd (Nat.mul_pos hs hc) h₀).trans_lt
      (Nat.mul_lt_mul_of_pos_left h.carry_lt hs)⟩

def jointG (p q z : ℕ) := z.properDivisors.lcm
  (fun t => missing (upperG p q t) (sideG p q (z/t) t))

theorem jointG_dvd (hp : 0<p) (hq : 0<q) :
    jointG p q z ∣ pairCarry p q z := by
  apply Finset.lcm_dvd
  intro t ht
  have ht₀ := Nat.pos_of_mem_properDivisors ht
  obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp ht
  have he := Nat.div_mul_cancel hd
  have hr : 1<z/t := Nat.lt_of_mul_lt_mul_right (a:=t) (by rw [he,one_mul];exact hl)
  have h₀ := deletion_dvd hp hq hr ht₀
  rwa [he] at h₀

theorem First.jointG_bound (h : First p q z) :
    jointG p q z * (a (p*q*z)/M (p*q*z)) < factorG p q z ∧
    jointG p q z < factorG p q z := by
  have hz : 0<z := by have := h.hz;omega
  have h₀ := Nat.le_of_dvd (pairCarry_pos h.hp h.hq hz) (jointG_dvd h.hp.pos h.hq.pos)
  exact ⟨(Nat.mul_le_mul_right _ h₀).trans_lt h.joint.2,h₀.trans_lt h.carry_lt⟩

end A211384Track20
#print axioms A211384Track20.First.gcd_bound
#print axioms A211384Track20.First.jointG_bound
