import A211384Track20FirstCrossRatio
import A211384Track20FirstCrossCheck

/-!
# A uniform upper bound on the first binary crossing below the starting quotient
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19

theorem CrossLast.triple (hc : CrossLast 2 q z 1 d) (hx : 1<x)
    (hl : 6*x≤d) (hd : 2*(d/2)=d) : mult 3 x< mult 4 (d/2) := by
  let j := (d/2-1)/x+1
  have hx₀ : 0<x := by omega
  have hj : 0<j := Nat.succ_pos _
  have h₀ : d/2≤j*x ∧ j*x<d/2+x := by
    have h₁ := Nat.div_add_mod (d/2-1) x
    have h₂ := Nat.mod_lt (d/2-1) hx₀
    rw [show j*x=x*((d/2-1)/x)+x by unfold j;ring]
    omega
  have h₁ : 3*j*x<2*q*z := by
    have := hc.right
    rw [mul_assoc,mul_assoc]
    omega
  have h₂ := mono_product hc.source.prior (by decide : 0<3) hx hj (.inl (by decide)) h₁
  have h₃ := (Nat.mul_le_mul h₂ (increasing.monotone h₀.1)).trans_lt
    (by rw [←mult_eq];exact increasing (show 3*(j*x)<4*(d/2) by omega))
  rw [mult_eq 4 (d/2)] at h₃
  exact Nat.lt_of_mul_lt_mul_right h₃

theorem TopBase.binary_start (h : TopBase 2 q z) : 8645≤z := by
  by_contra! hz
  obtain ⟨r,t,ht,he,hs⟩ := h.toFirst.binary (by omega)
  have := h.maximal ht he
  omega

set_option exponentiation.threshold 1000 in
theorem TopBase.binary_square (h : TopBase 2 q z) (hc : CrossLast 2 q z 1 d)
    (hz : z≤851234) : d<z^2 := by
  by_contra! hd
  obtain ⟨i,r,hr,_,he,hb,_⟩ := h.binary_shape hc hd
  have h₀ := Nat.pow_le_pow_left h.binary_start 2
  have hv : 2*(d/2)=d := by rw [pow_succ',mul_assoc] at he;omega
  have h₁ := tripling_row.trans_lt (hc.triple (by decide) (by omega) hv)
  have h₂ := (hc.ratio hr he).2.2
  have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left (binary_cap h.hz hz) 2)
    (binary_power_cap (hb.trans hz))
  exact (by decide : ¬((2:ℕ)^907 < (2^352)^2*2^191)) (h₁.trans (h₂.trans_le h₃))

theorem First.binary_square (h : First 2 q z) :
    ∃ r t, TopBase 2 r t ∧ 2*r*t=2*q*z ∧ z≤t ∧ 8645≤t ∧
      (851234<t ∨ ∃ d, CrossLast 2 r t 1 d ∧ d<t^2) := by
  obtain ⟨r,t,ht,he,hz,_⟩ := h.top_base
  refine ⟨r,t,ht,he,hz,ht.binary_start,?_⟩
  rcases lt_or_ge 851234 t with hh|hh
  · exact .inl hh
  obtain ⟨d,hd⟩ := ht.toFirst.cross_last (by decide : 0<1) ht.hq.one_lt (.inr (by decide))
  exact .inr ⟨d,hd,ht.binary_square hd hh⟩

end A211384Track20
#print axioms A211384Track20.CrossLast.triple
#print axioms A211384Track20.TopBase.binary_start
#print axioms A211384Track20.TopBase.binary_square
#print axioms A211384Track20.First.binary_square
