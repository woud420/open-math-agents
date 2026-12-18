import A211384Track21RatioSide

/-!
# The exact multiplier after a loss by a factor of three
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem no_rise (hz : 26≤z) (hc : ¬z.Prime) (hn : ¬Bad z)
    (hp : 1<p) (hw : narrow p z) :
    mult p z≤baseAt p z ∧ baseAt p z≤ mult p (z-1) := by
  have h₀ := le_of_not_gt fun hi => hn (narrow_descent hp hz hc hi hw)
  have h₁ := baseAt_eq (p:=p) (z:=z)
  have h₂ := Nat.mod_lt (mult p (z-1))
    (Nat.pos_of_mul_pos_right (by rw [pitch_eq hp (by omega)];exact modulus_pos (by
      have := Nat.le_mul_of_pos_left z (show 0<p by omega);omega) : 0<pitch p z*a z))
  change remAt p z<pitch p z at h₂
  refine ⟨?_,by omega⟩
  by_contra! hh
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh)
    (Nat.dvd_sub (pitch_dvd hp (by omega)) baseAt_dvd)
  omega

theorem narrow_round (hz : 26≤z) (hp : 1<p) (hw : narrow p z)
    (hm : 2*M (p*z)≤a (p*z)) :
    mult p z*a z<2*(baseAt p z*(a (z-1)+2)) := by
  have hl := Nat.le_mul_of_pos_left z (show 0<p by omega)
  have h₀ := greedy (p*z) (by omega)
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left (show z-1<z by omega)
    (show 0<p by omega))
  have h₂ := congrArg (· * a (z-1)) (baseAt_eq (p:=p) (z:=z))
  rw [add_mul,←mult_eq] at h₂
  unfold narrow beforeLast at hw
  rw [←mult_eq,mul_add]
  omega

theorem First.ratio_row (h : First p q z) (ht : 1<t) (hl : t<z)
    (hq : mult q z≤ mult q t) (hr : k*upperG p q z≤factorG p q z) :
    k*(mult p t*a t)< mult p z*a z := by
  have hz := h.hz
  have h₀ := h.earlier ht hl
  rw [rowProd,mul_comm (mult p t),mul_assoc] at h₀
  have h₁ := (Nat.mul_le_mul_right _ hq).trans_lt (h₀.trans_lt
    (increasing (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos h.hp.pos h.hq.pos))))
  rw [←upperG_eq h.hp.pos h.hq.pos (by omega)] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁
    (pair_gcd_pos h.hp.pos h.hq.pos (by omega : 0<z))
  have h₃ := (Nat.mul_le_mul_right _ hr).trans_lt h₂
  rw [mul_left_comm (factorG ..) (upperG ..),mul_comm (factorG ..) (pairBase ..),
    ←pair_budget,mul_comm k,mul_assoc] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_left h₃
  rw [mult_eq q z,mul_left_comm (mult p z),mul_left_comm k] at h₄
  exact Nat.lt_of_mul_lt_mul_left h₄

theorem First.ratio_three (h : First p q z) (hz : 26≤z)
    (hc : ¬z.Prime) (hn : ¬Bad z)
    (hr : 3*upperG p q z≤factorG p q z)
    (hp : narrow p z) (hq : narrow q z) :
    a (p*z)=M (p*z) := by
  have hh := no_rise hz hc hn h.hq.one_lt hq
  have h₁ := h.ratio_row (by omega : 1<z-1) (by omega) (hh.1.trans hh.2) hr
  have hl := Nat.le_mul_of_pos_left z h.hp.pos
  by_contra hm
  obtain ⟨r,h₀⟩ := modulus_dvd (show 3≤p*z by omega)
  have hr₀ : 2≤r := by
    have hv := pos _ (show 0<p*z by omega)
    rw [h₀] at hv hm
    have := Nat.pos_of_mul_pos_left hv
    by_contra! hg
    simp [show r=1 by omega] at hm
  have h₂ := narrow_round hz h.hp.one_lt hp (by rw [h₀,mul_comm];exact Nat.mul_le_mul_left _ hr₀)
  have h₃ := Nat.mul_le_mul_left (baseAt p z)
    (show 4≤a (z-1) from (by decide : 4≤a 3).trans (increasing.monotone (by omega)))
  have h₄ := Nat.mul_le_mul_right (a (z-1)) (no_rise hz hc hn h.hp.one_lt hp).2
  rw [mul_add] at h₂
  omega

end A211384Track20
#print axioms A211384Track20.no_rise
#print axioms A211384Track20.narrow_round
#print axioms A211384Track20.First.ratio_row
#print axioms A211384Track20.First.ratio_three
