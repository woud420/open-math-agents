import A211384TripleSplitWindows

/-!
# A simultaneous lower bound on every pairwise gcd of recovered rows
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple
variable {p q r : ℕ}

private theorem scale_choice (hp : 0<p) (hq : 64≤q) (hr : 0<r) (hn : 2500000<p*q*r) :
    ∃ k, 0<k ∧ ¬2∣k ∧ 63*k<q ∧ 500≤p*(5*k)*r := by
  by_cases h : 100≤p*r
  · exact ⟨1,by decide,by decide,by omega,by nlinarith⟩
  let k := 2*(50/(p*r))+3
  have h₀ := Nat.mul_pos hp hr
  have h₁ := Nat.div_mul_le_self 50 (p*r)
  have h₂ := Nat.mod_add_div 50 (p*r)
  rw [mul_comm (p*r)] at h₂
  have h₃ := Nat.mod_lt 50 h₀
  have h₄ : 100 ≤ k*(p*r) ∧ k*(p*r) ≤ 400 := by
    unfold k
    rw [add_mul,mul_assoc]
    omega
  refine ⟨k,by unfold k;omega,by unfold k;omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=p*r)
    rw [mul_assoc]
    rw [show q*(p*r)=p*q*r by ring]
    omega
  rw [show p*(5*k)*r = 5*(k*(p*r)) by ring]
  omega

theorem all_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    128*(common p q r)^2 < (cost p q r)^2 := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  by_cases h : 500 ≤ r
  · exact large_cost hp hq hr ho h hv he
  have hq' : 64≤q := by
    by_contra! hh
    have := Nat.mul_le_mul (Nat.mul_le_mul (show p≤63 by omega) hh.le) (show r≤500 by omega)
    omega
  obtain ⟨k,hk,hh,hl,hu⟩ := scale_choice hp.pos hq' hr.pos hn
  have hh' := two_windows hp hr.one_lt hk hh hl hu he (G:=common p q r) (C:=2*cost p q r)
    (charge hp hq hr he (by omega) hv) (common_pos hp.pos q hr.pos)
  rw [mul_pow] at hh'
  omega

theorem all_gcd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) (i j : ℕ) :
    12 ≤ (lowerTerms p (q*r) i).gcd (lowerTerms q (p*r) j) := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hw := double_floor (small he) (show 500≤p*q*r-1 by omega) (by omega)
  rw [gcd_rows hp hq hr hv (by omega)]
  have h := all_cost hp hq hr ho hv he
  have h₀ := pow_pos (common_pos hp.pos q hr.pos) 2
  by_contra! ha
  have := Nat.pow_le_pow_left (show cost p q r≤11 by omega) 2
  omega

end Triple

end A211384Short
#print axioms A211384Short.Triple.all_cost
#print axioms A211384Short.Triple.all_gcd
