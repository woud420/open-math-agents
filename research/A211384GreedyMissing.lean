import A211384GreedyRootBound

/-!
# The least multiplier for a missing divisor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def missing (x y : ℕ) := x / x.gcd y

theorem lift_iff {x y z : ℕ} (hx : 0<x) :
    x∣y*z ↔ missing x y∣z := by
  let g := x.gcd y
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hx
  have hx' : g*missing x y=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hy' : g*(y/g)=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc : (missing x y).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro h
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [hx',←mul_assoc,hy']
  intro h
  conv_lhs => rw [←hx']
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) h

theorem missing_pos {x : ℕ} (y : ℕ) (hx : 0<x) : 0<missing x y := by
  have h : x.gcd y*missing x y=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  exact Nat.pos_of_mul_pos_left (by omega : 0<x.gcd y*missing x y)

theorem width_pos {q : ℕ} (hq : 3≤q) : 0<width q := by
  have h : a q*width q=M (2*q) :=
    Nat.mul_div_cancel' (Finset.dvd_lcm (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_left q 2, by omega⟩))
  have h₁ := increasing (show 2*q-1<2*q by omega)
  have h₂ := greedy (2*q) (by omega)
  exact Nat.pos_of_mul_pos_left (by omega : 0<a q*width q)

theorem budget_ge {q r H : ℕ} (hq : 3≤q) (hr : 0<r) : r≤budget q H r := by
  have h₀ := Nat.mul_pos hr (width_pos hq)
  have h₁ := Nat.gcd_pos_of_pos_left (a (q-1)) (pos q (by omega))
  unfold budget
  dsimp only
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ h₁)
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ h₀)
  have : r≤r*(H+1) := Nat.le_mul_of_pos_right r (Nat.succ_pos H)
  omega

#print axioms lift_iff
#print axioms budget_ge
end A211384Greedy
