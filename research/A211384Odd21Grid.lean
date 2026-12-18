import A211384Odd21Chain
import A211384Aligned20Cross
import A211384Reflect19Through101

namespace A211384Odd21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

theorem tight_rough (hu : Tight n) (hp : p.Prime) (hd : p∣n) : 101<p := by
  have hn : 5000000<n := Nat.lt_of_not_ge fun h => A211384GreedyTable.Fifth.bounded _ h hu.bad
  have hp₀ := (hu.prime hp hd).1
  by_contra! hv
  have ht := Nat.mul_div_cancel' hd
  have hc : 600≤n/p := by
    by_contra! h
    have := Nat.mul_le_mul hv (show n/p≤599 by omega)
    omega
  exact (small_growth hp₀ hv hc).ne' (hu.mul (dvd_of_eq ht))

theorem tight_cross (hu : Tight n) (hp : p.Prime) (hd : p*x∣n) (hx : 0<x)
    (hs : 1< m) (hr : m∣p-1) (hc : a m*a x<a (m*x)) :
    Cross x ((p-1)/m) m := by
  have hp₀ := (hu.prime hp ((dvd_mul_right ..).trans hd)).1
  have ht : 0< (p-1)/m := Nat.pos_of_mul_pos_right
    (show 0<(p-1)/m*m by rw [Nat.div_mul_cancel hr]; omega)
  apply find_cross hx ht (by omega)
  rw [Nat.div_mul_cancel hr]
  have h₀ : mult x (p-1)=a x := by
    apply Nat.eq_of_mul_eq_mul_right (pos (p-1) (by omega))
    rw [←mult_eq,mul_comm x (p-1),hu.last hp hd,mul_comm]
  rw [h₀]
  apply Nat.lt_of_mul_lt_mul_right (a:=a m)
  rw [←mult_eq,mul_comm x m,mul_comm (a x)]
  exact hc

theorem at_all_scales (hu : Tight n) (hp : p.Prime) (hd : p*x∣n) (hx : 600≤x)
    (hs : 3≤ m) (ht : m≤101) (hr : m∣p-1) :
    Cross x ((p-1)/m) m :=
  tight_cross hu hp hd (by omega) (by omega) hr (small_growth hs ht hx)

theorem at_two (hu : Tight n) (hp : p.Prime) (hd : p*x∣n) (hx : 0<x) :
    mult 2 x=3 ∨ Cross x ((p-1)/2) 2 := by
  have ht := (hu.prime hp ((dvd_mul_right ..).trans hd)).1
  have h₂ : 2∣p-1 := by have := hp.eq_two_or_odd;omega
  have h₀ : 3∣a (n-1) := (show 3∣a 2 by decide).trans (term_dvd
    (h₂.trans (hu.prime hp ((dvd_mul_right ..).trans hd)).2.1))
  have h₁ : ¬3∣a x := by
    intro h
    have := h.trans (term_dvd ((dvd_mul_left ..).trans hd))
    have := hu.bad.2.2.2.2
    omega
  have h₃ : 3∣a (2*x) := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right ..))
  rw [mult_eq] at h₃
  have h₄ := (Nat.prime_three.dvd_mul.mp h₃).resolve_right h₁
  have h₅ := mult_lower hx 2
  by_cases h : mult 2 x=3
  · exact .inl h
  apply Or.inr
  apply tight_cross hu hp hd hx (by decide) h₂
  rw [mult_eq,show a 2=3 by decide]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pos _ hx)

end A211384Odd21
#print axioms A211384Odd21.tight_rough
#print axioms A211384Odd21.at_all_scales
#print axioms A211384Odd21.at_two
