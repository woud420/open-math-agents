import A211384Track20Period

/-!
# Every odd exponent represented in the previous quotient gives an exponent test for the doubling quotient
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
variable {j e L : ℕ}

theorem all_periods (hp : p.Prime) (hp₀ : 3≤p) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (p^2)=r^k) (he : 0<e) (he' : 2∣e)
    (ha : a p=r^e) (hk : k%2=1) (hv : v%2=1) (hl : r^v+1∣mult 2 (d-1)) :
    (v/v.gcd e)*(r^(v.gcd e)+1)∣k/e := by
  have h₀ := square_jump hp hp₀ hr hs hk he he' ha
  have h₁ : r^e-1∣a (d-1) := by
    rw [←ha,OMA.A211384.prime_increment p hp₀ hp,Nat.add_sub_cancel]
    exact term_dvd (shifted_half hp hp₀ hi).1
  have h₂ := Nat.mul_dvd_mul hl h₁
  rw [←mult_eq,show 2*(d-1)=p^2-1 by omega] at h₂
  apply (period_iff hr.one_lt hv he he').mp
  apply geometric_cancel (j:=v) hr he dvd_rfl
  have h₃ : (r^v+1).Coprime (r^(k%e)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    apply hr.coprime_iff_not_dvd.mpr
    intro hh
    exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self r (by omega : v≠0))).mp hh)
  have h₄ : (r^e-1).Coprime (r^(k%e)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    apply hr.coprime_iff_not_dvd.mpr
    intro hh
    have hx := dvd_pow_self r he.ne'
    have hy := Nat.pow_pos (n:=e) hr.pos
    rw [show r^e=r^e-1+1 by omega] at hx
    exact hr.not_dvd_one ((Nat.dvd_add_right hh).mp hx)
  apply dvd_mul_of_dvd_right
  apply (h₃.mul_left h₄).dvd_of_dvd_mul_left
  rw [Nat.mul_sub (r^(k%e)),mul_one,←pow_add,add_comm (k%e),Nat.div_add_mod,←hs,h₀,
    Nat.add_sub_cancel]
  exact h₂

end A211384Track20
#print axioms A211384Track20.all_periods
