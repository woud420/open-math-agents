import A211384Track20SquareJump

/-!
# A divisibility obstruction from both halves of a square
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
variable {e j L : ℕ}

theorem geometric_cancel (hr : r.Prime) (he : 0<e)
    (hh : L∣r^j+1)
    (hd : L*(r^e-1)∣r^j*(r^(e*t)-1)) :
    L∣∑ b ∈ range t, (r^e)^b := by
  have hc : L.Coprime (r^j) := by
    apply Nat.Coprime.of_dvd_left hh
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have h₀ := Nat.pow_lt_pow_right hr.one_lt he
  rw [pow_zero] at h₀
  rw [pow_mul,←geom_sum_mul_of_one_le (show 1≤r^e by omega),←mul_assoc] at hd
  exact hc.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_right (by omega : 0<r^e-1)).mp hd)

theorem geometric_mod (hr : r.Prime)
    (hs : L∣∑ b ∈ range t, (r^e)^b) :
    L.gcd (r^e-1)∣t := by
  have hr₀ := Nat.pow_pos (n:=e) hr.pos
  have h₀ : 1 ≡ r^e [MOD L.gcd (r^e-1)] :=
    (Nat.modEq_iff_dvd' hr₀).mpr (Nat.gcd_dvd_right ..)
  have h₁ : (∑ b ∈ range t, (1:ℕ)^b) ≡ (∑ b ∈ range t, (r^e)^b)
      [MOD L.gcd (r^e-1)] := Nat.ModEq.sum (fun b _ => h₀.pow b)
  simpa using (h₁.dvd_iff dvd_rfl).mpr ((Nat.gcd_dvd_left ..).trans hs)

theorem block_divisor (hp : p.Prime) (hp₀ : 3≤p) (hx : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (p^2)=r^k) (he : 0<e) (he' : 2∣e)
    (ha : a p=r^e) (hk : k%2=1) (hv : mult 2 (d-1)∣r^(k%e)+1) :
    mult 2 (d-1) ∣ ∑ b ∈ range (k/e), (r^e)^b := by
  have h₀ := square_jump hp hp₀ hr hs hk he he' ha
  have h₁ := term_dvd (shifted_half hp hp₀ hx).1
  have h₂ : r^e-1∣a (d-1) := by
    rw [←ha,OMA.A211384.prime_increment p hp₀ hp,Nat.add_sub_cancel]
    exact h₁
  have h₃ := Nat.mul_dvd_mul_left (mult 2 (d-1)) h₂
  rw [←mult_eq,show 2*(d-1)=p^2-1 by omega] at h₃
  apply geometric_cancel hr he hv
  rw [Nat.mul_sub (r^(k%e)),mul_one,←pow_add,add_comm (k%e),Nat.div_add_mod,←hs,h₀,
    Nat.add_sub_cancel]
  exact h₃

end A211384Track20
#print axioms A211384Track20.geometric_cancel
#print axioms A211384Track20.geometric_mod
#print axioms A211384Track20.block_divisor
