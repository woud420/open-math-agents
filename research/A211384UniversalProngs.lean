import A211384UniversalQuartic
import A211384TriPowers

/-!
# A fourth-power obstruction at all factors of a drop

If 2n has the minimum possible term 2a(n), then each proper divisor
x of n gives (n/x)^4 a(x) < 6a(n). At a drop there is also a bound
for the excess of the modulus over the term at each such divisor.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth A211384Prong A211384Drop
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n u h d x q b j z p : ℕ}

theorem weight (hn : 7 ≤ n) (hu : n ≤ 2^128) (hv : mult 2 n=2)
    (hm : 0 < m) (hr : 5*m≤3*n) :
    n^4*a m < 6*m^4*a n := by
  let z := 3*n/5
  have hl := low_double hn hv
  have h₀ := central hn hu hv (show 5*z≤3*n by unfold z;omega)
  have h₁ := quartic hm (show m≤z by unfold z;omega)
    (by unfold z;omega) (by unfold z;omega)
  have h₂ : 7*n≤12*z := by unfold z;omega
  have h₃ := Nat.mul_le_mul_right (a m) (Nat.pow_le_pow_left h₂ 4)
  have h₄ : 7^4*(n^4*a m) ≤ 6^4*(7^4*m^4*a z) := by
    calc
      _ = (7*n)^4*a m := by ring
      _ ≤ (12*z)^4*a m := h₃
      _ = 6^4*((2*z)^4*a m) := by ring
      _ ≤ 6^4*((7*m)^4*a z) := Nat.mul_le_mul_left _ h₁
      _ = _ := by ring
  have h₅ : n^4*a m ≤ 1296*m^4*a z := Nat.le_of_mul_le_mul_left
    (show 7^4*(n^4*a m) ≤ 7^4*(1296*m^4*a z) by
      exact h₄.trans_eq (by ring)) (by decide)
  apply h₅.trans_lt
  rw [show 1296*m^4*a z=6*m^4*(216*a z) by ring]
  exact Nat.mul_lt_mul_of_pos_left h₀ (by positivity)

theorem multiplier (hn : 7 ≤ h*d) (hu : h*d ≤ 2^128) (hv : mult 2 (h*d)=2)
    (hi : 0<u) (hr : 5*u≤3*h) :
    h^4*mult u d < 6*u^4*mult h d := by
  have hd := Nat.pos_of_mul_pos_left (show 0<h*d by omega)
  have h₀ := weight hn hu hv (Nat.mul_pos hi hd) (by
    rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ hr)
  rw [mul_pow,mult_eq u,mul_pow u,mult_eq h] at h₀
  apply Nat.lt_of_mul_lt_mul_right (show h^4*mult u d*(d^4*a d)<6*u^4*mult h d*(d^4*a d) from ?_)
  exact (show h^4*mult u d*(d^4*a d)=h^4*d^4*(mult u d*a d) by ring).trans_lt
    (h₀.trans_eq (by ring))

theorem drop_modulus (hn : 8 ≤ n) (hu : n ≤ 2^128) (hv : mult 2 n=2)
    (hw : 2< mult 2 (n-1)) (hm : 0 < m) (hr : 5*m≤3*n) :
    108*a m < M n ∧ n^4*a m < 12*m^4*M n := by
  have h₁ := central (by omega) hu hv hr
  have h₂ := weight (by omega) hu hv hm hr
  have h₃ := Nat.mul_le_mul_left (6*m^4)
    (show a n≤2*M n from by rcases (drop_two hn hv hw).2.1 with h|h <;>omega)
  refine ⟨?_, h₂.trans_le (h₃.trans_eq (by ring))⟩
  rcases (drop_two hn hv hw).2.1 with h|h <;>omega

theorem covered_ratio (hn : 8 ≤ h*d) (hu : h*d ≤ 2^128) (hv : mult 2 (h*d)=2)
    (hw : 2 < mult 2 (h*d-1)) (hh : 2≤h)
    (hb : 0<b) (hd : M (h*d)∣b*a d) :
    108 < b ∧ h^4 < 12*b := by
  have hi := Nat.pos_of_mul_pos_left (show 0<h*d by omega)
  have h₀ := Nat.le_of_dvd (Nat.mul_pos hb (pos _ hi)) hd
  have h₁ := Nat.mul_le_mul_right d hh
  obtain ⟨h₂,h₃⟩ := drop_modulus hn hu hv hw hi (by omega)
  refine ⟨Nat.lt_of_mul_lt_mul_right (h₂.trans_le h₀),?_⟩
  have h₄ := h₃.trans_le (Nat.mul_le_mul_left _ h₀)
  rw [mul_pow] at h₄
  exact Nat.lt_of_mul_lt_mul_right
    (show h^4*(d^4*a d) < 12*b*(d^4*a d) by
      rw [←mul_assoc]; exact h₄.trans_eq (by ring))

theorem cofactor_limit (hm : 4 ≤ m) (hu : m ≤ 2^128) (hv : mult 2 (2*m)=2)
    (hw : 2 < mult 2 (2*m-1)) (hb : 0<b) (hc : CofactorCover m b) :
    108<b ∧ (b≤216 → mult 2 m=2*b ∧ mult 2 (2*m-1)=3 ∧ a (2*m)=2*M (2*m)) := by
  have h₀ := drop_bound (by omega) (by omega) hv
  rw [show (2*m+1)/2=m by omega,mult_eq 2 m] at h₀
  have h := Nat.lt_of_mul_lt_mul_right h₀
  rcases hc.ratio hm hv hw with ⟨_,h'⟩|⟨ha,hw',_,_,hd⟩
  · have := Nat.le_of_dvd hb h'
    exact ⟨by omega,fun _ => by omega⟩
  have := Nat.le_of_dvd (by omega : 0<2*b) hd
  refine ⟨by omega,fun _ => ⟨?_,hw',ha⟩⟩
  by_contra! h'
  have := Nat.le_of_dvd (by omega : 0 < 2*b-mult 2 m) (Nat.dvd_sub hd dvd_rfl)
  omega

end A211384Universal.Budget
#print axioms A211384Universal.Budget.multiplier
#print axioms A211384Universal.Budget.drop_modulus
#print axioms A211384Universal.Budget.covered_ratio
#print axioms A211384Universal.Budget.cofactor_limit
