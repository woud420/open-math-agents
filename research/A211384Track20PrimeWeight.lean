import A211384Track20Prior

/-!
# Strict loss of a prime factor from the growth budget before an even unit step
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
variable {s j : ℕ}

theorem stronger (hn : 5≤n) (hu : a n=a (n-1)+1)
    (hr : r.Prime) (hs : a (n-1)=r^k)
    (hp : p.Prime) (hd : p∣n-1) (hx : n-1=p*x) :
    a p ≤ mult p x ∧ a p∣mult p x ∧
    (x.Prime → r*a p≤ mult p x ∧ r*a p∣mult p x) := by
  have ho : 2∣n := by by_contra h;exact odd_excluded hn h hr hs
  have h₀ := even_shape (by omega) ho hu hr hs
  have hp' : 3≤p := by
    have := hp.two_le
    have : ¬2∣p := fun h => by have := h.trans hd;omega
    omega
  have h₁ := prime_cost hp hp' (Nat.pos_of_mul_pos_left (by omega : 0<p*x)) hr
    (hx ▸ hs : a (p*x)=r^k)
  refine ⟨h₁.1,h₁.2,?_⟩
  intro h
  obtain ⟨i,_,_,hi⟩ := h₀.2.2.2.2 p hp hd
  obtain ⟨j,_,_,hj⟩ := h₀.2.2.2.2 x h (by rw [hx];exact dvd_mul_left ..)
  have h₂ := Nat.mul_le_mul_right (a x) h₁.1
  rw [←mult_eq,←hx,hs,hi,hj,←pow_add] at h₂
  have h₃ := (Nat.pow_le_pow_iff_right hr.one_lt).mp h₂
  have h₄ := h₀.2.1
  have h₅ : r*a p*a x∣a (p*x) := by
    rw [←hx,hs,hi,hj,←pow_succ',←pow_add]
    exact Nat.pow_dvd_pow r (by omega)
  rw [mult_eq] at h₅
  have h₆ := (Nat.mul_dvd_mul_iff_right (pos _ h.pos)).mp h₅
  exact ⟨Nat.le_of_dvd (hp.pos.trans_le (mult_lower h.pos p)) h₆,h₆⟩

theorem prior_jump (hn : 5≤n) (hu : a n=a (n-1)+1)
    (hr : r.Prime) (hs : a (n-1)=r^k) :
    let p := (n-1).minFac
    let x := (n-1)/p
    let W := a n-a (n-2)
    W≤a x+1 ∧ a p*(W-1)≤a (n-1) ∧
      (x.Prime → r*a p*(W-1)≤a (n-1)) := by
  intro p x W
  have hp := Nat.minFac_prime (by omega : n-1≠1)
  have hx : n-1=p*x := (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
  obtain ⟨h₁,_,h₂⟩ := stronger hn hu hr hs hp (Nat.minFac_dvd _) hx
  have h₃ := greedy (n-1) (by omega)
  rw [greatest (by omega) hr hs,show n-1-1=n-2 by omega] at h₃
  change a (n-1)-a (n-2)≤a x at h₃
  have h₄ : W≤a x+1 := by unfold W;omega
  have h₅ : mult p x*a x=a (n-1) := (mult_eq ..).symm.trans (congrArg a hx.symm)
  refine ⟨h₄,(Nat.mul_le_mul h₁ (by omega)).trans_eq h₅,fun hp' => ?_⟩
  exact (Nat.mul_le_mul (h₂ hp').1 (by omega)).trans_eq h₅

end A211384Track20
#print axioms A211384Track20.stronger
#print axioms A211384Track20.prior_jump
