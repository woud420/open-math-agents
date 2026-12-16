import A211384Jump17Cap

/-!
# The earliest tripling alternative excludes isolated odd prime powers

Use the stronger doubling bound at the smaller bases of a unique
tripling obstruction. If this bound fails, the smaller doubling loss
already has two large deletions.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple
open A211384Universal.Budget
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

def Dual (N : ℕ) : Prop :=
  ∃ d, 2500000<d ∧ d<N ∧ Failure 2 500 (2^8) d ∧ TwoLoss 500 (2^8) d

theorem Failure.smaller (hf : Failure 3 1000 (2^23) d) (hl : 2*d<N)
    (he : ¬Dual N) (hz : 500≤z) (hu : z<2*d) : 2^8*a z ≤ a (2*z) := by
  by_cases h : 2^8≤ mult 2 z
  · exact (Nat.mul_le_mul_right _ h).trans_eq (mult_eq ..).symm
  rcases narrow_two hz (show z<2*d by omega) (not_le.mp h) with
    ⟨u,hu₀,hu₁,hu₂,hu₃⟩|⟨u,hu₀,hu₁,hu₂,_⟩
  · exact (he ⟨u,hu₀,by omega,hu₂,hu₂.both le_rfl hu₃⟩).elim
  exact (hu₂.low.not_ge (hf.prior u (by omega) (by omega))).elim

theorem Failure.odd_power (hf : Failure 3 1000 (2^23) d)
    (hd : 1664100<d) (hp : p.Prime) (hp' : 3≤p)
    (hs : Solitary 1000 p d) (i : ℕ) : d≠p^(i+1) := by
  intro h
  have hz : 1000≤p^i := by
    have h₁ := hs.2.1
    rw [h,pow_succ',Nat.mul_div_cancel_left _ hp.pos] at h₁
    exact h₁
  have h₁ : 3*p^i≤d := by rw [h,pow_succ'];exact Nat.mul_le_mul_right _ hp'
  have h₂ := hf.floor hz (by omega)
  have h₃ := increasing.monotone h₁
  have h₄ : a d < 2^23*M d := hf.step (by decide) (by omega) (by omega)
  have h₅ : M d ≤ a (p^i) := by rw [h];exact power_modulus hp i
  omega

theorem Failure.seven (hf : Failure 3 1000 (2^23) d)
    (hd : 1664100<d) (hl : 2*d<N) (he : ¬Dual N)
    (hq : q.Prime) (hh : d=7^(i+1)*q) (hb : 7^(i+1)<1000) : d=343*q := by
  have hi : i≤2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<7) (show 4≤ i+1 by omega)
    omega
  by_cases h : i=2
  · rw [h] at hh;exact hh
  have ht := raised (by decide : Nat.Prime 7) hq i
  have h₀ : d=7*q*7^i := by rw [hh,pow_succ'];ring
  have h₁ : 7*(q*7^i)=d := by rw [←mul_assoc,←h₀]
  have h₂ : M d≤100*a (q*7^i) := by
    rw [h₀,top_eq ht]
    have hs : mult 7 (7^i)≤100 := by
      have hi : i≤1 := by omega
      interval_cases i <;> decide +kernel
    exact Nat.mul_le_mul_right _ ((Nat.le_of_dvd
      ((show 0<7 by decide).trans_le (mult_lower (by positivity : 0<7^i) 7))
      (top_dvd ..)).trans hs)
  have h₃ : 1000≤q*7^i := by omega
  have h₄ := hf.floor h₃ (by omega)
  have h₅ := hf.smaller hl he (z:=3*(q*7^i)) (by omega) (by omega)
  have h₆ := increasing (show 2*(3*(q*7^i))<d by omega)
  have h₇ : a d < 2^23*M d := hf.step (by decide) (by omega) (by omega)
  omega

end A211384Jump17
#print axioms A211384Jump17.Failure.smaller
#print axioms A211384Jump17.Failure.odd_power
#print axioms A211384Jump17.Failure.seven
