import A211384Dual18Prod
import A211384Jump17Both

/-!
# Strictly earlier simultaneous losses or a large gain at an odd triple

Any of the three deletions at least 12000 has quotient at least 2^36,
unless the smaller threshold crossing already occurs earlier. For an
odd triple at least two deletions must be that large.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

theorem prior_big (he : ¬EitherCross d) (hx : 12000≤x) (hl : x<d) :
    2^36 ≤ mult 2 x :=
  le_of_not_gt fun h => he (two_first hx hl h)

theorem joint_top (hd : 2500000<d) (ho : ¬2∣d) (hv : mult 2 d=2)
    (he : ¬EitherCross d) : a d=M d ∧ Joint d := by
  have hw := prior_big he (by omega : 12000≤d-1) (by omega)
  have h₁ := Nat.mul_le_mul_right (a (d-1)) hw
  rw [←mult_eq] at h₁
  have h₂ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv] at h₂
  have hg := greedy d (by omega)
  constructor
  · rcases (drop_two (by omega) hv (by omega)).2.1 with hh|hh
    · exact hh
    omega
  rcases two_first (n:=d) (N:=d+1) (by omega) (by omega) (by omega) with
    ⟨i,hi,hl,hf,hj⟩|⟨i,hi,hl,hf,hw⟩
  · by_cases h : i=d
    · rwa [←h]
    exact (he (.inl ⟨i,hi,by omega,hf,hj⟩)).elim
  exact (he (.inr ⟨i,hi,by omega,hf,hw⟩)).elim

theorem joint_large (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (_ho : p<q) (ho' : q<r) (hj : Joint (p*q*r)) : 12000≤p*r := by
  have h₁ : p*q*r/q=p*r := by rw [mul_right_comm,Nat.mul_div_cancel _ hq.pos]
  have h₂ : p*q*r/r=p*q := Nat.mul_div_cancel _ hr.pos
  have h (i : ℕ) (hi : i∈(p*q*r).primeFactors) (hx : 12000≤p*q*r/i) (hh : i≠p) :
      12000≤p*r := by
    rw [Nat.primeFactors_mul (Nat.mul_pos hp.pos hq.pos).ne' hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors]
      at hi
    simp only [Finset.mem_union,Finset.mem_singleton] at hi
    rcases hi with (hi|hi)|hi
    · contradiction
    · rwa [hi,h₁] at hx
    rw [hi,h₂] at hx
    exact hx.trans (Nat.mul_le_mul_left _ ho'.le)
  obtain ⟨i,j,hi,hj,hij,hi',hj'⟩ := hj
  by_cases hi₀ : i=p
  · exact h j hj hj' (by omega)
  exact h i hi hi' hi₀

theorem gain_ceiling {K : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hqr : q≠r) (hpr : p≠r)
    (hx : 8≤q*r) (hy : 8≤p*r) (hv : 8≤p*q)
    (hs : ¬Grows (p*q*r) (K+1)) :
    gain (q*r) (p*r)≤K ∧ gain (q*r) (p*q)≤K ∧ gain (p*r) (p*q)≤K := by
  have h₁ : p*q*r/p=q*r := by rw [mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have h₂ : p*q*r/q=p*r := by rw [mul_right_comm,Nat.mul_div_cancel _ hq.pos]
  have h₃ : p*q*r/r=p*q := Nat.mul_div_cancel _ hr.pos
  have hf : (p*q*r).primeFactors={p,q,r} := by
    rw [Nat.primeFactors_mul (Nat.mul_pos hp.pos hq.pos).ne' hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors]
    simp
  have hp' : p∈largeRows (p*q*r) := Finset.mem_filter.mpr ⟨by simp [hf],by rwa [h₁]⟩
  have hq' : q∈largeRows (p*q*r) := Finset.mem_filter.mpr ⟨by simp [hf],by rwa [h₂]⟩
  have hr' : r∈largeRows (p*q*r) := Finset.mem_filter.mpr ⟨by simp [hf],by rwa [h₃]⟩
  have h := small_iff.mp hs
  have h₄ := h p hp' q hq' hpq
  have h₅ := h p hp' r hr' hpr
  have h₆ := h q hq' r hr' hqr
  rw [h₁,h₂] at h₄
  rw [h₁,h₃] at h₅
  rw [h₂,h₃] at h₆
  exact ⟨Nat.le_of_lt_succ h₄,Nat.le_of_lt_succ h₅,Nat.le_of_lt_succ h₆⟩

end A211384Dual18
#print axioms A211384Dual18.joint_top
#print axioms A211384Dual18.joint_large
#print axioms A211384Dual18.gain_ceiling
