import A211384ABCPhiParallel

/-!
# The largest possible increment at p²

If the full increment X is taken then the first quotient K is
one modulo Y. The cubic unit step forces the same for the next
quotient. Equality of the two factors gives a quadratic with
a small error, so the Pell solution with coefficient four is forced.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000


variable {K N X Y S V : ℕ}

theorem maximum (hx : X=Y+1) (hx₀ : 5≤X) (hk : X≤K) (hn : X≤N)
    (hS : Y∣S) (hr : X*K=S+X) (he : X*(K*N)=Y*V+1)
    (hl : 1000*L 2≤L X) (ht : (heightThreshold (1/1000):ℝ) ≤ L X/2)
    (hm : 20*L (radical (K*N))≤11*L X) (hs : 33*L (K*N)≤67*L X)
    (hv : 20*L (radical V)≤11*L X) :
    K=4*Y+1 ∧ N=4*Y+1 ∧ S=4*X*Y ∧ V=(4*Y+3)^2 := by
  have hy : 0<Y := by omega
  have h₀ : X ≡ 1 [MOD Y] := ((Nat.modEq_iff_dvd' (by omega : 1≤X)).mpr (by rw [hx];simp)).symm
  have h₁ : K ≡ 1 [MOD Y] := by
    have ha : S+X ≡ X [MOD Y] := by simpa using hS.modEq_zero_nat.add_right X
    simpa using ((h₀.mul_right K).symm.trans (hr ▸ ha)).trans h₀
  have h₂ : N ≡ 1 [MOD Y] := by
    have ha : Y*V+1 ≡ 1 [MOD Y] := by simp
    simpa using ((h₀.mul (h₁.mul_right N)).symm.trans (he ▸ ha))
  obtain ⟨t,ht'⟩ := (Nat.modEq_iff_dvd' (show 1≤K by omega)).mp h₁.symm
  obtain ⟨s,hs'⟩ := (Nat.modEq_iff_dvd' (show 1≤N by omega)).mp h₂.symm
  rw [mul_comm] at ht' hs'
  have ht₀ := Nat.pos_of_mul_pos_right (show 0<t*Y by omega)
  obtain ⟨rfl,h₃⟩ := same_factor hx hx₀ hk hn (show K=t*Y+1 by omega) (show N=s*Y+1 by omega)
    hl ht hm hs
  have h₄ : N=K := by omega
  subst N
  have h₅ : K=t*Y+1 := by omega
  have h₆ : V=K^2+t*(K+1) := by
    apply Nat.eq_of_mul_eq_mul_left hy
    rw [hx,h₅] at he
    rw [h₅]
    nlinarith only [he]
  have hv₀ : 0<V := by rw [h₆];positivity
  have h₇ := four_of_gap hx₀ ht₀ hv₀ (show X≤2*K+t by omega)
    (by rw [h₆];ring) ht hv h₃ hl
  subst t
  have h₈ : K=4*Y+1 := by omega
  rw [h₈] at hr
  refine ⟨h₈,h₈,by nlinarith only [hr],?_⟩
  rw [h₆,h₈];ring

#print axioms maximum
end A211384Bridge.Phi
