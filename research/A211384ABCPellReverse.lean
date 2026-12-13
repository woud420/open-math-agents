import A211384BoxChain

/-!
# Reversing at the first zero in a half-index chain

For m=i+3, a zero of x at i+2 gives a reversed integral recurrence z
satisfying c^(m−2) zⱼ = c^(2j) xₘ₋₁₋ⱼ through j=m−1. The equation for
the original quotient P then supplies the final value zₘ=A E cᵐ.
-/

namespace A211384ABC
open A211384BoxHalf

set_option maxHeartbeats 2000000

private def rev (P c A B α : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => c*α
  | i+2 => P*rev P c A B α (i+1)-c^2*rev P c A B α i+(A+B)*c^(i+2)

private theorem reverse_id {L R P c A B α : ℤ} {i : ℕ}
    (hz : x L R P A B c (i+2)=0) (hα : x L R P A B c (i+1)=α*c^i)
    (j : ℕ) (hj : j ≤ i+2) :
    c^(i+1)*rev P c A B α j = c^(2*j)*x L R P A B c (i+2-j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [rev,hz]
  | one =>
    rw [rev,show i+2-1=i+1 by omega,hα,pow_succ c i]
    ring
  | more j h₀ h₁ =>
    have h₀' := h₀ (by omega)
    have h₁' := h₁ (by omega)
    let k := i-j
    rw [show i+2-j=k+2 by unfold k; omega,x] at h₀'
    rw [show i+2-(j+1)=k+1 by unfold k; omega] at h₁'
    rw [rev,show i+2-(j+2)=k by unfold k; omega]
    have hpow : c^(i+1)*c^(j+2)=c^2*c^(2*j)*c^(k+1) := by
      rw [← pow_add,← pow_add,← pow_add]
      congr 1
      unfold k
      omega
    rw [show 2*(j+2)=2*j+4 by omega,pow_add]
    rw [show 2*(j+1)=2*j+2 by omega,pow_add] at h₁'
    linear_combination P*h₁' - c^2*h₀' + (A+B)*hpow

theorem reverse_orbit {L R P c A B α E : ℤ} {i : ℕ}
    (hc : 0<c) (hz : x L R P A B c (i+2)=0)
    (hα : x L R P A B c (i+1)=α*c^i) (hp : P*L=A*E+R-A-B) :
    ∃ z : ℕ → ℤ, z 0=0 ∧ z 1=c*α ∧
      (∀ j : ℕ, z (j+2)=P*z (j+1)-c^2*z j+(A+B)*c^(j+2)) ∧
      z (i+3)=A*E*c^(i+3) ∧ z (i+3-1)=L*c^(i+3) := by
  let z := rev P c A B α
  have h₀ : z (i+1)=R*c^(i+1) := by
    apply mul_left_cancel₀ (pow_ne_zero (i+1) hc.ne')
    rw [show z=rev P c A B α from rfl,reverse_id hz hα _ (by omega),
      show i+2-(i+1)=1 by omega,x,two_mul,pow_add]
    ring
  have h₁ : z (i+2)=L*c^(i+3) := by
    apply mul_left_cancel₀ (pow_ne_zero (i+1) hc.ne')
    rw [show z=rev P c A B α from rfl,reverse_id hz hα _ (by omega),
      Nat.sub_self,x,show 2*(i+2)=i+1+(i+3) by omega,pow_add]
    ring
  have hr (j : ℕ) : z (j+2)=P*z (j+1)-c^2*z j+(A+B)*c^(j+2) := by unfold z; rw [rev]
  refine ⟨z,rfl,rfl,hr,?_,h₁⟩
  rw [hr (i+1),h₁,h₀,show i+1+2=i+3 by omega,pow_succ c (i+2),pow_succ c (i+1)]
  linear_combination c^(i+1)*c^2*hp

private theorem earlier {L R P c A B : ℤ} {i : ℕ}
    (h : L*(P*R-c^2*L+(A+B)*c)=(R-A)*(R-B))
    (hl : 0<L) (hr : 0<R)
    (hmin : ∀ j : ℕ, j < i →
      ¬(x L R P A B c (j+1)=A*c^j ∨ x L R P A B c (j+1)=B*c^j)) :
    x L R P A B c i ≠ 0 := by
  match i with
  | 0 => exact hl.ne'
  | 1 => exact hr.ne'
  | j+2 =>
    intro hz
    have h₁ := A211384BoxHalf.invariant h j
    rw [hz,mul_zero] at h₁
    exact hmin j (by omega) ((mul_eq_zero.mp h₁.symm).imp sub_eq_zero.mp sub_eq_zero.mp)

theorem first_stop {L R P c A B : ℤ} {n : ℕ}
    (h : L*(P*R-c^2*L+(A+B)*c)=(R-A)*(R-B))
    (hl : 0<L) (hr : 0<R)
    (h₀ : ∃ i : ℕ, i<n ∧
      (x L R P A B c (i+1)=A*c^i ∨ x L R P A B c (i+1)=B*c^i)) :
    ∃ i : ℕ, i<n ∧ x L R P A B c (i+2)=0 ∧
      (x L R P A B c (i+1)=A*c^i ∨ x L R P A B c (i+1)=B*c^i) := by
  classical
  let i := Nat.find h₀
  obtain ⟨hi,hs⟩ := Nat.find_spec h₀
  have hn : x L R P A B c i ≠ 0 := earlier h hl hr (by
    intro j hj hj'
    exact Nat.find_min h₀ hj ⟨hj.trans hi,hj'⟩)
  refine ⟨i,hi,?_,hs⟩
  apply (mul_eq_zero.mp (show x L R P A B c i*x L R P A B c (i+2)=0 by
    rw [A211384BoxHalf.invariant h]
    rcases hs with hs|hs <;> simp [i,hs])).resolve_left hn

end A211384ABC

#print axioms A211384ABC.first_stop
#print axioms A211384ABC.reverse_orbit
