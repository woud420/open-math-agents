import A211384CompositeOptions

/-!
# Propagation of a rounding gap to a multiple

Put R=a(d), S=a(d−1), A=a(kd), C=a(k(d−1)).
Write A=RL and C=Sl. If W=A−C≤R then l≥L.
When the quotient changes and W≥R−S the product A(R−S)
is at least R². This is independent of the unit-step condition.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000

variable {R S A C W G k d : ℕ}

theorem propagation (hs : 0<S) (hg : S<R) (h₀ : R∣A) (h₁ : S∣C)
    (h₂ : A=C+W) (hw : W≤R) (hW : R-S≤W) (hc : 0<C) :
    (A*(R-S)=R*W ∧ A/R=C/S) ∨ R^2≤A*(R-S) := by
  obtain ⟨u,hu⟩ := h₀
  obtain ⟨v,hv⟩ := h₁
  have hr : 0<R := by omega
  have hv₀ : 0<v := Nat.pos_of_mul_pos_left (show 0<S*v by omega)
  rcases lt_trichotomy v u with h|h|h
  · have h₃ := Nat.mul_le_mul_left R (show v+1≤u by omega)
    rw [mul_add,mul_one,←hu] at h₃
    have h₄ := Nat.mul_lt_mul_of_pos_right hg hv₀
    omega
  · left
    subst v
    have he : W=(R-S)*u := by rw [Nat.sub_mul,←hu,←hv];omega
    rw [hu,hv,Nat.mul_div_cancel_left _ hr,Nat.mul_div_cancel_left _ hs,he]
    exact ⟨by ring,rfl⟩
  right
  have h₃ := Nat.mul_le_mul_left S (show u+1≤v by omega)
  rw [mul_add,mul_one,←hv] at h₃
  have h₄ : R≤u*(R-S) := by
    rw [mul_comm,Nat.sub_mul]
    omega
  rw [sq,hu,mul_assoc]
  exact Nat.mul_le_mul_left R h₄

theorem interval {d k : ℕ} (hd : 1<d) (hk : 0<k)
    (hw : a (k*d)-a (k*(d-1)) ≤ a d)
    (hg : a d-a (d-1) ≤ a (k*d)-a (k*(d-1))) :
    (a (k*d)*(a d-a (d-1))=a d*(a (k*d)-a (k*(d-1))) ∧
      a (k*d)/a d=a (k*(d-1))/a (d-1)) ∨
      a d^2≤a (k*d)*(a d-a (d-1)) := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left (show d-1<d by omega) hk)
  exact propagation (pos _ (by omega : 0<d-1)) (increasing (by omega))
    (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_left ..))
    (Nat.add_sub_of_le h₀.le).symm hw hg (pos _ (Nat.mul_pos hk (by omega)))

#print axioms interval
end A211384Bridge.Phi
