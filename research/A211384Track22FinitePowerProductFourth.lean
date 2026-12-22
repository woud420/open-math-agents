import A211384Track22FinitePowerProductDouble

/-!
# A large rise forced by the discrepancy

When w<q and wqJ≤V, the discrepancy must be negative.
This compares the jumps regardless of their order.
-/

namespace A211384Rounding.PowerLoss

variable {U V J D q w v b p z c L R : ℕ}

theorem TwoSteps.rise (t : TwoSteps U V J D q w v b)
    (hw : w < q) (hh : w*(q*J) ≤ V) :
    J < D ∧ V+w*(q*J) ≤ w*(b*D+1) ∧ V < w*(q*(D-J)) := by
  have hv := t.nonzero
  have hu := t.pos
  have hw' : 0 < w := Nat.pos_of_mul_pos_right (by
    rw [t.lower];exact Nat.mul_pos hv (by have := t.order;omega) : 0 < w*U)
  rcases t.absent hw with ⟨h,_,h₁⟩|⟨h,_,h₁⟩
  · have := Nat.mul_lt_mul_of_pos_left
      (show q*J-(b*D+1) < q*J by omega) hw'
    omega
  · have hb := t.smaller.1
    have hj := t.jump
    have h₂ := Nat.mul_le_mul_right D hb
    rw [Nat.succ_mul] at h₂
    have h₃ : J < D := by
      by_contra! hh
      have := Nat.mul_le_mul_left b hh
      have h₄ := Nat.mul_le_mul_right J hb
      rw [Nat.succ_mul] at h₄
      omega
    have h₄ := Nat.mul_lt_mul_of_pos_left (show b*D+1 < q*D by omega) hw'
    rw [Nat.mul_sub] at h₁
    refine ⟨h₃,?_,?_⟩
    · have := Nat.mul_le_mul_left w h.le
      omega
    · rw [Nat.mul_sub,Nat.mul_sub]
      have := Nat.mul_le_mul_left w h.le
      have := t.order
      omega

theorem rise_descent (hp : 1 < p) (hz : 26 ≤ z) (hn : ¬z.Prime)
    (hL : c*L=p*(z-1)) (hR : c*R=p*z-1) (hl : z < L)
    (hu : a (p*z)=a (p*z-1)+1) (hj : a z=a (z-1)+J)
    (hd : a R=a L+D)
    (hw : Q p (z-1) < Q p z)
    (hh : Q p (z-1)*(Q p z*J) ≤ a L)
    (he : Q p (z-1)*(Q p z*(D-J)) ≤ a L) :
    Earlier (p*z) := by
  by_cases hg : 1 < J
  · have t := two_rows hp (by omega) hL hR hl hu hj hd hg
    exact False.elim (he.not_gt (t.rise hw hh).2.2)
  have := strict_index (show z-1<z by omega)
  exact smaller_at hz hn hp (by omega)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.rise_descent
