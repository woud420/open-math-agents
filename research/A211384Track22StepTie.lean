import A211384Track22StepStrict

/-!
# Exact equality and coprimality below any large two-prime jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.step_tie (h : Prior n) (hz : 3≤z) (hn : z<n)
    (hh : 2*a (z-1)<a z) (he : ¬ThreeDistinct z) :
    ∃ r s x, IsPrime r ∧ IsPrime s ∧ r<s ∧ 1<x ∧ z=r*(s*x) ∧
      G r s x=1 ∧ H r s x=1 ∧ Q r (s*x)=Q r x ∧ Q s (r*x)=Q s x := by
  have hm := reset_large hz hh
  rcases one_or_two (by omega : 1<z) with ⟨r,x,hr,hx,hy,hcover⟩|⟨r,s,x,hr,hs,hl,hx,hy⟩
  · subst z
    rw [←pitch hr.large hx,modulus_repeated hr hx hcover,Nat.one_mul] at hm
    have hi := lt_index hr.large hx
    have := gap (Nat.le_of_lt hi)
    omega
  subst z
  have hr' := hr.large
  have hs' := hs.large
  by_cases ht : x=1
  · subst x
    rw [Nat.mul_one] at hn hh
    have := h.joint_semi hr hs hn
    omega
  have h₁ := all_or_extra hr hs (by omega) he
  have h₂ := offset_cover_pair hr hs h₁
  have h₃ := pair_mod hr' hs' hx
  rw [Nat.mul_assoc] at h₃
  have h₄ : H r s x=1 := by
    rw [H,Nat.mul_assoc,hm,Nat.dvd_antisymm h₂ h₃,Nat.div_self (pair_pos (by omega) (by omega) hx)]
  have h₅ := h.delete_upper hr hs (by omega : 1<x) (by omega) (by rwa [Nat.mul_assoc])
  have h₆ : 0<G r s x := Nat.gcd_pos_of_pos_left _ (q_pos (by omega) hx)
  have hg : G r s x=1 := by omega
  have h₇ : Q r (s*x)=Q r x := by
    rw [←delete_quot hr' hs' (by omega),h₄,Nat.mul_one,deleted,residual,←G,hg,Nat.div_one]
  refine ⟨r,s,x,hr,hs,hl,by omega,rfl,hg,h₄,h₇,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (q_pos (by omega : 0<r) hx)
  rw [ratio_swap hx,h₇,Nat.mul_comm]

end A211384Rounding
#print axioms A211384Rounding.Prior.step_tie
