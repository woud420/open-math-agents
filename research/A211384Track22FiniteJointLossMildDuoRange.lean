import A211384Track22FiniteJointLossMildDuoTop

/-!
# Covering all bounded prime pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointDuoRange (x i j : Nat) :=
  (41*x≤2*i*31+3 ∧ 2*i*23≤43*x ∧ 41*x≤2*j*61+3 ∧ 2*j*37≤43*x) ∨
  (41*x≤2*i*61+3 ∧ 2*i*37≤43*x ∧ 41*x≤2*j*63+3 ∧ 2*j*41≤43*x) ∨
  (41*x≤2*i*61+3 ∧ 2*i*37≤43*x ∧ 41*x≤2*j*123+3 ∧ 2*j*64≤43*x)

theorem joint_duo_range (hp : IsPrime p) (hr : IsPrime r)
    (h₁ : 23≤p) (h₂ : p<r) (h₃ : 37≤r) (h₄ : p≤62) (h₅ : r<2*p)
    (ha : 41*x≤2*i*p+3) (hb : 2*i*p≤43*x)
    (hc : 41*x≤2*j*r+3) (hd : 2*j*r≤43*x) : JointDuoRange x i j := by
  have hp' := prime_iff.mp hp
  have hr' := prime_iff.mp hr
  have hm : p≤31 ∨ 37≤p := by
    by_contra! h
    obtain ⟨ha,hb⟩ := h
    clear * - hp' ha hb
    interval_cases p <;> exact False.elim ((by decide : ¬ Nat.Prime _) hp')
  have hm' : p≤61 := by
    by_contra! h
    obtain rfl : p=62 := by omega
    exact (by decide : ¬Nat.Prime 62) hp'
  have he {b c k : Nat} (h : b≤c) (hh : 41*x≤2*k*b+3) : 41*x≤2*k*c+3 :=
    le_trans hh (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  have hf {b c k : Nat} (h : b≤c) (hh : 2*k*c≤43*x) : 2*k*b≤43*x :=
    le_trans (Nat.mul_le_mul_left _ h) hh
  rcases hm with hg|hg
  · exact .inl ⟨he hg ha,hf h₁ hb,he (by omega) hc,hf h₃ hd⟩
  by_cases hk : 64≤r
  · exact .inr (.inr ⟨he hm' ha,hf hg hb,he (by omega) hc,hf hk hd⟩)
  have h : 41≤r := by
    by_contra! hu
    have hj : 38≤r := by omega
    clear * - hj hu hr'
    interval_cases r <;> exact False.elim ((by decide : ¬ Nat.Prime _) hr')
  exact .inr (.inl ⟨he hm' ha,hf hg hb,he (by omega) hc,hf h hd⟩)

set_option maxHeartbeats 900000 in
theorem Prior.joint_duo_total (h : Prior n) (hn : 5*x≤n)
    (dr : 7*r=x) (ds : 11*s=x) (dt : 13*t=x) (du : 17*u=x) (dv : 19*v=x) (hl : 2000≤v)
    (hh : JointDuoRange x i j) :
    (a (10*r)*a (10*s)*a (10*t)*a (10*u)*a (10*v)*a (2*x))^2*a (2*i)*a (2*j)≤
      a (5*x-1)^7*(a (2*r)*a (2*s)*a (2*t))^2*a i*a j := by
  rcases hh with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩
  · exact h.joint_duo_low hn dr ds dt du dv hl h₁ h₂ h₃ h₄
  · exact h.joint_duo_mid hn dr ds dt du dv hl h₁ h₂ h₃ h₄
  exact h.joint_duo_top hn dr ds dt du dv hl h₁ h₂ h₃ h₄

end A211384Rounding
#print axioms A211384Rounding.joint_duo_range
#print axioms A211384Rounding.Prior.joint_duo_total
