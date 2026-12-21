import A211384Track22FiniteJointLossMildSignDescent

/-!
# Using the binary quotients of all large-prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_duo_prod (hx : 0<x) (ha : a (2*x)=modulus (2*x)) (hd : 3∣x) :
    Q 2 x≤Q 2 (x/3)*(∏ p∈jointMarginSet (2*x), Q 2 (x/p)) := by
  have hh : Q 2 x∣Q 2 (x/3)*(∏ p∈jointMarginSet (2*x), Q 2 (x/p)) := by
    rw [reset_quotient ha]
    by_contra hb
    obtain ⟨b,y,hb,hn,hy,hc⟩ := factor_missing twoPrime hx hb
    rw [show y=x/b by rw [hy,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hb.large)]] at hc
    apply hc
    apply dvd_trans (residual_dvd ..)
    by_cases he : b=3
    · subst b;exact Nat.dvd_mul_right ..
    have h₀ := hb.large
    have h₁ : b∈jointMarginSet (2*x) := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨prime_iff.mp hb,Nat.dvd_mul_left_of_dvd ⟨y,hy⟩ 2,by omega⟩,by omega⟩
    exact Nat.dvd_mul_left_of_dvd (Finset.dvd_prod_of_mem (fun p=>Q 2 (x/p)) h₁) _
  apply Nat.le_of_dvd _ hh
  apply Nat.mul_pos (q_pos (by decide) (Nat.div_pos (Nat.le_of_dvd hx hd) (by decide)))
  apply Finset.prod_pos
  intro p hp
  obtain ⟨ha,hb,hc⟩ := joint_margin_mem hp
  have he := ((prime_iff.mp ha).dvd_mul.mp hb).resolve_left
    (fun h=>by have := Nat.le_of_dvd (by decide : 0<2) h;omega)
  exact q_pos (by decide) (Nat.div_pos (Nat.le_of_dvd hx he) (by omega))

theorem joint_duo_equation (hx : 0<x) (ha : a (6*x)=modulus (6*x)) :
    a (6*x)*a x≤a (3*x)*a (2*x)*(∏ p∈jointMarginSet (6*x), Q 2 (3*x/p)) := by
  rw [show 6*x=2*(3*x) by ring] at ha ⊢
  have hh := joint_duo_prod (Nat.mul_pos (by decide) hx) ha (Nat.dvd_mul_right ..)
  rw [Nat.mul_div_cancel_left _ (by decide : 0<3)] at hh
  rw [←quot 2 (3*x),←quot 2 x]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)) (le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.joint_duo_equation
