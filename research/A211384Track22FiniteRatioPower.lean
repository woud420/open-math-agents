import A211384Track22FiniteLaneUniform

/-!
# Uniform growth by any power of a sufficiently large index ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem prior_ratio_power (k : Nat) :
    ∃ c, 0<c ∧ ∀ n u y, Prior n → 0<y → y≤u → u<n →
      u^k*a y≤c*y^k*a u := by
  obtain ⟨w,hw⟩ := doubling_bound (3^k)
  let m := 2*w+3
  have hm : 0<m := by unfold m;omega
  refine ⟨m^k,Nat.pow_pos hm,?_⟩
  intro n u y h hy hu hn
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hh : u≤m*y
    · rw [←Nat.mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hh k) (term_mono hu)
    have he := Nat.le_mul_of_pos_right m hy
    have hl := Nat.mul_le_mul_right y (by unfold m;omega : 2≤m)
    have hd : w≤u/2 := by unfold m at *;omega
    have ha := ih (u/2) (by omega) (by omega) (by omega)
    have hb : 3^k≤Q 2 (u/2) := Nat.le_of_not_lt fun ht=>
      Nat.not_lt_of_ge hd (hw n _ h (by omega) (Nat.le_of_lt ht))
    have hc : 3^k*a (u/2)≤a u := Nat.le_trans (Nat.mul_le_mul_right (a (u/2)) hb)
      (by rw [quot];exact term_mono (by omega : 2*(u/2)≤u))
    have hd' := Nat.pow_le_pow_left (by omega : u≤3*(u/2)) k
    rw [Nat.mul_pow] at hd'
    apply Nat.le_trans (Nat.mul_le_mul_right _ hd')
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hc

theorem prior_ratio_large (b k : Nat) :
    ∃ w, ∀ n u y, Prior n → 0<y → w*y≤u → u<n →
      b*u^k*a y≤y^k*a u := by
  obtain ⟨c,hc,hr⟩ := prior_ratio_power (k+1)
  refine ⟨c*b+1,?_⟩
  intro n u y h hy hu hn
  rw [Nat.succ_mul] at hu
  have ht := hr n u y h hy (by omega) hn
  rw [Nat.pow_succ,Nat.pow_succ] at ht
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hc hy)
  have hh := Nat.mul_le_mul_right (u^k*a y) (by omega : c*b*y≤u)
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh ?_)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ht (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.prior_ratio_power
#print axioms A211384Rounding.prior_ratio_large
