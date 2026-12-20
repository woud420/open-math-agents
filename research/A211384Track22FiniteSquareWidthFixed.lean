import A211384Track22FiniteSquareWidthBound

/-!
# Bounded multiples of X² leave one possible width at equal endpoints

All exponents are allowed, including those that grow with the index.
-/
namespace A211384Rounding

variable {p j k n m x y z b e u r : Nat}

private theorem width_slow (k : Nat) :
    ∃ w, ∀ n p, Prior n → w≤p → p<n → k^(16*(Nat.log 2 p+1))<a p := by
  obtain ⟨w,hw⟩ := prior_power_uniform 2 (32*k)
  refine ⟨w+2,?_⟩
  intro n p h hp hn
  have h₁ := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤p)
  have h₂ := Nat.pow_log_le_self 2 (by omega : p≠0)
  have h₃ := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=k)).le (16*(Nat.log 2 p+1))
  rw [←Nat.pow_mul] at h₃
  have h₄ := Nat.mul_le_mul_left k (by omega : 16*(Nat.log 2 p+1)≤32*(Nat.log 2 p))
  rw [←Nat.mul_assoc k 32,Nat.mul_comm k 32,Nat.mul_comm (32*k)] at h₄
  have h₅ := Nat.pow_le_pow_right (by decide : 0<2) h₄
  rw [Nat.pow_mul 2 (Nat.log 2 p)] at h₅
  have h₆ := Nat.le_trans h₃ (Nat.le_trans h₅ (Nat.pow_le_pow_left h₂ _))
  have h₇ := hw n p p h (by omega) (Nat.le_trans (by omega : p≤2*p)
    (Nat.le_pow (by decide : 0<3))) hn
  have := Nat.pow_pos (by omega : 0<p) (n:=32*k)
  omega

theorem prior_square_width_fixed (k : Nat) :
    ∃ w, ∀ p j r m, w≤p → Nat.Prime p → p=2*j+1 → Prior (p*p) →
      a (p*p)=a (p*p-1)+1 → a (p*p)=a p^m →
      a (p*(p-1))+a p*(1+r*a (p-1))=a (p*p) → r≤k →
      Q 2 (p*j)=Q 2 (p*j+j) → r=1 ∧ Even m := by
  obtain ⟨w,hw⟩ := width_slow (2*(k+1))
  obtain ⟨v,hv⟩ := prior_product_gain 3 2 1 (by decide) (by decide)
  obtain ⟨t,ht⟩ := uniform_quotients (k+1)
  let z := t+2
  refine ⟨w+v+30*z+193,?_⟩
  intro p j r m hp hp' he h hh ha hs hr hu
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₁ := Nat.mul_le_mul_left p (by omega : p≤3*j)
  rw [Nat.mul_left_comm p 3] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left (by omega : j<p) (by omega : 0<p)
  have h₃ := hv (p*p) p p z (p*j) h (by omega) (by omega) (by unfold z;omega)
    (by norm_num;omega) h₁ h₂
  rw [Nat.pow_one] at h₃
  have h₄ := ht _ 2 z h (by decide) (by unfold z;omega) (by omega)
  have h₅ : 1+r*a (p-1)≤Q 2 z*a p := by
    have h₆ := prime_step (prime_iff.mpr hp') (by omega)
    have h₇ := Nat.mul_le_mul_right (a (p-1)) (by omega : r≤Q 2 z)
    rw [h₆,Nat.mul_add,Nat.mul_one]
    omega
  have h₈ := Nat.mul_le_mul_left (a p) h₅
  rw [Nat.mul_left_comm (a p)] at h₈
  by_contra! hn
  have h₉ := prior_square_width_bound (by omega) hp' he h hh hs
    (Nat.le_trans h₈ h₃.le) hu ha (by tauto)
  have h₁₀ := Nat.pow_le_pow_left (by omega : 2*(r+1)≤2*(k+1)) (16*(Nat.log 2 p+1))
  exact Nat.not_lt_of_ge (Nat.le_trans h₉ h₁₀) (hw _ _ h (by omega) h₀)

end A211384Rounding
#print axioms A211384Rounding.prior_square_width_fixed
