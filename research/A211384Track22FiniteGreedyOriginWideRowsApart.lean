import A211384Track22FiniteGreedyOriginWideRows

/-!
# Large overlaps outside a prescribed set of earlier multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {T : Finset Nat}

def OriginRowApart (b : Nat) (T : Finset Nat) (i j : Nat) :=
  ∃ u v t w,0<u ∧ u∣i ∧ ¬u∣j ∧ u∉T ∧ 0<v ∧ v∣j ∧ ¬v∣i ∧ v∉T ∧
    IsPrime t ∧ 0<w ∧ b<t^w ∧ t^w∣multiplier u ∧ t^w∣multiplier v

theorem origin_row_avoid (hi : 0< i) (hl : i≤n) (ht : Nat.Prime t)
    (hc : 0<c) (hd : ∀ u,0<u → u∣i → (u∣j ∨ u∈T) → a u∣c)
    (he : c.factorization t+(n.log2+1)*(Nat.lcmUpto b).factorization t<(a i).factorization t) :
    ∃ u,0<u ∧ u∣i ∧ ¬u∣j ∧ u∉T ∧ t^((Nat.lcmUpto b).factorization t+1)∣multiplier u := by
  obtain ⟨u,hu,hd',hh,hw⟩ := origin_row_large_power hi hl ht he
  have h₁ : ¬(u∣j ∨ u∈T) := fun h=>Nat.not_le_of_gt hh
    (joint_value_dvd (positive hu) hc (hd u hu hd' h) t)
  exact ⟨u,hu,hd',fun h=>h₁ (.inl h),fun h=>h₁ (.inr h),hw⟩

theorem origin_row_cover (hi : 0< i) (hj : 0<j) (hl : i≤n) (hm : j≤n)
    (hc : 0<c) (hd : ∀ u,0<u → u∣i → (u∣j ∨ u∈T) → a u∣c)
    (he : ∀ u,0<u → u∣j → (u∣i ∨ u∈T) → a u∣c)
    (ha : ¬OriginRowApart b T i j) :
    Nat.gcd (a i) (a j)∣c*Nat.lcmUpto b^(n.log2+1) := by
  have hb := Nat.lcmUpto_pos b
  apply (Nat.factorization_prime_le_iff_dvd (Nat.gcd_pos_of_pos_left _ (positive hi)).ne'
    (Nat.mul_pos hc (Nat.pow_pos hb)).ne').mp
  intro t ht
  rw [origin_value_mul hc (Nat.pow_pos hb),Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,Nat.factorization_gcd (positive hi).ne' (positive hj).ne',Finsupp.inf_apply]
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨u,hu,h₁,h₂,h₃,h₄⟩ := origin_row_avoid hi hl ht hc hd (lt_min_iff.mp hh).1
  obtain ⟨v,hv,h₅,h₆,h₇,h₈⟩ := origin_row_avoid hj hm ht hc he (lt_min_iff.mp hh).2
  have hx : ¬t^((Nat.lcmUpto b).factorization t+1)∣Nat.lcmUpto b := by
    rw [ht.pow_dvd_iff_le_factorization hb.ne'];omega
  exact ha ⟨u,v,t,_,hu,h₁,h₂,h₃,hv,h₅,h₆,h₇,prime_iff.mpr ht,Nat.succ_pos _,
    Nat.lt_of_not_ge (fun h=>hx (tie_lcm_dvd (Nat.pow_pos ht.pos) h)),h₄,h₈⟩

end A211384Rounding
#print axioms A211384Rounding.origin_row_avoid
#print axioms A211384Rounding.origin_row_cover
