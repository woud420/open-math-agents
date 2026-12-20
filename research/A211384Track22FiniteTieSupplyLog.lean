import A211384Track22FiniteTieSupplyRatio

/-!
# An elementary subpower estimate for the logarithmic overhead
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_supply_square (hi : 4≤ i) : i^2≤2^i := by
  induction hi with
  | refl => decide
  | step hi ih =>
    rename_i i
    have := Nat.mul_le_mul_left i hi
    change 4≤ i at hi
    rw [Nat.pow_succ 2,Nat.succ_eq_add_one]
    nlinarith

theorem tie_supply_pow (s c : Nat) (hs : 0<s) :
    ∃ u, ∀ z : Nat, u≤z → (z.log2+c)^s≤z := by
  refine ⟨2^((2*s+c+4)*s),?_⟩
  intro z hz
  have hp := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hz
  have hh := (Nat.le_log2 hp.ne').mpr hz
  let i := z.log2/s
  have hi : 2*s+c+4≤ i := (Nat.le_div_iff_mul_le hs).mpr hh
  have h₁ : z.log2<(i+1)*s := greedy_above hs
  have h₂ := Nat.mul_le_mul_left i (by omega : 2*s+c+4≤ i)
  have h₃ := Nat.mul_le_mul_left i hs
  rw [Nat.succ_mul] at h₁
  have h₄ : z.log2+c≤ i^2 := by rw [Nat.pow_two];nlinarith
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans h₄ (tie_supply_square (by omega))) _)
  rw [←Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..))
    (Nat.log2_self_le hp.ne')

theorem tie_supply_shift_log (p s t : Nat) (hs : 0<s) :
    ∃ u, ∀ x z y : Nat, u≤x → 1<z → 1<y → z≤2^p*x → z≤2^t*y →
      x≤(a z).log2^s → x≤(a y).log2^(2*s) := by
  obtain ⟨u,hu⟩ := tie_supply_pow ((t+1)*(2*s)) (p+3) (by positivity)
  refine ⟨u+1,?_⟩
  intro x z y hx hz hy hv he hf
  have ht := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=x)) (Nat.two_pow_pos p)
  rw [←Nat.pow_add,←Nat.add_assoc] at ht
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.log2_self_le (by omega)) hv) ht)
  have hm := tie_supply_log hz hy he (Nat.le_refl _)
  have h₁ := Nat.pow_le_pow_left hf 2
  rw [←Nat.pow_mul,Nat.mul_comm s 2] at h₁
  have h₂ := Nat.le_trans h₁ (Nat.pow_le_pow_left hm _)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_two x] at h₂
  have h₃ := Nat.le_trans (Nat.pow_le_pow_left (by omega : z.log2+3≤x.log2+(p+3))
    ((t+1)*(2*s))) (hu x (by omega))
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h₂ (Nat.mul_le_mul_right _ h₃)) (by omega)

end A211384Rounding
#print axioms A211384Rounding.tie_supply_square
#print axioms A211384Rounding.tie_supply_pow
#print axioms A211384Rounding.tie_supply_shift_log
