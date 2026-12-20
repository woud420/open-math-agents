import A211384Track22FiniteTieSupplyCost

/-!
# Reserving one logarithmic factor for each deletion in the minimum
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_supply_shift_base (p s t : Nat) (hs : 0<s) :
    ∃ u, ∀ x z y : Nat, u≤x → 1<z → 1<y → z≤2^p*x → z≤2^t*y →
      x≤(a z).log2^s → x≤((a y).log2/x.log2)^(2*s) := by
  obtain ⟨u,hu⟩ := tie_supply_pow ((t+3)*(2*s)) (p+3) (by positivity)
  refine ⟨u+2,?_⟩
  intro x z y hx hz hy hv he hf
  have ht := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=x)) (Nat.two_pow_pos p)
  rw [←Nat.pow_add,←Nat.add_assoc] at ht
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.log2_self_le (by omega)) hv) ht)
  have hm := tie_supply_log hz hy he (Nat.le_refl _)
  let B := x.log2+(p+3)
  have hb : 2≤B := by unfold B;omega
  have h₁ := Nat.pow_le_pow_left hf 2
  rw [←Nat.pow_mul,Nat.mul_comm s 2] at h₁
  have h₂ := Nat.le_trans h₁ (Nat.pow_le_pow_left hm _)
  have h₃ := hu x (by omega)
  have h₄ : x*(2*x.log2)^(2*s)≤(a y).log2^(2*s) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<x)
    rw [Nat.mul_pow,←Nat.pow_mul] at h₂
    have h₆ := Nat.mul_le_mul_right ((2*x.log2)^(2*s)) h₂
    rw [Nat.pow_two x] at h₆
    apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆ _)
    rw [Nat.mul_right_comm _ ((a y).log2^(2*s))]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_pow]
    have h₇ := Nat.mul_le_mul (Nat.pow_le_pow_left (by unfold B;omega : z.log2+3≤B) ((t+1)*(2*s)))
      (Nat.mul_le_mul (Nat.pow_le_pow_left hb (2*s)) (Nat.pow_le_pow_left
        (by unfold B;omega : x.log2≤B) (2*s)))
    rw [←Nat.pow_add,←Nat.pow_add,show (t+1)*(2*s)+(2*s+2*s)=(t+3)*(2*s) by ring] at h₇
    exact Nat.le_trans h₇ h₃
  have h₅ : 1≤x.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have h₆ : x.log2≤(a y).log2 := by
    by_contra! hn
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<x)) h₄)
      (Nat.pow_lt_pow_left (by omega : (a y).log2<2*x.log2) (by omega))
  have hd := (Nat.le_div_iff_mul_le h₅).mpr (by omega : 1*x.log2≤(a y).log2)
  have hh := greedy_above (x:=(a y).log2) h₅
  have hu := Nat.mul_le_mul_right x.log2
    (by omega : (a y).log2/x.log2+1≤(a y).log2/x.log2*2)
  rw [Nat.mul_assoc] at hu
  have hv := Nat.pow_le_pow_left (Nat.le_trans hh.le hu) (2*s)
  rw [Nat.mul_pow] at hv
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h₄ hv) (by positivity)

end A211384Rounding
#print axioms A211384Rounding.tie_supply_shift_base
