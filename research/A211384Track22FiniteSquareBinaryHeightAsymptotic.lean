import A211384Track22FiniteSquareBinaryHeightRate

/-!
# An explicit asymptotic growth estimate in the ordered prefix

Let L=⌊log₂ x⌋, k=⌊log₂ L⌋+1, v=⌊log₂ k⌋+1.
For k≥128 the logarithm of a(x) is at least (k−4v−13)L.
-/
namespace A211384Rounding

variable {L k x r u v n m : ℕ}

private theorem four_log_bits {t : ℕ} (ht : 8≤t) : 4*t+13≤2^(t-1) := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [show t+1-1=t-1+1 by omega,Nat.pow_succ]
    omega

private theorem binary_bit_budget (hL : 2^(k-1)≤L) (hk : 128≤k)
    (ht : k<2^v) (hv : 2^(v-1)≤k)
    (hm : m=k-4*v-12) : k*(2+512*(k*v)*2^m)≤L := by
  have h₀ : 8≤v := by
    by_contra! ha
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : v≤7)
    omega
  have h₁ := four_log_bits h₀
  have h₂ := Nat.le_trans h₁ hv
  have h₃ : 2≤512*(k*v)*2^m := by
    have := Nat.le_mul_of_pos_right (512*(k*v)) (Nat.pow_pos (by decide : 0<2) (n:=m))
    have := Nat.le_mul_of_pos_right (512*k) (by omega : 0<v)
    rw [Nat.mul_assoc] at this
    omega
  have h₄ : k*(2+512*(k*v)*2^m)≤1024*(k*k*v)*2^m := by
    have hz := Nat.mul_le_mul_left k h₃
    linarith
  have h₅ := Nat.mul_le_mul_left 1024
    (Nat.mul_le_mul (Nat.mul_le_mul ht.le ht.le) (by omega : v≤2^v))
  have h₆ := Nat.mul_le_mul_right (2^m) h₅
  rw [show 1024=2^10 by decide,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at h₆
  exact Nat.le_trans h₄ (Nat.le_trans h₆
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hL))

theorem Prior.height_asymptotic (h : Prior n)
    (hx : x<n) (hL : L=Nat.log 2 x)
    (hk : k=Nat.log 2 L+1) (hv : v=Nat.log 2 k+1)
    (hu : 128≤k) :
    2^((k-4*v-13)*L)≤a x := by
  have h₀ : 0<L := by
    by_contra! he
    rw [show L=0 by omega,Nat.log_zero_right] at hk
    omega
  have h₁ : 2^(k-1)≤L := by rw [hk,Nat.add_sub_cancel];exact Nat.pow_log_le_self _ h₀.ne'
  have h₂ : 2^(v-1)≤k := by rw [hv,Nat.add_sub_cancel];exact Nat.pow_log_le_self _ (by omega)
  have h₃ : L<2^k := by rw [hk];exact Nat.lt_pow_succ_log_self (by decide) _
  have h₄ : k<2^v := by rw [hv];exact Nat.lt_pow_succ_log_self (by decide) _
  let m := k-4*v-12
  have h₅ := binary_bit_budget h₁ hu h₄ h₂ (by rfl : m=k-4*v-12)
  have h₆ := h.height_power hx hL.le (by omega : 1≤k) h₃ h₄ (Nat.le_succ (2^m)) h₅
  apply (Nat.pow_le_pow_iff_left (by omega : k≠0)).mp
  rw [←Nat.pow_mul]
  apply Nat.le_trans _ h₆
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_right_comm,←Nat.mul_assoc m]
  apply Nat.mul_le_mul_right
  have h₇ : 8≤v := by
    by_contra! ha
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : v≤7)
    omega
  have h₈ := Nat.le_trans (four_log_bits h₇) h₂
  have h₉ : k-4*v-13+1=m := by unfold m;omega
  rw [Nat.mul_sub m k,Nat.mul_one,←h₉,Nat.add_mul,Nat.one_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.height_asymptotic
