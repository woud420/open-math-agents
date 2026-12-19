import A211384Track22JointFiveBill

/-!
# Charging one interval between consecutive endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat}

set_option exponentiation.threshold 12000

theorem five_exponent (_hm : 1<m) (hu : m≤230) (hv : 2^10000≤m^j)
    (hx : 1<x) (hy : x≤y) :
    ∃ i, m^i*x≤y ∧ (i=0 ∨ 10^9*(m^i*x)≤y) ∧ y≤fiveWidth*(m^i*x) ∧
      10000*i≤j*(y.log2-x.log2) := by
  let k := (y.log2-x.log2)/10000
  have hs := five_log_mono (by omega) hy
  have hk : 10000*k≤y.log2-x.log2 ∧ y.log2-x.log2<10000*(k+1) := by unfold k;omega
  by_cases hi : k=0
  · refine ⟨0,by simpa, .inl rfl,?_,by omega⟩
    rw [Nat.pow_zero,Nat.one_mul]
    apply Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    rw [show y.log2+1=y.log2+1-x.log2+x.log2 by omega,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2)
      (by omega : y.log2+1-x.log2≤11000)) (Nat.le_succ ..))
      (Nat.log2_self_le (by omega))
  have hh := Nat.pow_le_pow_left hv k
  rw [←Nat.pow_mul,←Nat.pow_mul] at hh
  obtain ⟨i,h₁,h₂⟩ := least_of_exists (P:=fun a => 2^(10000*k-50)≤m^a)
    ⟨j*k,Nat.le_trans (Nat.pow_le_pow_of_le (by decide) (Nat.sub_le ..)) hh⟩
  have he : i≤j*k := Nat.le_of_not_lt fun he =>
    h₂ (j*k) he (Nat.le_trans (Nat.pow_le_pow_of_le (by decide) (Nat.sub_le ..)) hh)
  have hf : m^i≤230*2^(10000*k-50) := by
    cases i with
    | zero => have := Nat.pow_pos (by decide : 0<2) (n:=10000*k-50)
              rw [Nat.pow_zero];omega
    | succ i =>
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul hu (Nat.le_of_not_lt fun he => h₂ i (by omega) (Nat.le_of_lt he))
  have ht : 10^9*(m^i*x)≤y := by
    apply Nat.le_trans _ (Nat.log2_self_le (by omega))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hf
      (Nat.le_of_lt (Nat.lt_log2_self (n:=x)))))
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by decide : 10^9*230≤2^49)))
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_of_le (by decide) (by omega)
  refine ⟨i,by omega,.inr ht,?_,?_⟩
  · apply Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    apply Nat.le_trans _ (Nat.mul_le_mul (Nat.le_succ (2^11000))
      (Nat.mul_le_mul h₁ (Nat.log2_self_le (by omega : x≠0))))
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_of_le (by decide) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hk.1

theorem FivePack.segment (h : FivePack n b A H i m)
    (hm : 1<m) (hu : m≤230) (hv : 2^10000≤m^j)
    (hx : 1<x) (hy : x≤y) (ht : 10^10≤y) (ha : y≤A) (hc : FiveEnough b A i y) :
    ∃ k, FiveBill A (b^12*H) x y k 1 ∧ 10000*k≤j*(y.log2-x.log2) := by
  obtain ⟨k,hk,he,hh,hg⟩ := five_exponent hm hu hv hx hy
  have hl := Nat.le_mul_of_pos_left x (Nat.pow_pos (by omega : 0<m) (n:=k))
  refine ⟨k,⟨[m^k*x],by simp,by simp;omega,?_⟩,hg⟩
  rw [fee_cons,fee_nil,Nat.mul_one,Nat.mul_assoc]
  have hf : a (m^k*x)≤(b^12*H)^k*a x := by
    rcases he with he|he
    · simp [he]
    have hs := fo_power_bound (k:=k) hm (t:=y/10^9)
      (fun r hr ht' => h y r hc ht hr (by omega)) hx (by omega)
    have := Nat.mul_le_mul_right (a x) hs
    rw [quot] at this
    exact this
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hf)
  rw [quot]
  exact term_mono hh

end A211384Rounding
#print axioms A211384Rounding.five_exponent
#print axioms A211384Rounding.FivePack.segment
