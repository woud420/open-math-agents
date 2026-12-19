import A211384Track22JointManyBill

/-!
# Translating compressed bounds to a common exponent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H D : Nat}

theorem many_power (hm : 1<m) (hf : ∀ d, 1<d → d≤t → Q m d^D≤H)
    (hx : 1<x) (ht : m^k*x≤t) : Q (m^k) x^D≤H^k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero]
    have hh := quot 1 x
    rw [Nat.one_mul] at hh
    have he := Nat.mul_right_cancel (positive (by omega : 0<x)) (hh.trans (Nat.one_mul _).symm)
    rw [he,Nat.one_pow];exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at ht
    have hp := Nat.pow_pos (by omega : 0<m) (n:=k)
    have hi := Nat.le_mul_of_pos_left x hp
    have hj := Nat.le_mul_of_pos_left (m^k*x) (by omega : 0<m)
    rw [Nat.pow_succ',q_mul hp (by omega),Nat.mul_pow,Nat.pow_succ']
    exact Nat.mul_le_mul (hf _ (by omega) (by omega)) (ih (by omega))

theorem many_split (hd : d≤k) (hb : 0<b)
    (hl : q^(2^d)≤(b^4)^(2^d)*H) : q^(2^k)≤(b^(12*2^k)*H)^(2^(k-d)) := by
  have he : 2^d*2^(k-d)=2^k := by rw [←Nat.pow_add,show d+(k-d)=k by omega]
  have hv : (b^4)^(2^d)*H≤b^(12*2^k)*H := by
    rw [←Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb
      (by have := Nat.pow_le_pow_of_le (by decide : 1<2) hd;omega))
  exact Nat.le_trans (by rw [←he,Nat.pow_mul];exact Nat.le_refl _ : q^(2^k)≤(q^(2^d))^(2^(k-d)))
    (Nat.pow_le_pow_left (Nat.le_trans hl hv) _)

theorem many_rate_bound (hi : 1≤i) :
    ∃ m, 1<m ∧ m≤5 ∧ 2^10000≤m^(manyRate i) ∧
      ((m=3 ∧ 2*((i-1)/2)+1=i) ∨ (m=5 ∧ 2*((i-1)/2)+2=i)) := by
  by_cases ho : i%2=1
  · rw [manyRate,if_pos ho]
    exact ⟨3,by decide,by decide,by decide +kernel,.inl ⟨rfl,by omega⟩⟩
  rw [manyRate,if_neg ho]
  exact ⟨5,by decide,by decide,by decide +kernel,.inr ⟨rfl,by omega⟩⟩

end A211384Rounding
#print axioms A211384Rounding.many_power
#print axioms A211384Rounding.many_split
#print axioms A211384Rounding.many_rate_bound
