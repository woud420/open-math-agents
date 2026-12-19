import A211384Track22JointManyBudgetUse

/-!
# Scaled charges for intervals and products of quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H f g : Nat} {l s : List Nat}

def ManyBill (A H x y f g : Nat) :=
  ∃ l : List Nat, l.length≤g ∧ (∀ i∈l, 1<i ∧ i≤A) ∧
    a y^manyScale≤(fee fiveWidth l)^manyScale * H^f * a x^manyScale

def ManyCharge (A H v w f g : Nat) :=
  ∃ l : List Nat, l.length≤g ∧ (∀ i∈l, 1<i ∧ i≤A) ∧
    v^manyScale≤(fee fiveWidth l)^manyScale * H^f * w^manyScale

theorem many_fee_flat (l : List Nat) (k p : Nat) :
    fee p (List.replicate k l).flatten=fee p l^k := by
  induction k with
  | zero => simp [fee_nil]
  | succ k ih => rw [List.replicate_succ,List.flatten_cons,five_fee_append,ih,Nat.pow_succ']

theorem many_length_flat (l : List Nat) (k : Nat) :
    (List.replicate k l).flatten.length=k*l.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul];omega

theorem ManyBill.scale (h : ManyBill A H x y f g) (k : Nat) :
    ManyCharge A H (a y^k) (a x^k) (k*f) (k*g) := by
  obtain ⟨l,hl,hh,he⟩ := h
  refine ⟨(List.replicate k l).flatten,by
    rw [many_length_flat];exact Nat.mul_le_mul_left _ hl,?_,?_⟩
  · intro i hi
    obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp hi
    have := (List.mem_replicate.mp hs).2
    subst s
    exact hh i hv
  rw [many_fee_flat,←Nat.pow_mul (a y),←Nat.pow_mul (a x),←Nat.pow_mul (fee fiveWidth l),
    Nat.mul_comm k manyScale,Nat.mul_comm k f,Nat.pow_mul,Nat.pow_mul,
    Nat.pow_mul (a x),Nat.pow_mul H]
  have hv := Nat.pow_le_pow_left he k
  rw [Nat.mul_pow,Nat.mul_pow] at hv
  exact hv

theorem ManyCharge.combine (h : ManyCharge A H x y f g) (h' : ManyCharge A H z w i j) :
    ManyCharge A H (x*z) (y*w) (f+i) (g+j) := by
  obtain ⟨l,hl,hh,he⟩ := h
  obtain ⟨s,hs,hk,hv⟩ := h'
  refine ⟨l++s,by rw [List.length_append];omega,List.forall_mem_append.mpr ⟨hh,hk⟩,?_⟩
  rw [five_fee_append,Nat.pow_add,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
  exact Nat.le_trans (Nat.mul_le_mul he hv) (Nat.le_of_eq (by ac_rfl))

theorem ManyCharge.cancel (h : ManyCharge A H (x*z) (y*z) f g) (hz : 0<z) :
    ManyCharge A H x y f g := by
  obtain ⟨l,hl,hh,he⟩ := h
  rw [Nat.mul_pow,Nat.mul_pow y,←Nat.mul_assoc] at he
  exact ⟨l,hl,hh,Nat.le_of_mul_le_mul_right he (Nat.pow_pos hz)⟩

end A211384Rounding
#print axioms A211384Rounding.many_fee_flat
#print axioms A211384Rounding.many_length_flat
#print axioms A211384Rounding.ManyBill.scale
#print axioms A211384Rounding.ManyCharge.combine
#print axioms A211384Rounding.ManyCharge.cancel
