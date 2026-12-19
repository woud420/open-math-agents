import A211384Track22JointFivePack

/-!
# Combining logarithmic bounds for the four deletion quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H f g : Nat} {l s : List Nat}

set_option exponentiation.threshold 12000

def fiveWidth := 2^11000+1

theorem five_fee_append (p : Nat) (l s : List Nat) :
    fee p (l++s) = fee p l*fee p s := by
  induction l with
  | nil => rw [List.nil_append,fee_nil,Nat.one_mul]
  | cons i l ih => rw [List.cons_append,fee_cons,ih,fee_cons,Nat.mul_assoc]

def FiveBill (A H x y f g : Nat) :=
  ∃ l : List Nat, l.length≤g ∧ (∀ i∈l, 1<i ∧ i≤A) ∧
    a y≤fee fiveWidth l * H^f * a x

theorem FiveBill.chain (h : FiveBill A H x y f g) (h' : FiveBill A H y z i j) :
    FiveBill A H x z (f+i) (g+j) := by
  obtain ⟨l,hl,hh,he⟩ := h
  obtain ⟨s,hs,hk,hv⟩ := h'
  refine ⟨l++s,by rw [List.length_append];omega,List.forall_mem_append.mpr ⟨hh,hk⟩,?_⟩
  rw [five_fee_append,Nat.pow_add]
  exact Nat.le_trans hv (Nat.le_trans (Nat.mul_le_mul_left _ he) (Nat.le_of_eq (by ac_rfl)))

def FiveCharge (A H z f g : Nat) :=
  ∃ l : List Nat, l.length≤g ∧ (∀ i∈l, 1<i ∧ i≤A) ∧ z≤fee fiveWidth l * H^f

theorem FiveBill.charge (h : FiveBill A H (x/p) x f g) (hx : 0<x/p)
    (hp : p∣x) : FiveCharge A H (Q p (x/p)) f g := by
  obtain ⟨l,hl,hh,he⟩ := h
  refine ⟨l,hl,hh,Nat.le_of_mul_le_mul_right ?_ (positive hx)⟩
  rw [quot,Nat.mul_div_cancel' hp]
  exact he

theorem FiveCharge.combine (h : FiveCharge A H x f g) (h' : FiveCharge A H y i j) :
    FiveCharge A H (x*y) (f+i) (g+j) := by
  obtain ⟨l,hl,hh,he⟩ := h
  obtain ⟨s,hs,hk,hv⟩ := h'
  refine ⟨l++s,by rw [List.length_append];omega,List.forall_mem_append.mpr ⟨hh,hk⟩,?_⟩
  rw [five_fee_append,Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul he hv) (Nat.le_of_eq (by ac_rfl))

theorem FiveCharge.cap (h : FiveCharge A H x f g) (hh : 0<H) (hf : f≤i) (hg : g≤j) :
    FiveCharge A H x i j := by
  obtain ⟨l,hl,hh',he⟩ := h
  exact ⟨l,Nat.le_trans hl hg,hh',Nat.le_trans he (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hh hf))⟩

theorem five_log_mono (hx : 0<x) (h : x≤y) : x.log2≤y.log2 :=
  Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.log2_self_le (by omega)) h) Nat.lt_log2_self))

theorem five_log_prod (hx : 0<x/p) (hp : p∣x) (hl : p<2^(10000*(k+1)+100)) :
    x.log2≤(x/p).log2+10000*k+10101 := by
  have he := Nat.mul_le_mul (Nat.le_of_lt hl) (Nat.le_of_lt (Nat.lt_log2_self (n:=x/p)))
  rw [Nat.mul_div_cancel' hp,←Nat.pow_add] at he
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans (Nat.log2_self_le (by have := Nat.div_le_self x p;omega : x≠0)) he)
  omega

end A211384Rounding
#print axioms A211384Rounding.FiveBill.chain
#print axioms A211384Rounding.FiveBill.charge
#print axioms A211384Rounding.FiveCharge.combine
#print axioms A211384Rounding.FiveCharge.cap
#print axioms A211384Rounding.five_log_mono
#print axioms A211384Rounding.five_log_prod
