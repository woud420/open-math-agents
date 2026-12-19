import A211384Track22JointManyFee
import A211384Track22JointManyDataLayout

/-!
# Absorbing a bounded initial part of a deletion list
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l : List Nat}

theorem ManyData.raise (h : ManyData b p A l) (hb : b≤c) : ManyData c p A l :=
  ⟨⟨h.large,h.bound,h.order,h.nodup,fun _ hi=>Nat.le_trans (h.low _ hi) hb,
    h.spaced,fun _ hi hh=>Nat.le_trans (h.extra _ hi hh) hb,h.separate,h.first⟩,h.loss⟩

theorem many_fee_reverse (p : Nat) (l : List Nat) : fee p l.reverse=fee p l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,five_fee_append,fee_cons,fee_nil,Nat.mul_one,ih,fee_cons,Nat.mul_comm]

theorem many_filter_fee (hv : ∀ i∈l, 0<i) (hp : p≤k) (hc : 0<c)
    (ha : a (k*v)≤c) : fee p l≤c^l.length*fee p (l.filter (fun i=>decide (v≤i))) := by
  induction l with
  | nil => simp [fee_nil]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hv
    rw [List.filter_cons,List.length_cons,fee_cons]
    by_cases he : v≤i
    · rw [if_pos (decide_eq_true he),fee_cons,Nat.mul_left_comm _ (Q p i)]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (ih hl)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc (by omega))))
    rw [if_neg (by simpa only [decide_eq_true_eq] using he),Nat.pow_succ',Nat.mul_assoc]
    have hh := Nat.le_trans (bounded_transfer (p:=p) hi (by omega : i≤v))
      (term_mono (Nat.mul_le_mul_right _ hp))
    exact Nat.mul_le_mul (Nat.le_trans hh ha) (ih hl)

theorem many_filter_head (hp : IsPrime p) (ht : p≤t) (hv : 0<A)
    (hl : ∀ i, i∈l ↔ Removed p A i) (hm : a (p*A)≤c*modulus (p*A))
    (hk : l.length≤k) (hc : 0<b) (ha : a (t*v)≤b) :
    Q p A≤c*b^k*fee p (l.filter (fun i=>decide (v≤i))).reverse := by
  have hh : ∀ i∈l, 0<i :=
    fun i hi=>Nat.pos_of_dvd_of_pos ((hl _).mp hi).dvd hv
  have he := many_filter_fee hh ht hc ha
  rw [many_fee_reverse,Nat.mul_assoc]
  exact Nat.le_trans (deletion_bound hp hv hl hm) (Nat.mul_le_mul_left _
    (Nat.le_trans he (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc hk))))

end A211384Rounding
#print axioms A211384Rounding.ManyData.raise
#print axioms A211384Rounding.many_fee_reverse
#print axioms A211384Rounding.many_filter_fee
#print axioms A211384Rounding.many_filter_head
