import A211384Track22JointManySumBound

/-!
# Accumulating charges between consecutive endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H f g : Nat} {l s : List Nat}

structure ManyShort (b p A : Nat) (l s : List Nat) : Prop where
  layout : ManyLayout b p A l
  prime : 0<p
  initial : ∃ t, l=s++t
  length : s.length≤30

theorem ManyShort.bound (h : ManyShort b p A l s) (i : Nat) (hi : i∈s) :
    10^10≤i ∧ i≤p*i ∧ p*i≤A := by
  obtain ⟨t,ht⟩ := h.initial
  have hh := h.layout.bound i (by rw [ht];exact List.mem_append_left _ hi)
  exact ⟨hh.1,Nat.le_mul_of_pos_left _ h.prime,hh.2⟩

theorem ManyShort.order (h : ManyShort b p A l s) : s.Pairwise (fun a b=>b≤a) := by
  obtain ⟨t,ht⟩ := h.initial
  have hh := h.layout.order
  rw [ht,List.pairwise_append] at hh
  exact hh.1

theorem ManyShort.count (h : ManyShort b p A l s) (r y : Nat) :
    manyCount r s y≤manyCount r l y := by
  obtain ⟨t,ht⟩ := h.initial
  unfold manyCount
  rw [ht,List.filter_append,List.length_append]
  omega

structure ManyPlan (p A H : Nat) (s : List Nat) (x f g : Nat) : Prop where
  low : 10^10≤x
  high : x≤A
  charge : ManyCharge A H (manyClip p s x) (manyClip 1 s x) f g
  sum : 10000*f+manySum 1 p 0 s x ≤ manySum p p 0 s x

theorem ManyShort.begin_plan (h : ManyShort b p A l s) (H : Nat) (ha : 10^10≤A) :
    ManyPlan p A H s (10^10) 0 0 := by
  have ht : ∀ i∈s, 10^10≤p*i := fun i hi=>
    Nat.le_trans (h.bound i hi).1 (h.bound i hi).2.1
  have hb : ∀ i∈s, 10^10≤1*i := fun i hi=>by rw [Nat.one_mul];exact (h.bound i hi).1
  refine ⟨Nat.le_refl _,ha,?_,?_⟩
  · rw [many_clip_low ht,many_clip_low hb]
    exact ⟨[],by simp,by simp,by simp [fee_nil]⟩
  rw [many_sum_same p 0 ht hb,Nat.mul_zero,Nat.zero_add]
  exact Nat.le_refl _

theorem ManyShort.step (h : ManyShort b p A l s) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hi : ManyPlan p A (manyBase b (Q 2 d)) s x f g)
    (ht : ManyGap p s x y) (hs : ManyGap 1 s x y) (hy : x≤y) (ha : y≤A) :
    ∃ i j, ManyPlan p A (manyBase b (Q 2 d)) s y i j ∧ j≤g+30 := by
  have hx := hi.low
  have he := many_count_le (x:=y) (l:=s) h.prime
  have hl := Nat.le_trans (many_count_size (x:=y) (p:=p) (l:=s)) h.length
  obtain ⟨k,hk,hv⟩ := h.layout.segment hn hh hd hb (by omega) hy (by omega) ha
    (h.count p y) (h.count 1 y) he hl
  have hn' : 0<x := by omega
  refine ⟨_,_,⟨by omega,ha,hi.charge.move ht hs hn' hy h.prime
    (fun i hi=>by have := (h.bound i hi).1;omega) hk,?_⟩,by omega⟩
  have hh' := hi.sum
  have hu := many_budget_le p hl he
  have hq := many_budget_le p (i:=manyCount 1 s y) (j:=0) (by omega) (by omega)
  have he' : manyBudget p (manyCount p s y)-manyBudget p 0 =
      (manyBudget p (manyCount 1 s y)-manyBudget p 0) +
      (manyBudget p (manyCount p s y)-manyBudget p (manyCount 1 s y)) := by omega
  rw [ht.sum p hn' hy (by simpa using h.length : 0+s.length≤30) h.order,
    hs.sum p hn' hy (by simpa using h.length : 0+s.length≤30) h.order,
    Nat.zero_add,Nat.zero_add,he',Nat.add_mul,Nat.mul_add]
  omega

end A211384Rounding
#print axioms A211384Rounding.ManyShort.bound
#print axioms A211384Rounding.ManyShort.order
#print axioms A211384Rounding.ManyShort.count
#print axioms A211384Rounding.ManyShort.begin_plan
#print axioms A211384Rounding.ManyShort.step
