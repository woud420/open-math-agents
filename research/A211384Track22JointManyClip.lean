import A211384Track22JointManyCost

/-!
# Clipping interval products between consecutive endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

def manyClip (r : Nat) (l : List Nat) (x : Nat) := (l.map (fun i => a (min x (r*i)))).prod

def ManyGap (r : Nat) (l : List Nat) (x y : Nat) :=
  ∀ i ∈ l, r*i≤x ∨ y≤r*i

theorem many_clip_eq (hf : ∀ i∈l, r*i≤x) : manyClip r l x=(l.map (fun i => a (r*i))).prod := by
  unfold manyClip
  congr 1
  exact List.map_congr_left (fun i hi => by rw [Nat.min_eq_right (hf i hi)])

theorem many_clip_low (hf : ∀ i∈l, x≤r*i) : manyClip r l x=a x^l.length := by
  induction l with
  | nil => simp [manyClip]
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hf
    rw [List.length_cons,Nat.pow_succ',←ih hb]
    simp only [manyClip,List.map_cons,List.prod_cons,Nat.min_eq_left ha]

theorem many_clip_fee (hf : ∀ i∈l, p*i≤x) (hg : ∀ i∈l, i≤x) :
    manyClip p l x=fee p l*manyClip 1 l x := by
  rw [many_clip_eq hf,many_clip_eq (by simpa : ∀ i∈l, 1*i≤x)]
  clear hf hg
  induction l with
  | nil => simp [fee_nil]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,fee_cons,ih,
      Nat.mul_mul_mul_comm (Q p i),Nat.one_mul,quot]

theorem many_clip_pos (hx : 0<x) (hr : 0<r) (hf : ∀ i∈l, 0<i) :
    0<manyClip r l x := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hf
    have := Nat.mul_pos hr ha
    exact Nat.mul_pos (positive (by omega : 0<min x (r*i))) (ih hb)

theorem many_count_le (hp : 0<p) : manyCount 1 l x≤manyCount p l x := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have := Nat.le_mul_of_pos_left i hp
    simp only [manyCount,List.filter_cons,decide_eq_true_eq,Nat.one_mul] at ih ⊢
    split <;> split <;> try simp only [List.length_cons]
    all_goals omega

theorem ManyGap.ratio (h : ManyGap r l x y) (hy : x≤y) :
    manyClip r l y*a x^manyCount r l y=manyClip r l x*a y^manyCount r l y := by
  induction l with
  | nil => simp [manyClip,manyCount]
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp h
    have he := ih hb
    by_cases hu : y≤r*i
    · simp only [manyClip,manyCount,List.filter_cons,decide_eq_true_eq,hu,if_true,
        List.length_cons,List.map_cons,List.prod_cons,Nat.min_eq_left hu,Nat.min_eq_left (Nat.le_trans hy hu),
        Nat.pow_succ'] at he ⊢
      rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (a x),he,Nat.mul_comm (a y) (a x)]
    have hv := ha.resolve_right hu
    simp only [manyClip,manyCount,List.filter_cons,decide_eq_true_eq,hu,if_false,
      List.map_cons,List.prod_cons,Nat.min_eq_right hv,Nat.min_eq_right (Nat.le_trans hv hy)] at he ⊢
    rw [Nat.mul_assoc,he,Nat.mul_assoc]

end A211384Rounding
#print axioms A211384Rounding.many_clip_eq
#print axioms A211384Rounding.many_clip_low
#print axioms A211384Rounding.many_clip_fee
#print axioms A211384Rounding.many_clip_pos
#print axioms A211384Rounding.many_count_le
#print axioms A211384Rounding.ManyGap.ratio
