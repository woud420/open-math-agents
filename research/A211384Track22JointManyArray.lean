import A211384Track22JointManySquare

/-!
# Exponential compression along an unbounded list of low centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat} {l : List Nat}

structure ManyCenters (b A x : Nat) (l : List Nat) : Prop where
  spacing : l.Pairwise (fun i j => 9*i≤2*j)
  limits : ∀ i∈l, 5*x≤i ∧ i≤A ∧ Q 2 i≤b

theorem ManyCenters.tail (h : ManyCenters b A x (i::l)) (hl : 10*d≤9*i) :
    ManyCenters b A d l := by
  obtain ⟨hs,ht⟩ := List.pairwise_cons.mp h.spacing
  exact ⟨ht,fun j hj => ⟨by have := hs j hj;omega,(h.limits j (List.mem_cons_of_mem _ hj)).2⟩⟩

theorem ManyCenters.first (h : ManyCenters b A x (i::l)) :
    5*x≤i ∧ i≤A ∧ Q 2 i≤b := h.limits _ (List.mem_cons_self ..)

theorem ManyCenters.square (h : ManyCenters b A x l) (hp : Prior n)
    (hn : 2*A<n) (hh : ∀ i, 1<i → i≤A → Q 2 i≤H)
    (hb : 0<b) (hx : x≤A) (hd : 1<x) (hl : 2*k≤l.length) :
    Q 2 x^(2^k)≤b^(2*(2^k-1))*H := by
  induction k generalizing x l with
  | zero => simpa using hh _ hd hx
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      cases l with
      | nil => simp at hl;omega
      | cons j l =>
        obtain ⟨h₁,_,h₂⟩ := h.first
        have hi := (List.pairwise_cons.mp h.spacing).1 j (List.mem_cons_self ..)
        have ht := h.tail (by omega : 10*x≤9*i)
        obtain ⟨_,h₃,h₄⟩ := ht.first
        obtain ⟨w,hw,hw',he⟩ := hp.many_square hd h₁ hi (by omega) h₂ h₄
        have hr := ih (ht.tail (by omega : 10*w≤9*j)) (by omega) hw (by simp at hl;omega)
        have hv := Nat.pow_le_pow_left he (2^k)
        rw [Nat.mul_pow,←Nat.pow_mul b] at hv
        rw [Nat.pow_succ',Nat.pow_mul]
        apply Nat.le_trans hv
        apply Nat.le_trans (Nat.mul_le_mul_left _ hr)
        rw [←Nat.mul_assoc,←Nat.pow_add]
        have := Nat.pow_pos (by decide : 0<2) (n:=k)
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.ManyCenters.tail
#print axioms A211384Rounding.ManyCenters.first
#print axioms A211384Rounding.ManyCenters.square
