import A211384Track22JointManyArray

/-!
# Even and odd lengths of an arbitrarily long compression chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat} {l : List Nat}

theorem ManyCenters.lift (h : ManyCenters b A w l) (hp : Prior n)
    (hn : 2*A<n) (hh : ∀ i, 1<i → i≤A → Q 2 i≤H)
    (hb : 0<b) (hx : w≤A) (hd : 1<w) (hl : 2*k≤l.length)
    (hf : q≤b^2*Q 2 w) : q^(2^k)≤(b^4)^(2^k)*H := by
  have ha := h.square hp hn hh hb hx hd hl
  have hv := Nat.pow_le_pow_left hf (2^k)
  rw [Nat.mul_pow,←Nat.pow_mul b] at hv
  apply Nat.le_trans hv
  apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

theorem ManyCenters.three (h : ManyCenters b A x l) (hp : Prior n)
    (hn : 2*A<n) (hh : ∀ i, 1<i → i≤A → Q 2 i≤H)
    (hb : 0<b) (hd : 1<x) (hl : 2*k+1≤l.length) :
    Q 3 x^(2^k)≤(b^4)^(2^k)*H := by
  cases l with
  | nil => simp at hl
  | cons i l =>
    obtain ⟨h₁,h₂,h₃⟩ := h.first
    obtain ⟨w,hw,hw',he⟩ := hp.many_shrink hd (by omega) (by omega) h₃
    apply (h.tail (by omega : 10*w≤9*i)).lift hp hn hh hb (by omega) hw (by simp at hl;omega)
    rw [Nat.pow_two]
    exact Nat.le_trans he (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left b hb))

theorem ManyCenters.five (h : ManyCenters b A (3*x) l) (hp : Prior n)
    (hn : 2*A<n) (hh : ∀ i, 1<i → i≤A → Q 2 i≤H)
    (hb : 0<b) (hd : 1<x) (hl : 2*k+2≤l.length) :
    Q 5 x^(2^k)≤(b^4)^(2^k)*H := by
  cases l with
  | nil => simp at hl
  | cons i l =>
    cases l with
    | nil => simp at hl
    | cons j l =>
      obtain ⟨h₁,_,h₂⟩ := h.first
      have hi := (List.pairwise_cons.mp h.spacing).1 j (List.mem_cons_self ..)
      have ht := h.tail (by omega : 10*x≤9*i)
      obtain ⟨_,h₃,h₄⟩ := ht.first
      obtain ⟨m,hm,ha,hf⟩ := ceil_mul (by omega : 0<3*x) (by omega : 0<i)
      rw [Nat.mul_left_comm] at ha hf
      have hv := hp.fo_compress hd (by decide : 0<5) hm (.inl (by decide))
        (Nat.le_refl _) (by omega : 5*(m*x)≤2*i) ha (by omega) h₂
      obtain ⟨w,hw,hw',he⟩ := hp.many_shrink (by omega : 1<m*x) (by omega) (by omega) h₄
      apply (ht.tail (by omega : 10*w≤9*j)).lift hp hn hh hb (by omega) hw (by simp at hl;omega)
      rw [Nat.pow_two,Nat.mul_assoc]
      exact Nat.le_trans hv (Nat.mul_le_mul_left _ he)

end A211384Rounding
#print axioms A211384Rounding.ManyCenters.lift
#print axioms A211384Rounding.ManyCenters.three
#print axioms A211384Rounding.ManyCenters.five
