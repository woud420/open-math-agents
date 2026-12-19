import A211384Track22OffsetLEvenTop

/-!
# Bounding the number of odd prime divisors using even low indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat} {D : Nat}

theorem AboveTwo.offset_even_high (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n x, OffsetEven n b x → w≤x → c<Q 2 x := by
  obtain ⟨w,hw⟩ := hg.quotients (by decide : 3≤4) (b*c)
  refine ⟨w,?_⟩
  intro n x h hx
  apply Nat.lt_of_not_ge
  intro hh
  have ht := Nat.mul_le_mul h.low hh
  rw [←q_mul (by decide : 0<2) h.pos] at ht
  exact Nat.not_le_of_lt (hw x hx) ht

theorem AboveTwo.offset_even_many (hg : AboveTwo) (b D : Nat) :
    ∃ t, ∀ n x d l k, OffsetEven n b d → Supports 2 x d l →
      l.Pairwise (· < ·) → t+k≤l.length → b*D^(2*k)<Q 2 d := by
  obtain ⟨u,hu⟩ := hg.offset_even_high b b
  obtain ⟨v,hv⟩ := hg.even_cost (b*(D*D))
  refine ⟨u+v,?_⟩
  intro n x d l k h hs ho hl
  induction k generalizing d l with
  | zero =>
    have := hs.length ho h.pos
    rw [Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    exact hu n d h (by omega)
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons y l =>
      obtain ⟨r,e,hr,hn,he,_,_,ht⟩ := hs.peel ho h.pos
      have hh := hr.large
      have hp := h.part he (odd_prime_not_even hr (by omega))
      have hh' := hs.length ho h.pos
      rw [List.length_cons] at hl hh'
      have hi := ih e l hp ht (List.pairwise_cons.mp ho).2 (by omega)
      have hx := h.factor_step he hr hn (fun _ _ => hv n _ _ h.before) (by omega)
      rw [Nat.mul_succ,Nat.pow_add,Nat.pow_two,←Nat.mul_assoc,Nat.mul_comm _ (D*D)]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hi)) hx

theorem AboveTwo.offset_even_count (hg : AboveTwo) (b D : Nat) (hp : 0<D) :
    ∃ w, ∀ n x d l, OffsetEven n b x → Links 2 x D →
      (d::l).Pairwise (· < ·) → (∀ y∈d::l, Removed 2 x y) →
      Q 2 x≤b*fee 2 (d::l) → l.length+1≤w := by
  obtain ⟨t,ht⟩ := hg.offset_even_many b D
  refine ⟨2*(t+6),?_⟩
  intro n x d l h hc ho hl hm
  have hh := head_cost (by decide) hc h.pos ho hl hm
  have hs := supports_tail h.pos ho hl
  have hd := (h.removed (hl d (.head _))).1
  let k := l.length/2+1
  apply Nat.le_of_not_lt
  intro he
  have hv := ht n x d l k hd hs (List.pairwise_cons.mp ho).2 (by unfold k;omega)
  exact Nat.not_lt_of_le (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hp (by unfold k;omega)))) hv

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.offset_even_high
#print axioms A211384Rounding.AboveTwo.offset_even_many
#print axioms A211384Rounding.AboveTwo.offset_even_count
