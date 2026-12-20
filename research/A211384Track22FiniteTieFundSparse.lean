import A211384Track22FiniteTieFundTiny

/-!
# Sparse payments with an arbitrary common factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_sparse_one (he : 2*d≤k) (hl : fee 2 l*b≤a d) :
    fee 2 (d::l)*b≤a k := by
  rw [fee_cons,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hl) (by rw [quot];exact term_mono he)

theorem Prior.tie_sparse_two (h : Prior n)
    (hd : 1<d) (hm : 1<m) (hi : m<d) (he : d<2*m)
    (hh : SpanPair k d m) (hn : k<n) (hl : fee 2 l*b≤a m) :
    fee 2 (d::m::l)*b≤a k := by
  rw [fee_cons,fee_cons,Nat.mul_assoc (Q 2 d),Nat.mul_assoc (Q 2 m)]
  rcases hh with hh|hh|⟨hh,hh'⟩
  · omega
  · have h₁ := h.scale twoPrime hd (by decide : 0<3) (.inr (by decide)) (by omega)
    have h₂ := Nat.mul_le_mul_left (Q 2 m) hl
    rw [quot] at h₂
    exact Nat.le_trans (Nat.mul_le_mul h₁ (Nat.le_trans h₂ (term_mono (by omega : 2*m≤3*d))))
      (by rw [quot];exact term_mono (by omega))
  have h₁ := h.scale twoPrime hm (by decide : 0<3) (.inr (by decide)) (by omega)
  have h₂ := Nat.mul_le_mul_left (Q 2 d) (Nat.le_trans hl (term_mono hi.le))
  rw [quot] at h₂
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul h₁ (Nat.le_trans h₂ (term_mono hh)))
    (by rw [quot];exact term_mono (by omega))

theorem Prior.tie_sparse_list (h : Prior n) (hs : SpanSparse l)
    (ho : l.Pairwise (· > ·)) (hk : b≤a k) (hb : ∀ d∈l, b≤a d) (hn : k<n) (ha : SpanAllow k l) :
    fee 2 l*b ≤ a k := by
  induction l using List.twoStepInduction generalizing k with
  | nil => rw [fee_nil,Nat.one_mul];exact hk
  | singleton d =>
    obtain ⟨hd,hl⟩ := ha.1 d (.head _)
    exact tie_sparse_one hl (by rw [fee_nil,Nat.one_mul];exact hb _ (.head _))
  | cons_cons d m l ih₁ ih₂ =>
    obtain ⟨hd,hd'⟩ := ha.1 d (.head _)
    obtain ⟨hm,hm'⟩ := ha.1 m (.tail _ (.head _))
    have hmd := (List.pairwise_cons.mp ho).1 m (.head _)
    have hm'₁ := (List.pairwise_cons.mp ho).2
    have hm'₂ := (List.pairwise_cons.mp hm'₁).2
    by_cases he : 2*m≤d
    · apply tie_sparse_one hd'
      apply ih₂ m hs.tail hm'₁ (hb _ (.head _)) (fun _ he=>hb _ (.tail _ he)) (by omega)
      apply hs.after ho
      intro i hi
      refine ⟨(ha.1 i (.tail _ hi)).1,?_⟩
      rcases List.mem_cons.mp hi with rfl|hl
      · exact he
      have hh := (List.pairwise_cons.mp hm'₁).1 i hl
      omega
    apply h.tie_sparse_two hd hm hmd (by omega)
      (ha.2 d (.head _) m (.tail _ (.head _)) hmd) hn
    apply ih₁ hs.tail.tail hm'₂ (hb _ (.tail _ (.head _)))
      (fun _ he=>hb _ (.tail _ (.tail _ he))) (by omega)
    apply hs.tail.after hm'₁
    intro i hi
    refine ⟨(ha.1 i (.tail _ (.tail _ hi))).1,?_⟩
    have him := (List.pairwise_cons.mp hm'₁).1 i hi
    have hi' := hs d (.head _) m (.tail _ (.head _)) i (.tail _ (.tail _ hi)) him hmd
    omega

end A211384Rounding
#print axioms A211384Rounding.tie_sparse_one
#print axioms A211384Rounding.Prior.tie_sparse_two
#print axioms A211384Rounding.Prior.tie_sparse_list
