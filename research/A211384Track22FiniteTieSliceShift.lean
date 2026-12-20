import A211384Track22FiniteTieSliceSparseRows

/-!
# Accounting for a polynomial weight at the smallest shifted deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieGap.overlap (h : TieGap n d c) (hh : Prior n) (hp : IsPrime p)
    (hw : w<n) (hd : d≤w^6) (hl : ∀ i∈l, p≤ i ∧ d≤p*i*w)
    (ho : l.Pairwise (fun i j=>j< i ∧ d≤p*j*i))
    (hs : TieSparse p l) (ha : TieAllow p w l) :
    fee p l*c≤a w := by
  have hp' := hp.large
  induction l using List.twoStepInduction generalizing w with
  | nil => rw [fee_nil,Nat.one_mul];exact h.1 w hw hd
  | singleton i =>
    rw [fee_cons,fee_nil,Nat.mul_one]
    exact h.single hp' (hl i (.head _)).1 hw (ha.1 i (.head _)) (hl i (.head _)).2
  | cons_cons i j l ih₁ ih₂ =>
    have ho' : (i::j::l).Pairwise (· > ·) := ho.imp fun hv=>hv.1
    obtain ⟨ho,hj⟩ := List.pairwise_cons.mp ho
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    have hij := ho j (.head _)
    have hr := ha.1 i (.head _)
    have hv := lt_index hp' (by have := hi.1;omega : 0< i)
    have hu : d≤ i^6 := Nat.le_trans hij.2 (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left p hij.1.le)
        (Nat.mul_le_mul_right _ hi.1)))
      (by rw [show i*i*i=i^3 by ring];exact Nat.pow_le_pow_right (by omega) (by decide)))
    by_cases he : p*j≤ i
    · have hh' : ∀ v∈j::l, p*v≤ i := by
        intro v h₁
        rcases List.mem_cons.mp h₁ with rfl|h₂
        · exact he
        exact Nat.le_trans (Nat.mul_le_mul_left p ((List.pairwise_cons.mp hj).1 _ h₂).1.le) he
      have h₀ := ih₂ j (by omega : i<n) hu (fun v hv=>⟨(hl v hv).1,(ho v hv).2⟩) hj hs.tail
        (hs.allow ho' hh')
      rw [fee_cons,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ h₀) (by rw [quot];exact term_mono hr)
    have hh' := ha.2 i (.head _) j (.tail _ (.head _)) hij.1 (by omega)
    apply hh.tie_two_rows hp hi.1 hij.1 hh' hw
    obtain ⟨hj,ho⟩ := List.pairwise_cons.mp hj
    have hv' := (hl j (.head _)).1
    have hu' : d≤ j^6 := by
      apply Nat.le_trans hij.2
      apply Nat.le_trans (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ hv') (Nat.le_trans (by omega : i≤p*j)
          (Nat.mul_le_mul_right _ hv')))
      rw [show j*j*(j*j)=j^4 by ring]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    exact ih₁ (by omega : j<n) hu' (fun v hv=>⟨(hl v (.tail _ hv)).1,(hj v hv).2⟩)
      ho hs.tail.tail (hs.tail.allow (List.pairwise_cons.mp ho').2
        (fun _ hv=>tie_sparse_triple hs ho' hp (by omega) hv))

end A211384Rounding
#print axioms A211384Rounding.TieGap.overlap
