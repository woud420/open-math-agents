import A211384Track22FiniteTieSliceCrossPair

/-!
# A sharp top pair estimate for the earlier-modulus comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieGap.top_shift (h : TieGap n d c) (hh : Prior n) (hp : IsPrime p)
    (hw : w<n) (hd : d≤w^6) (hl : ∀ i∈l, p≤ i ∧ d≤p*i*w)
    (ho : l.Pairwise (fun i j=>j< i ∧ d≤p*j*i))
    (hs : TieSparse p l) (ha : ∀ i∈l, p*i≤w)
    (ht : ∀ i∈l, ∀ j∈l, j< i → i<p*j → Q p i*(Q p j*a j)≤a w) :
    fee p l*c≤a w := by
  have hp' := hp.large
  cases l with
  | nil => rw [fee_nil,Nat.one_mul];exact h.1 w hw hd
  | cons i l =>
    cases l with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one]
      exact h.single hp' (hl i (.head _)).1 hw (ha i (.head _)) (hl i (.head _)).2
    | cons j l =>
      have ho' : (i::j::l).Pairwise (· > ·) := ho.imp fun hv=>hv.1
      have hr := ha i (.head _)
      obtain ⟨ho,hj⟩ := List.pairwise_cons.mp ho
      obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
      have hij := ho j (.head _)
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
        have h₀ := h.overlap hh hp (by omega : i<n) hu (fun v hv=>⟨(hl v hv).1,(ho v hv).2⟩)
          hj hs.tail (hs.allow ho' hh')
        rw [fee_cons,Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ h₀) (by rw [quot];exact term_mono hr)
      have hh' := ht i (.head _) j (.tail _ (.head _)) hij.1 (by omega)
      obtain ⟨hj,ho⟩ := List.pairwise_cons.mp hj
      have hv' := (hl j (.head _)).1
      have hu' : d≤ j^6 := by
        apply Nat.le_trans hij.2
        apply Nat.le_trans (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ hv') (Nat.le_trans (by omega : i≤p*j)
            (Nat.mul_le_mul_right _ hv')))
        rw [show j*j*(j*j)=j^4 by ring]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      have hz := h.overlap hh hp (by omega : j<n) hu'
        (fun v hv=>⟨(hl v (.tail _ hv)).1,(hj v hv).2⟩)
        ho hs.tail.tail (hs.tail.allow (List.pairwise_cons.mp ho').2
          (fun _ hv=>tie_sparse_triple hs ho' hp (by omega) hv))
      rw [fee_cons,fee_cons,Nat.mul_assoc (Q p i),Nat.mul_assoc (Q p j)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz)) hh'

end A211384Rounding
#print axioms A211384Rounding.TieGap.top_shift
