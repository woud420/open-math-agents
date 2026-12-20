import A211384Track22FiniteTieSliceModulus

/-!
# Payment by moving the larger of two overlapping deletion intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieStride (p : Nat) := if p=2 then 3 else p

theorem tie_stride (_hp : IsPrime p) :
    p≤tieStride p ∧ (p≠2 ∨ ¬2∣tieStride p) := by
  unfold tieStride
  split <;> omega

def TieSparse (p : Nat) (l : List Nat) :=
  ∀ d∈l, ∀ i∈l, ∀ j∈l, j< i → i<d → i<p*j → p*(tieStride p*i)≤d

def TieAllow (p w : Nat) (l : List Nat) :=
  (∀ i∈l, p*i≤w) ∧ ∀ i∈l, ∀ j∈l, j< i → i<p*j → p*(tieStride p*i)≤w

theorem TieSparse.tail (h : TieSparse p (d::l)) : TieSparse p l :=
  fun i hi j hj k hk=>h i (.tail _ hi) j (.tail _ hj) k (.tail _ hk)

theorem TieSparse.allow (h : TieSparse p (d::l)) (ho : (d::l).Pairwise (· > ·))
    (hh : ∀ j∈l, p*j≤d) : TieAllow p d l :=
  ⟨hh,fun i hi j hj hv hs=>h d (.head _) i (.tail _ hi) j (.tail _ hj) hv
    ((List.pairwise_cons.mp ho).1 _ hi) hs⟩

theorem Prior.tie_two_rows (h : Prior n) (hp : IsPrime p) (hi : p≤ i) (hj : j< i)
    (hw : p*(tieStride p*i)≤w) (hn : w<n) (hh : fee p l*c≤a j) :
    fee p (i::j::l)*c≤a w := by
  have hp' := hp.large
  have hs := tie_stride hp
  have ht := h.scale hp (by omega : 1< i) (by omega : 0<tieStride p) hs.2 (by omega)
  have hr := Nat.mul_le_mul hs.1 hj.le
  have hu := Nat.mul_le_mul_left (Q p j) hh
  rw [quot] at hu
  rw [fee_cons,fee_cons,Nat.mul_assoc (Q p i),Nat.mul_assoc (Q p j)]
  exact Nat.le_trans (Nat.mul_le_mul ht (Nat.le_trans hu (term_mono hr)))
    (by rw [quot];exact term_mono hw)

theorem tie_sparse_triple (h : TieSparse p (d::i::l))
    (ho : (d::i::l).Pairwise (· > ·))
    (hp : IsPrime p) (hh : d<p*i) (hj : j∈l) : p*j≤ i := by
  by_contra! hv
  have hi := (List.pairwise_cons.mp ho).1 i (.head _)
  have hu := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 j hj
  have ht := h d (.head _) i (.tail _ (.head _)) j (.tail _ (.tail _ hj)) hu hi hv
  have hp' := hp.large
  have hs := tie_stride hp
  have := Nat.mul_le_mul_left p (Nat.le_mul_of_pos_left i (by omega : 0<tieStride p))
  omega

end A211384Rounding
#print axioms A211384Rounding.tie_stride
#print axioms A211384Rounding.TieSparse.tail
#print axioms A211384Rounding.TieSparse.allow
#print axioms A211384Rounding.Prior.tie_two_rows
#print axioms A211384Rounding.tie_sparse_triple
