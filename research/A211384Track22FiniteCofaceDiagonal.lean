import A211384Track22FiniteCofaceTogether

/-!
# Symmetric products are a square times the diagonal
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_diagonal_prod (f : Nat → Nat → Nat) (l : Finset Nat)
    (hs : ∀ i∈l, ∀ j∈l, f i j=f j i) :
    ∃ w, (∏ i∈l, ∏ j∈l, f i j)=w^2*(∏ i∈l, f i i) := by
  induction l using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i l hi ih =>
    have hh : ∀ i∈l, ∀ j∈l, f i j=f j i :=
      fun u hu v hv=>hs u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    obtain ⟨w,hw⟩ := ih hh
    have he : (∏ j∈l, f i j)=∏ j∈l, f j i := by
      apply Finset.prod_congr rfl
      exact fun j hj=>hs i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
    refine ⟨w*(∏ j∈l, f j i),?_⟩
    simp only [Finset.prod_insert hi,Finset.prod_mul_distrib,he,hw,Nat.pow_two]
    ac_rfl

def faceDiagonal (p z b : Nat) :=
  ∏ i∈z.properDivisors, faceCell p p z (faceLimit p p z b) i i

theorem face_diagonal (hp : IsPrime p) (hz : 1<z) (hb : 0<b)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    ∃ w, residual (requirement p p z) b=w^2*faceDiagonal p z b := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  rw [←face_total hp hp hz he ha ha hb]
  exact face_diagonal_prod _ _ fun _ hi _ hj=>face_cell_symm hp' hp'
    ((corner_row_iff hz').mp hi).1 ((corner_row_iff hz').mp hj).1

end A211384Rounding
#print axioms A211384Rounding.face_diagonal_prod
#print axioms A211384Rounding.face_diagonal
