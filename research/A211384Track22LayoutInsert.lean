import A211384Track22FiveLayoutProof

/-!
# Insertion of a list of odd quotient factors before the maximum
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

theorem fee_pos_of_bounds (hu : 0<u) (hl : ∀ i∈l, 1<i ∧ i≤x) : 0<fee u l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.forall_mem_cons.mp hl
    rw [fee_cons]
    exact Nat.mul_pos (q_pos hu (by omega)) (ih ht)

theorem Prior.layout_list (h : Prior n) (hx : 0<x) (hu : 0<u) (ho : ¬2∣u)
    (hl : ∀ i∈l, 1<i ∧ i≤x) (hn : (2*u)^l.length*x<n) :
    fee u l*a x≤a ((2*u)^l.length*x) := by
  induction l with
  | nil => simp [fee_nil]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.forall_mem_cons.mp hl
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc] at hn ⊢
    have hv := Nat.le_mul_of_pos_left x
      (Nat.pow_pos (Nat.mul_pos (by decide : 0<2) hu) (n:=l.length))
    have hz := Nat.le_mul_of_pos_left ((2*u)^l.length*x) (Nat.mul_pos (by decide : 0<2) hu)
    rw [fee_cons,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (ih ht (by omega)))
    apply h.tri_move hu ho hi.1 (by omega) _ hn
    rw [Nat.mul_assoc 2 u, Nat.mul_left_comm 2 u]
    exact Nat.mul_le_mul_left _ (by omega)

theorem Prior.layout_insert (h : Prior n) (hd : HighAt x d)
    (hu : 0<u) (ho : ¬2∣u) (hl : ∀ i∈l, 1<i ∧ i≤x)
    (hp : 2^m*(4*(2*u)^l.length)≤p) (hn : 2*(p*x)<n) :
    Q 2 d^m*fee u l≤Q p x := by
  have hd' := hd.large
  have ht := hd.bound
  have hx : 0<x := by omega
  have hh := Nat.mul_le_mul_right x hp
  rw [Nat.mul_assoc,Nat.mul_assoc 4] at hh
  have hi := Nat.le_mul_of_pos_left x
    (Nat.pow_pos (Nat.mul_pos (by decide : 0<2) hu) (n:=l.length))
  have hv := Nat.le_mul_of_pos_left (4*((2*u)^l.length*x)) (Nat.pow_pos (by decide : 0<2) (n:=m))
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [Nat.mul_assoc,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h.layout_list hx hu ho hl (by omega)))
    (h.fo_pack hd' (by omega) (by omega) hh (by omega))

end A211384Rounding
#print axioms A211384Rounding.fee_pos_of_bounds
#print axioms A211384Rounding.Prior.layout_list
#print axioms A211384Rounding.Prior.layout_insert
