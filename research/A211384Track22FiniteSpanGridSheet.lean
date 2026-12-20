import A211384Track22FiniteSpanGridTail

/-!
# Dyadic estimates with residual cost from larger primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l : Finset Nat}

structure SpanGrid (z B m : Nat) (l : Finset Nat) : Prop where
  floor : 6≤m
  low : 3*m≤z
  bound : ∀ i∈l, m≤ i ∧ 2*i≤z-1
  small : ∀ i∈l, ∃ p, Factor z p ∧ 2<p ∧ p≤B ∧ z=p*i
  paid : Q 2 z*7≤(∏ i∈l, Q 2 i)*a m

theorem SpanGrid.removed (h : SpanGrid z B m l) {i : Nat} (hi : i∈l) :
    Removed 2 z i := by
  obtain ⟨p,fp,hp,_,he⟩ := h.small _ hi
  exact ⟨p,fp.prime,by omega,he⟩

theorem SpanGrid.limit (h : SpanGrid z B m l) {i : Nat} (hi : i∈l) (he : z=p*i) :
    p≤B := by
  obtain ⟨r,_,_,hr,hh⟩ := h.small _ hi
  have hi' := (h.bound _ hi).1
  have h₀ := h.floor
  rwa [Nat.mul_right_cancel (by omega : 0< i) (he.symm.trans hh)]

theorem SpanGrid.price (h : SpanGrid z B m l) (hw : SpanWidth l k) (hk : 0<k) :
    Q 2 z*7^k≤a (z-1)^k := by
  have h₁ := h.floor
  have h₂ := h.low
  have h₃ := Nat.le_trans (by decide : 7≤a 6) (term_mono h₁)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  apply Nat.le_trans _ (hw.bound (by omega : 0<m) h.bound (by omega))
  rw [Nat.pow_succ',Nat.pow_succ',←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul h.paid (Nat.pow_le_pow_left h₃ k)

theorem span_grid_fee_eq {L : List Nat} (ho : L.Pairwise (· > ·)) :
    fee 2 L=∏ i∈L.toFinset,Q 2 i := by
  induction L with
  | nil => simp [fee]
  | cons i l ih =>
    obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp ho
    have hh : i∉l.toFinset := by
      intro hi
      exact Nat.lt_irrefl _ (h₀ i (List.mem_toFinset.mp hi))
    rw [fee_cons,List.toFinset_cons,Finset.prod_insert hh,ih h₁]

end A211384Rounding
#print axioms A211384Rounding.SpanGrid.price
#print axioms A211384Rounding.span_grid_fee_eq
