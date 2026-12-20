import A211384Track22FiniteTieSliceShiftSquare

/-!
# Paying the overlap of two arbitrary binary deletions by a product at a shared base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_pair_binary (h : Prior n) (hx : 0<x) (hi : Removed 2 x i)
    (hj : Removed 2 x j) (hl : j< i) (hw : 5*(2*x)≤6*w) (hn : w<n) :
    Q 2 i*(Q 2 j*a j)≤a w := by
  have ht := hi
  obtain ⟨r,hr,hr',he⟩ := hi
  obtain ⟨s,hs,hs',hf⟩ := hj
  have hr₁ := hr.large
  have hr₂ := span_remove_lt hx he hf hl
  have hs₁ := lane_small_prime hs (by omega)
  have hv := ht.divides_other hs hf (by omega) hx
  have hu := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<r*i)) hv
  have h₁ := Nat.mul_le_mul_right i (by omega : 3≤r)
  have h₂ := Nat.mul_le_mul_right j (by omega : 5≤s)
  let y := max j ((2*i+2)/3)
  have hy : 1<y ∧ j≤y ∧ y≤ i ∧ 2*i≤3*y ∧ 6*y≤w := by unfold y;omega
  have hh := h.product (by decide : 0<2) (by decide : 0<3) hy.1 (.inr (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (positive (by omega : 0< i))
  rw [quot,Nat.mul_left_comm,←Nat.mul_assoc,quot,Nat.mul_comm (a i)]
  exact Nat.le_trans (Nat.mul_le_mul (term_mono hy.2.2.2.1)
    (term_mono (by omega : 2*j≤2*y))) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..))
      (Nat.le_trans hh (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))))

theorem Prior.tie_pair_top (h : Prior n) (hp : IsPrime p) (hx : 0<x) (hi : Removed p x i)
    (hj : Removed p x j) (hl : j< i) (hw : 5*(p*x)≤6*w) (hn : w<n)
    (hh : p=2 ∨ p*(p*i)≤w) :
    Q p i*(Q p j*a j)≤a w := by
  by_cases he : p=2
  · subst p
    exact h.tie_pair_binary hx hi hj hl hw hn
  have ht := hp.large
  have hz := hh.resolve_left he
  have hj' := Nat.pos_of_dvd_of_pos hj.dvd hx
  have hf := h.scale hp (by omega : 1< i) (by omega : 0<p) (.inl he) (by omega)
  rw [quot]
  exact Nat.le_trans (Nat.mul_le_mul hf (term_mono (Nat.mul_le_mul_left p hl.le)))
    (by rw [quot];exact term_mono hz)

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_pair_binary
#print axioms A211384Rounding.Prior.tie_pair_top
