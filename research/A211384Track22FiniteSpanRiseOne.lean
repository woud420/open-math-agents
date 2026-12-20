import A211384Track22FiniteSpanRise

/-!
# Charging a deletion according to the relative size of its prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_rise_before (hx : 26≤x) (ha : a (x-1)^2<4*a x)
    (hd : 3≤d) (hu : p*d<x) :
    Q p d*a x ≤ a (1*x)*spanRise x^1 := by
  have he := (span_rise_high hx ha).1
  have ht := above (by omega : 1<d)
  have hl := term_mono (by omega : p*d≤x-1)
  have hh : Q p d ≤ spanRise x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
    rw [quot,Nat.mul_comm (spanRise x)]
    exact Nat.le_trans (by omega) (Nat.mul_le_mul_right _ (by omega : 4≤a d))
  rw [Nat.one_mul,Nat.pow_one,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hh

theorem span_rise_after (hx : 26≤x) (ha : a (x-1)^2<4*a x)
    (hd : 3≤d) (hu : p*d≤c*x) :
    Q p d*a x ≤ a (c*x)*spanRise x^2 := by
  have he := (span_rise_high hx ha).2
  have ht := above (by omega : 1<d)
  have hl := term_mono hu
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt he))
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _
    (by omega : 4≤a d)) (by rwa [quot]))

theorem Prior.span_rise_list (h : Prior n) {l : List Nat} (hx : 26≤x)
    (c b : Nat → Nat) (hn : (l.map c).prod*x<n)
    (hc : ∀ d ∈ l, 0<c d ∧ ¬2∣c d)
    (he : ∀ d ∈ l, Q p d*a x ≤ a (c d*x)*spanRise x^(b d)) :
    fee p l*a x ≤ a ((l.map c).prod*x)*spanRise x^(l.map b).sum := by
  induction l with
  | nil => rw [fee_nil,List.map_nil,List.map_nil,List.sum_nil,List.prod_nil,
      Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.one_mul]
  | cons d l ih =>
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp hc
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp he
    have hu : 0<(l.map c).prod := by
      exact List.prod_pos (by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
        exact (hl _ hj).1)
    rw [List.map_cons,List.prod_cons,Nat.mul_assoc] at hn
    have h₃ := h.product hd.1 hu (by omega : 1<x) (.inl hd.2) hn
    have h₄ := ih (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hd.1) hn) hl h₂
    rw [fee_cons,List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,
      Nat.pow_add,Nat.mul_assoc (c d)]
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul h₁ h₄) ?_)
    rw [Nat.mul_mul_mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h₃) (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.span_rise_before
#print axioms A211384Rounding.span_rise_after
#print axioms A211384Rounding.Prior.span_rise_list
