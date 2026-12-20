import A211384Track22FiniteSpanProjectBound

/-!
# A set of odd-divisor points larger than every prime deletion group is impossible
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i z b : Nat} {l : Finset Nat}

def SpanSheet (z : Nat) (l : Finset Nat) :=
  (∀ i,i∈l ↔ Removed 2 z i) ∧ (∀ i∈l, 6≤ i ∧ 2*i≤z-1)

theorem SpanSheet.price (h : SpanSheet z l) (hz : 27≤z) (hw : SpanWidth l k)
    (he : a (2*z)=modulus (2*z)) :
    Q 2 z*7^k≤a (z-1)^k := by
  have hi : Q 2 z∣∏ i∈l, Q 2 i := by
    apply Classical.byContradiction
    intro hn
    rw [reset_quotient he] at hn
    obtain ⟨r,i,hr,hp,hi,hg⟩ := factor_missing twoPrime (by omega : 0<z) hn
    exact hg (Nat.dvd_trans (residual_dvd ..) (Finset.dvd_prod_of_mem (Q 2)
      ((h.1 i).mpr ⟨r,hr,hp,hi⟩)))
  have hh : 0<∏ i∈l,Q 2 i := Finset.prod_pos (by
    intro i hi
    have := (h.2 i hi).1
    exact q_pos (by decide) (by omega))
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_dvd hh hi)
    (Nat.pow_le_pow_left (by decide : 7≤a 6) _)) (hw.bound (by decide : 0<6) h.2 (by omega))

theorem SpanDrop.room (h : SpanDrop q z (a (z-1))) (hl : SpanSheet z l)
    (he : a (2*z)=modulus (2*z))
    (hw : SpanWidth l k) (hk : 0<k)
    (hi : a (z-1)^m≤6^m*Q 2 z) : m<k := by
  have hz := h.2.1
  have h₀ := hl.price hz hw he
  have hy : 7≤a (z-1) := by have := above (by omega : 1<z-1);omega
  have hc : 0<Q 2 z := q_pos (by decide) (by omega)
  by_contra! hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.pow_add,Nat.pow_add] at hi
  have h₁ := Nat.le_trans (Nat.mul_le_mul_right _ h₀) hi
  have h₂ := Nat.pow_le_pow_left (by omega : 6≤a (z-1)) j
  have h₃ := Nat.mul_le_mul_left (Q 2 z) (Nat.mul_le_mul_left (6^k) h₂)
  rw [Nat.mul_comm _ (Q ..)] at h₁
  rw [← Nat.mul_assoc _ _ (a (z-1)^j)] at h₃
  have h₄ := Nat.le_of_mul_le_mul_right (Nat.le_trans h₁ h₃) (Nat.pow_pos (by omega : 0<a (z-1)))
  exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left h₄ hc)
    (Nat.pow_lt_pow_left (by decide : 6<7) (by omega : k≠0))

theorem SpanDrop.points (h : SpanDrop q z (a (z-1))) (hl : SpanSheet z l)
    (he : a (2*z)=modulus (2*z))
    (hw : SpanWidth l k) (hk : 0<k)
    {e : Finset Nat} (ha : e.Nonempty)
    (hp : ∀ i∈e, SpanPoint z i)
    (hb : ∀ i∈e, ∀ j∈e, i<2*j) : e.card≤k := by
  let m := e.min' ha
  have hm : m∈e := e.min'_mem _
  have hh : ∀ i∈e.erase m, SpanPoint z i ∧ m< i ∧ i≤2*m := by
    intro i hi
    obtain ⟨hi',hi⟩ := Finset.mem_erase.mp hi
    have h₀ : m≤ i := Finset.min'_le e _ hi
    exact ⟨hp i hi,by omega,(hb _ hi _ hm).le⟩
  have := h.room hl he hw hk (h.fan_low (hp _ hm) hh)
  rw [← Finset.card_erase_add_one hm]
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanSheet.price
#print axioms A211384Rounding.SpanDrop.room
#print axioms A211384Rounding.SpanDrop.points
