import A211384Track22ActualScale

/-!
# The final block and its surviving multiples
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem last_block (h : Peak p q z) (hl : Q p (q*z) < c) (hr : c ≤ Q p z) :
    ∃ i, z < i ∧ Exit p (q*z) c i ∧
      (p ≠ 2 → (q-1)*z < i) ∧ (p = 2 → (q-2)*z < i) := by
  have hz := h.base
  have hq := h.pair.right.large
  have hb := h.before
  rw [Nat.mul_assoc] at hb
  obtain ⟨i,hi,g⟩ := exists_exit hz (lt_index hq (by omega)).le hr hl
  refine ⟨i,hi,g,?_,?_⟩
  · intro hn
    exact g.barrier hb h.pair.left hz (by omega) (.inl hn) hr
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  intro he
  have ho := h.pair.odd.resolve_left (by omega)
  have hf := ((prime_iff.mp h.pair.right).eq_two_or_odd).resolve_left ho
  exact g.barrier hb h.pair.left hz (by omega) (.inr (by omega)) hr
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

theorem Exit.bound (h : Exit p y c i) (hb : Prior (p*y)) (hp : IsPrime p)
    (hx : 1 < x) (hv : c ≤ Q p x) (hy : 3*x ≤ y) :
    y < i + (if p=2 then 2 else 1)*x := by
  have h₁ := Nat.div_add_mod (y-1) x
  have h₂ := Nat.mod_lt (y-1) (show 0 < x by omega)
  let u := (y-1)/x
  have h₃ : x*u + (y-1)%x = y-1 := h₁
  rw [Nat.mul_comm x] at h₃
  have hu : 2 ≤ u := (Nat.le_div_iff_mul_le (by omega : 0 < x)).mpr (by omega)
  by_cases he : p=2
  · rw [if_pos he]
    by_cases ho : 2∣u
    · have hr : (u-1)*x = u*x-x := by rw [Nat.sub_mul,Nat.one_mul]
      have := h.barrier hb hp hx (show 0 < u-1 by omega) (.inr (by omega)) hv (by omega)
      omega
    have := h.barrier hb hp hx (show 0 < u by omega) (.inr ho) hv (by omega)
    omega
  rw [if_neg he]
  have := h.barrier hb hp hx (show 0 < u by omega) (.inl he) hv (by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.last_block
#print axioms A211384Rounding.LastFall.Exit.bound
