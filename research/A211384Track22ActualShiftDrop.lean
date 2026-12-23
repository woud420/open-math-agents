import A211384Track22ActualShiftOdd

/-!
# Crossings at every sufficiently small complementary divisor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem short_delete (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ d) (hq : d < q)
    (he' : z=x*d) : Q p (q*x) < Q p z := by
  by_cases he : x=z
  · rw [he];exact h.loss
  have hz := h.base
  have hl := Nat.pos_of_mul_pos_right (by omega : 0 < x*d)
  have hh : d ≠ 1 := fun e => he (by rw [he',e,Nat.mul_one])
  have ht := Nat.exists_prime_and_dvd hh
  obtain ⟨r,hr,u,hu⟩ := ht
  have h₁ : r*(u*x)=z := by rw [he',hu];ac_rfl
  have h₂ := Nat.pos_of_mul_pos_left (by omega : 0 < r*(u*x))
  have h₃ := Nat.pos_of_mul_pos_right h₂
  have h₄ := Nat.le_mul_of_pos_right r h₃
  have hv := ho.imp_right fun h' (hk : r=2) => h' (by rw [hu,hk];exact Nat.dvd_mul_right ..)
  have hf := hw
  rw [← h₁] at hf h
  have hf' := hf.strict h (prime_iff.mpr hr) h₂ hv (by omega : r < q)
  rw [h₁] at h hf'
  have hx := (lt_index h.pair.right.large hl)
  have := h.pair.right.large
  have hp := h.pair.left.large
  have hg : u*(q*x) < q*z := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left ((lt_index hr.two_le h₂).trans_eq h₁) (by omega)
  have hi := h.before.scale h.pair.left (by omega : 1 < q*x) h₃
    (ho.imp_right fun h' hk => h' (by
      rw [hu]
      exact Nat.dvd_trans hk (Nat.dvd_mul_left ..)))
    (by rw [Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_left hg (by omega))
  rw [Nat.mul_left_comm] at hi
  exact hi.trans_lt hf'

theorem short_window (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ d) (hq : (p+2)*d ≤ q)
    (hd : z=x*d) :
    ∃ i, WindowHit p z (q*x) i := by
  have hp := h.pair.left.large
  have hz := h.base
  have hx := Nat.pos_of_mul_pos_left (by omega : 0 < x*d)
  have hh := short_delete h hw ho ((lt_index (show 1 < p+2 by omega) hx).trans_le hq) hd
  have he := Nat.le_of_dvd (by omega : 0 < z) (show x ∣ z from ⟨d,hd⟩)
  have hl := Nat.mul_le_mul_right x hq
  rw [Nat.mul_assoc (p+2),Nat.mul_comm d x,←hd] at hl
  have ht := Nat.mul_le_mul_left q he
  have hb : Prior (p*(q*x)) := by
    intro a b t hr hs hf
    apply h.before a b t hr hs
    rw [Nat.mul_assoc p q]
    exact hf.trans_le (Nat.mul_le_mul_left _ ht)
  rw [Nat.add_mul] at hl
  have hh' := Nat.mul_le_mul_right z hp
  obtain ⟨i,hi,g⟩ := exists_exit hz (by omega : z ≤ q*x) le_rfl hh
  have hj := g.bound hb h.pair.left hz le_rfl (by omega)
  have hk := shifted_cost (by omega : 0 < p) (by omega : 3 ≤ i)
    g.high (g.low _ le_rfl g.upto)
    (by split at hj <;> omega : p*z ≤ i) le_rfl
  refine ⟨i,hi,g.upto,hj,g,?_,hk⟩
  intro hs
  have := prime_step (prime_iff.mpr hs) (by omega)
  have := positive (show 0 < z by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.short_delete
#print axioms A211384Rounding.LastFall.short_window
