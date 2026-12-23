import A211384Track22ActualShiftPair

/-!
# Explicit restrictions at every final binary and ternary threshold crossing
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem shift_last_explicit_two (h : Peak 2 q z) (hq : 31 ≤ q) (hz : 420000 ≤ q*z)
    (hd : Q 2 (q*z) < c) (hc : c ≤ Q 2 z) :
    ∃ i, (q-2)*z < i ∧ Exit 2 (q*z) c i ∧ a (5*i/12) < a i-a (i-1) ∧
      ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r*s=i → r=2 ∨ r=3 := by
  obtain ⟨i,hi,g,_,hb⟩ := last_block h hd hc
  have hs := hb rfl
  have ht := g.upto
  let u := 2*((q-4)/4)+1
  have hu : 0 < u ∧ ¬2 ∣ u ∧ 2*u ≤ q-2 ∧ 5*q ≤ 12*u := by unfold u;omega
  have hh := Nat.mul_le_mul_right z hu.2.2.1
  rw [Nat.mul_assoc] at hh
  have hv := Nat.mul_le_mul_right z hu.2.2.2
  rw [Nat.mul_assoc,Nat.mul_assoc] at hv
  have hj := g.shift_cost h.pair.left h.base h.before hc (by have := h.base;omega)
    hu.1 (.inr hu.2.1) (hh.trans hs.le)
  have ht' : 5*i/12 ≤ u*z := by omega
  refine ⟨i,hs,g,(term_mono ht').trans_lt hj.1,?_⟩
  intro r s h₁ h₂ hl hk
  have hz' := Nat.mul_le_mul_right z (show 29*q ≤ 31*(q-2) by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at hz'
  have hm : 625 ≤ s := by
    by_contra! hh'
    have hy := Nat.mul_lt_mul_of_lt_of_lt (hl.trans_lt hh') hh'
    omega
  by_contra! h'
  have hx := h₁.two_le
  have : r ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ h₁)
  have hn := lt_index (by decide : 1 < 2) (by omega : 0 < q*z)
  rw [←Nat.mul_assoc] at hn
  have hg := shift_grid_two h.before hm (by omega : 5 ≤ r)
    (by omega : 5*i ≤ 12*(u*z)) hk (by omega)
  have ha := semi_mod (prime_iff.mpr h₁) (prime_iff.mpr h₂)
  rw [hk] at ha
  exact hj.2.not_ge (ha.trans hg.le)

theorem shift_last_explicit_three (h : Peak 3 q z) (hq : 31 ≤ q) (hz : 420000 ≤ q*z)
    (hd : Q 3 (q*z) < c) (hc : c ≤ Q 3 z) :
    ∃ i, (q-1)*z < i ∧ Exit 3 (q*z) c i ∧ a (3*i/10) < a i-a (i-1) ∧
      ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r*s=i → r=2 ∨ r=3 ∨ r=5 := by
  obtain ⟨i,hi,g,hb,_⟩ := last_block h hd hc
  have hs := hb (by decide)
  have ht := g.upto
  let u := (q-1)/3
  have hu : 0 < u ∧ 3*u ≤ q-1 ∧ 3*q ≤ 10*u := by unfold u;omega
  have hh := Nat.mul_le_mul_right z hu.2.1
  rw [Nat.mul_assoc] at hh
  have hv := Nat.mul_le_mul_right z hu.2.2
  rw [Nat.mul_assoc,Nat.mul_assoc] at hv
  have hj := g.shift_cost h.pair.left h.base h.before hc (by have := h.base;omega)
    hu.1 (.inl (by decide)) (hh.trans hs.le)
  have ht' : 3*i/10 ≤ u*z := by omega
  refine ⟨i,hs,g,(term_mono ht').trans_lt hj.1,?_⟩
  intro r s h₁ h₂ hl hk
  have hz' := Nat.mul_le_mul_right z (show 29*q ≤ 31*(q-1) by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc] at hz'
  have hm : 525 ≤ s := by
    by_contra! hh'
    have hy := Nat.mul_lt_mul_of_lt_of_lt (hl.trans_lt hh') hh'
    omega
  by_contra! h'
  have hx := h₁.two_le
  have : r ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ h₁)
  have : r ≠ 6 := fun he => (by decide : ¬Nat.Prime 6) (he ▸ h₁)
  have hn := lt_index (by decide : 1 < 3) (by omega : 0 < q*z)
  rw [←Nat.mul_assoc] at hn
  have hg := shift_grid_three h.before hm (by omega : 7 ≤ r)
    (by omega : 3*i ≤ 10*(u*z)) hk (by omega)
  have ha := semi_mod (prime_iff.mpr h₁) (prime_iff.mpr h₂)
  rw [hk] at ha
  exact hj.2.not_ge (ha.trans hg.le)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shift_last_explicit_two
#print axioms A211384Rounding.LastFall.shift_last_explicit_three
