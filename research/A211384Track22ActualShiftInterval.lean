import A211384Track22ActualShiftCost

/-!
# All final crossings pay for an earlier index that grows with the larger prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem odd_coefficient {q : ℕ} (hq : 5 ≤ q) :
    ∃ u, 0 < u ∧ ¬2 ∣ u ∧ 2*u ≤ q-2 ∧ q ≤ 7*u := by
  refine ⟨2*((q-4)/4)+1,by omega,by omega,by omega,by omega⟩

theorem shifted_coefficient (hp : 2 ≤ p) (hl : p < q) (hq : 5 ≤ q) :
    ∃ u, 0 < u ∧ (p≠2 ∨ ¬2 ∣ u) ∧
      p*u ≤ (if p=2 then q-2 else q-1) ∧ q ≤ (if p=2 then 7 else 2*p)*u := by
  by_cases he : p=2
  · subst p
    obtain ⟨u,hu,ho,ht,hh⟩ := odd_coefficient hq
    exact ⟨u,hu,.inr ho,by simpa,by simpa⟩
  let u := (q-1)/p
  have ht : p*u ≤ q-1 := Nat.mul_div_le ..
  have hv : 1 ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hd := Nat.div_add_mod (q-1) p
  have hr := Nat.mod_lt (q-1) (show 0 < p by omega)
  have hs := Nat.le_mul_of_pos_right p hv
  change p*u+(q-1)%p=q-1 at hd
  rw [if_neg he,if_neg he]
  refine ⟨u,hv,.inl he,ht,?_⟩
  rw [Nat.mul_assoc]
  omega

def stretch (p : ℕ) := if p=2 then 7 else 2*p

theorem last_shift (h : Peak p q z) (hl : p < q) (hq : 5 ≤ q)
    (hd : Q p (q*z) < c) (hc : c ≤ Q p z) :
    ∃ i, z < i ∧ Exit p (q*z) c i ∧
      (q-2)*z < i ∧ a (i/stretch p) < a i-a (i-1) ∧
      a (i/stretch p) < modulus i := by
  obtain ⟨i,hi,g,ht,hh⟩ := last_block h hd hc
  obtain ⟨u,hu,ho,hp,hv⟩ := shifted_coefficient h.pair.left.large hl hq
  have hz := h.base
  have hi' := g.upto
  have hg : (if p=2 then q-2 else q-1)*z < i := by split <;> first | apply hh ‹_› | apply ht ‹_›
  have hj := Nat.mul_le_mul_right z hp
  rw [Nat.mul_assoc] at hj
  have hk := g.shift_cost h.pair.left hz h.before hc (by omega) hu ho (by omega)
  have hb : i ≤ stretch p * (u*z) := by
    rw [←Nat.mul_assoc]
    exact hi'.trans (Nat.mul_le_mul_right _ hv)
  have hr := term_mono (show i/stretch p ≤ u*z by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < stretch p by unfold stretch;have := h.pair.left.large;split <;> omega)
    exact (Nat.mul_div_le ..).trans hb)
  exact ⟨i,hi,g,(Nat.mul_le_mul_right _ (show q-2 ≤ if p=2 then q-2 else q-1 by
    split <;> omega)).trans_lt hg,hr.trans_lt hk.1,hr.trans_lt hk.2⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.odd_coefficient
#print axioms A211384Rounding.LastFall.shifted_coefficient
#print axioms A211384Rounding.LastFall.last_shift
