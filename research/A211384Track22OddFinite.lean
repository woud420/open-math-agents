import A211384Track22WeakFinite

/-!
# A finite bound at every fixed base for first decreases with two odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem TripleGrowth.odd_finite (hg : TripleGrowth) (k : Nat) :
    ∃ w, ∀ p q z, Prior (p*q*z) → 3≤p → p≤q → 1<z → z≤k →
      Q p (q*z)≤Q p z → p*q*z<w := by
  obtain ⟨t,ht⟩ := hg (a (32*k))
  refine ⟨t*t,?_⟩
  intro p q z h hp hq hz hk hd
  have hh : q*z<t := by
    apply Nat.lt_of_not_ge
    intro he
    by_cases hs : 32≤p
    · obtain ⟨u,hu,_,hv⟩ := h.compress hs (by omega) hz hd
      have h₁ := Nat.le_trans hv (Nat.le_trans (bounded_transfer (by omega) hk)
        (term_mono (Nat.mul_le_mul_right k (by decide : 16≤32))))
      exact Nat.not_le_of_lt (ht u (by omega)) h₁
    have hi := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
    have hu := term_mono (Nat.mul_le_mul_right (q*z) hp)
    rw [←quot 3 (q*z),←quot p (q*z)] at hu
    have hv := Nat.le_of_mul_le_mul_right hu (positive hi)
    have h₁ := Nat.le_trans (Nat.le_trans hv hd) (Nat.le_trans
      (bounded_transfer (by omega) hk) (term_mono (Nat.mul_le_mul_right k (by omega : p≤32))))
    exact Nat.not_le_of_lt (ht _ he) h₁
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  rw [Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : p≤t))
    (Nat.mul_lt_mul_of_pos_left hh (by omega))

theorem TripleGrowth.peak_finite (hg : TripleGrowth) (k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → z≤k → w≤p*q*z →
      p=2 ∧ Q 2 (q*z)<Q 2 z ∧ Q 2 z≤a (2*k) := by
  obtain ⟨t,ht⟩ := hg.odd_finite k
  refine ⟨t,?_⟩
  intro p q z h hq hz hl
  have hh := h.base
  have hp := h.pair.left.large
  have he : p=2 := by
    by_cases he : p=2
    · exact he
    have := ht p q z h.before (by omega) hq hh hz (Nat.le_of_lt h.loss)
    omega
  subst p
  exact ⟨rfl,h.loss,bounded_transfer (by omega) hz⟩

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.odd_finite
#print axioms A211384Rounding.TripleGrowth.peak_finite
