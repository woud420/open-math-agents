import A211384Track22RecoverDownTwo

/-!
# An interval inequality using the minimum doubling quotient at semiprime drops
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem pairedDown_iff : i ∈ pairedDown p u v ↔ i ∈ otherFalls p u v ∧ TwoPrimes i := by
  classical
  rw [pairedDown,mem_filter]

theorem tripleDown_iff : i ∈ tripleDown p u v ↔ i ∈ otherFalls p u v ∧ ShiftTriple i := by
  classical
  rw [tripleDown,mem_filter]

theorem FirstTie.down_range (h : FirstTie n z x y)
    (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n) (ht : v ≤ 3*u) (hl : u ≤ v)
    (hc : 0 < c) (hk : (tripleDown p u v).card ≤ k)
    (hh : ∀ i ∈ tripleDown p u v, Q p (i-1) ≤ c*Q p i)
    (hb : ∀ i ∈ pairedDown p u v, 16*(pairedDown p u v).card ≤ Q 2 (i/2)) :
    Q p u ≤ (2*c)^k*(2*Q p v) := by
  apply piece_bound hc hl _ _ hk
  · intro i hi
    obtain ⟨ha,hb',_⟩ := downSet_mem.mp (otherFalls_iff.mp (tripleDown_iff.mp hi).1).1
    exact ⟨ha,hb',hh i hi⟩
  intro i j hi hij hj hs
  have hd (t) (hm : t ∈ otherFalls p i j) :
      TwoPrimes t ∧ t ∈ pairedDown p u v := by
    obtain ⟨he,ha⟩ := otherFalls_iff.mp hm
    obtain ⟨hx,hy,hg⟩ := downSet_mem.mp he
    have ht' : t ∈ otherFalls p u v := otherFalls_iff.mpr
      ⟨downSet_mem.mpr ⟨by omega,by omega,hg⟩,ha⟩
    have hk' := (pair_or_triple (by omega : 1 < t) ha).resolve_right (fun h' => by
      have := hs t (tripleDown_iff.mpr ⟨ht',h'⟩)
      omega)
    exact ⟨hk',pairedDown_iff.mpr ⟨ht',hk'⟩⟩
  have ht' : otherFalls p i j ⊆ pairedDown p u v := fun t hh' => (hd t hh').2
  apply h.down_two hp (by omega : 8838 ≤ i) (by omega : j < n)
    (by omega) hij (fun t hm => (hd t hm).1)
  intro t hm
  have := hb t (ht' hm)
  have := card_le_card ht'
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.pairedDown_iff
#print axioms A211384Rounding.LastFall.tripleDown_iff
#print axioms A211384Rounding.LastFall.FirstTie.down_range
