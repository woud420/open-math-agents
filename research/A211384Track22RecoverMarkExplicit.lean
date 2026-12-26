import A211384Track22RecoverMarkResult

/-!
# Forcing simultaneous recoveries at two indices with three prime factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem mark_factors (hp : p ≡ 2194 [MOD 3465]) :
    ShiftTriple (markS p) ∧ ShiftTriple (markT p) := by
  change p % 3465 = 2194 % 3465 at hp
  unfold markS markT
  constructor
  · exact ⟨3,5,((4*p-1)/3)/15,prime_iff.mpr (by decide),prime_iff.mpr (by decide),
      by decide,by omega,by omega⟩
  · exact ⟨7,11,((2*p+1)/3)/77,prime_iff.mpr (by decide),prime_iff.mpr (by decide),
      by decide,by omega,by omega⟩

theorem mark_explicit {C : ℕ} (hC : 0 < C) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q → Q 2 z ≤ C*z →
      ∃ T ⊆ apBand 3465 2194 z, z < 120*Nat.totient 3465*#T*(Nat.log 2 z+1) ∧
        ∀ p ∈ T, MarkPair n z (markS p) (markT p) ∧
          ShiftTriple (markS p) ∧ ShiftTriple (markT p) := by
  filter_upwards [mark_positive (by decide : 0 < 3465) (by decide)
    (by decide : 2194%9=7) (by decide) hC] with z hz
  intro n q h hu
  obtain ⟨T,ht,hs,hh⟩ := hz n q h hu
  refine ⟨T,ht,hs,fun p hp => ⟨hh p hp,mark_factors ?_⟩⟩
  exact (ap_position (le_trans (by decide) h.high) (ht hp)).2.2.2

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mark_factors
#print axioms A211384Rounding.LastFall.mark_explicit
