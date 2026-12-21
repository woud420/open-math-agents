import A211384Track22FiniteOrbitArcGain
import A211384Track22OrbitBowHalf

/-!
# Quantitative decay on either side of every hyperbola in a fixed range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_scale_limit (c k : Nat) (hk : 0 < k) :
    ∃ w, ∀ n y t, Prior n → w ≤ y → y ≤ k*t → t*y ≤ n → c*a y < Q t y := by
  obtain ⟨u,hu⟩ := doubling_bound (c*a (4*k))
  refine ⟨u+16*k, ?_⟩
  intro n y t h hw hy ht
  apply h.orbit_bow_scale hk (by omega) hy ht
  intro i hi hl
  apply Nat.lt_of_not_ge
  intro hm
  have := hu n i h (Nat.lt_of_lt_of_le hl ht) hm
  omega

theorem orbit_bow_limit (c k : Nat) (hk : 0 < k) :
    ∃ w, ∀ p i j, Prior (p*p) → w ≤ p → i < j → p+j ≤ k*(p-j) →
      c*a (p+j) < Q (p-j) (p+j) ∧
      Q (p-j) (p+j)+c*(a (p+j)-a (p+i)) < Q (p-i) (p+i) := by
  obtain ⟨u,hu⟩ := orbit_bow_scale_limit c k hk
  refine ⟨u,?_⟩
  intro p i j h hw hi hj
  have ht : j ≤ p := by
    by_contra! hf
    rw [Nat.sub_eq_zero_of_le hf.le,Nat.mul_zero] at hj
    omega
  have hh := orbit_bow_id ht
  have hs := hu (p*p) (p+j) (p-j) h (by omega) hj (by omega)
  exact ⟨hs,orbit_bow_gain (by omega) (orbit_bow_order hi ht) hs.le⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_scale_limit
#print axioms A211384Rounding.orbit_bow_limit
