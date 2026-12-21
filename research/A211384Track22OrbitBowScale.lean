import A211384Track22OrbitBow

/-!
# Lower bounds on the normalized fall from a doubled intermediate product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_bow_scale (h : Prior n) (hk : 0 < k)
    (hy : 16*k ≤ y) (hs : y ≤ k*t) (hn : t*y ≤ n)
    (hg : ∀ i, y ≤ i → 2*i < t*y → c*a (4*k) < Q 2 i) :
    c*a y < Q t y := by
  have h₀ := Nat.mul_le_mul_right y hs
  rw [Nat.mul_assoc] at h₀
  have h₁ : Prior (t*y) := fun u v z hu hz hl => h u v z hu hz (Nat.lt_of_lt_of_le hl hn)
  have h₂ := h₁.orbit_inset_threshold hk hy hy h₀ hg
  have h₃ := term_mono (Nat.div_le_of_le_mul h₀)
  apply Nat.lt_of_mul_lt_mul_right (a:=a y)
  rw [Nat.mul_assoc,quot]
  exact Nat.lt_of_lt_of_le h₂ h₃

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_bow_scale
