import A211384Track22OrbitBowScale

/-!
# An explicit comparison for all nearby products, regardless of their width
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_bow_half (h : Prior (p*p)) (hp : 96 ≤ p)
    (hi : i < j) (hj : 3*j ≤ p) :
    2*a (p+j) < Q (p-j) (p+j) ∧
    Q (p-j) (p+j)+2*(a (p+j)-a (p+i)) < Q (p-i) (p+i) := by
  have h₀ := orbit_bow_order hi (by omega : j ≤ p)
  have h₁ := orbit_bow_id (by omega : j ≤ p)
  have h₂ := h.orbit_bow_scale (by decide : 0 < 2) (by omega : 16*2 ≤ p+j)
    (by omega : p+j ≤ 2*(p-j)) (by omega) (c:=2) (by
      intro k hk ht
      rw [show a (4*2)=18 by decide]
      have := h.pack_thirtySeven (by omega : 96 ≤ k) (by omega)
      omega)
  exact ⟨h₂,orbit_bow_gain (by omega) h₀ (Nat.le_of_lt h₂)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_bow_half
