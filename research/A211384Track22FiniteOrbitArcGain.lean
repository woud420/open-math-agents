import A211384Track22FiniteOrbitArcExplicit
import A211384Track22OrbitArcWindow

/-!
# Uniform loss measured against the entire change in the underlying terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_gain (c m : Nat) (hm : 0 < m) :
    ∃ w, ∀ p x y s t, w ≤ p → Prior (p*p) → OrbitBand (p*(p-1)) (p*p) (a p) →
      p ≤ x → x < y → y ≤ m*(p-1) → p*(p-1) ≤ s*x → p*(p-1) ≤ t*y → t*y < p*p →
      Q t y+c*(a y-a x) < Q s x := by
  obtain ⟨u,hu⟩ := orbit_inset_products (c+1) (m*m) (Nat.mul_pos hm hm)
  refine ⟨u+16*(m*m)+3, ?_⟩
  intro p x y s t hw h hb hx hxy hy hl ht hr
  have h₀ := Nat.mul_le_mul hy hy
  rw [Nat.mul_mul_mul_comm] at h₀
  have h₁ := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le p 1)
  have h₂ := hu (p*p) y y h (by omega) (by omega) (Nat.le_trans h₀ (Nat.mul_le_mul_left _ h₁))
  have h₃ : y*y/(m*m) ≤ p*(p-1) :=
    Nat.le_trans (Nat.div_le_of_le_mul h₀) (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
  apply hb.arc_gain hxy hl hr (term_mono hx)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < y))
  rw [quot,Nat.mul_assoc]
  exact Nat.le_trans h₂.le (term_mono (Nat.le_trans h₃ ht))

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_gain
