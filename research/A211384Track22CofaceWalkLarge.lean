import A211384Track22CofaceWalkFactor
import A211384Track22OriginForce

/-!
# A common orientation for all applicable divisors and exponents
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def WalkLarge (p q z : Nat) :=
  ∀ r i, 1<r → r∣z → 2*(2+i)≤p → 4*((2+i)*(2+i))*r≤q →
    a (z-1)^(i+1)<6^(i+1)*cofaceFree q z (z/r)

theorem Peak.walk_large (h : Peak p q z) (hz : 3≤z)
    (hd : Q p z*a (z-1)<6*Q p (z-1)) : WalkLarge p q z := by
  intro r i hr ht hp hq
  obtain ⟨x,rfl⟩ := ht
  rw [Nat.mul_div_cancel_left _ (by omega : 0<r)]
  exact h.walk_factor hr (Nat.pos_of_mul_pos_left (by omega : 0<r*x)) hz hp hq hd

theorem Peak.walk_either (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    WalkLarge p q z ∨ WalkLarge q p z := by
  rcases h.drop_high hz hs hf hh with hd|hd
  · exact .inl (h.walk_large (by omega) hd)
  exact .inr (h.symm.walk_large (by omega) hd)

end A211384Rounding
#print axioms A211384Rounding.Peak.walk_large
#print axioms A211384Rounding.Peak.walk_either
