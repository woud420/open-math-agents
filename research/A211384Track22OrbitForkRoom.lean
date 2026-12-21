import A211384Track22OrbitForkWindow

/-!
# Using the rounded size of the current interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_fork_room (hz : 27≤z) (_hd : 0<d) (he : z=d*y)
    (hg : 300*d≤q) :
    300≤q*y/(z-1) ∧ q*y<(q*y/(z-1)+1)*(z-1) ∧ q*y/(z-1)*(z-1)≤q*y := by
  have h₀ := Nat.mul_le_mul_right y hg
  rw [Nat.mul_assoc,←he] at h₀
  have h₁ := Nat.lt_mul_div_succ (q*y) (by omega : 0<z-1)
  rw [Nat.mul_comm (z-1)] at h₁
  exact ⟨(Nat.le_div_iff_mul_le (by omega : 0<z-1)).mpr
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) h₀),h₁,by rw [Nat.mul_comm _ (z-1)];exact Nat.mul_div_le ..⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_room
