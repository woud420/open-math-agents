import A211384Track22OrbitDirectNext

/-!
# Lifting the residue to an entire multiple of the earlier index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_upper (hd : d ∣ n) (hi : t*(j+1) ∣ n-1)
    (hn : 1 < n) (hj : 0 < j) (ht : 0 < t) (hs : a n=a (n-1)+1)
    (hk : 1 < k) (he : a d=k*a j+1) (hh : d < t*(j+1)) :
    a (t*(j+1)) ∣ (k-1)*Q (n/d) d+1 ↔
    a (t*(j+1))=k*(a j+1) := by
  have h₀ := quot (n/d) d
  rw [Nat.div_mul_cancel hd] at h₀
  have h₁ := Nat.pos_of_mul_pos_right (by
    rw [h₀];exact positive (by omega) : 0 < Q (n/d) d*a d)
  have h₂ : a (t*(j+1)) ∣ a d*Q (n/d) d-1 := by
    rw [Nat.mul_comm (a d),h₀,hs,Nat.add_sub_cancel]
    exact divides hi
  have h₃ := Nat.le_mul_of_pos_left (j+1) ht
  have h₄ := gap (Nat.le_of_lt hh)
  have h₅ := gap (by omega : j ≤ t*(j+1))
  rw [←orbit_direct_next (positive hj) hk (by omega : k*a j+1 < a (t*(j+1))),
    ←orbit_direct (by omega) (by omega) (by omega) he h₂ h₁ (positive hj)]
  have := Nat.mul_le_mul_right (Q (n/d) d) (by omega : 1 ≤ k)
  rw [Nat.sub_mul,show k*Q (n/d) d-1*Q (n/d) d+1=k*Q (n/d) d+1-1*Q (n/d) d by omega]

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_upper
