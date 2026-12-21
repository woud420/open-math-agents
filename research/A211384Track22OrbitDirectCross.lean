import A211384Track22OrbitDirectUpper

/-!
# One strengthened residue either descends or forces a strict quotient fall
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_cross (hd : d ∣ n) (hi : t*(j+1) ∣ n-1)
    (hn : 1 < n) (hj : 2 ≤ j) (ht : 0 < t) (hs : a n=a (n-1)+1)
    (hk : 1 < k) (he : a d=k*a j+1) (hh : d < t*(j+1))
    (hr : a (t*(j+1)) ∣ (k-1)*Q (n/d) d+1) :
    (a (j+1)=a j+1 ∧ Q t (j+1)=k) ∨
    (Q t (j+1) < k ∧ a j+k ≤ (k-1)*modulus (j+1) ∧
      (k-Q t (j+1))*a (j+1)=k*(a (j+1)-a j-1)) := by
  have h₀ := (orbit_direct_upper hd hi hn (by omega) ht hs hk he hh).mp hr
  rw [←quot] at h₀
  have hg := increases j
  have h₁ := Nat.mul_le_mul_left k (by omega : a j+1 ≤ a (j+1))
  rw [←h₀] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (positive (by omega))
  by_cases hu : Q t (j+1)=k
  · rw [hu] at h₀
    exact .inl ⟨Nat.eq_of_mul_eq_mul_left (by omega) h₀,hu⟩
  right
  have h₃ := Nat.mul_le_mul_right (a (j+1)) (by omega : Q t (j+1) < k)
  rw [Nat.succ_mul,h₀,Nat.mul_succ] at h₃
  have hv := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at hv
  have h₄ := Nat.mul_le_mul_left (k-1) (show a (j+1)-a j ≤ modulus (j+1) by omega)
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub] at h₄
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.sub_mul,h₀,Nat.mul_succ,Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.sub_sub]

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_cross
