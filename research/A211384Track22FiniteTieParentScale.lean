import A211384Track22FiniteTieParentEven

/-!
# Removing cube root rounding from the uniform contraction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f : Nat → Nat}

theorem tie_parent_scale (hf : ∀ r∈tieCostList z, (f r)^3*r^4≤y)
    (h : b^3≥y*t^3) :
    1000*((tieCostList z).map f).sum*t≤987*b := by
  have ht := tie_parent_sum (z:=z) (f:=fun r=>f r*t) (y:=b) (by
    intro r hr
    rw [Nat.mul_pow,Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (hf _ hr)) h)
  rw [Nat.mul_assoc]
  have he : ((tieCostList z).map f).sum*t=
      ((tieCostList z).map fun r=>f r*t).sum := by
    generalize tieCostList z=l
    induction l with
    | nil => simp
    | cons r l ih => simp only [List.map_cons,List.sum_cons,Nat.add_mul,ih]
  rw [he]
  exact ht

theorem tie_parent_contraction (hf : ∀ r∈tieCostList z, (f r)^3*r^4≤y) :
    (1000*((tieCostList z).map f).sum)^3≤987^3*y := by
  let u := 1000*((tieCostList z).map f).sum
  by_contra! hh
  have h₁ : 987^3*y+1≤u^3 := hh
  let m := 7*(987^3*y)+1
  have hm : 0<m := by unfold m;omega
  have h₂ : (u*m)^3≥y*(987*(m+1))^3 := by
    rw [Nat.mul_pow u,Nat.mul_pow 987]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ h₁)
    have hv : (m+1)^3≤m^3+7*m^2 := by
      have ha := Nat.mul_le_mul_left m hm
      nlinarith
    rw [←Nat.mul_assoc,Nat.mul_comm y]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hv)
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_left_comm _ 7,
      ←Nat.mul_assoc 7]
    apply Nat.add_le_add_left
    rw [show m^3=m*m^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hh' := tie_parent_scale hf h₂
  change u*(987*(m+1))≤987*(u*m) at hh'
  have hu : 0<u := Nat.pos_of_ne_zero (fun he=>by rw [he] at h₁;simp at h₁)
  nlinarith

end A211384Rounding
#print axioms A211384Rounding.tie_parent_scale
#print axioms A211384Rounding.tie_parent_contraction
