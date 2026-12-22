import A211384Track22ActualDirect

/-!
# Bounding the two inner multiples between exact endpoint products
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem inner_range (hd : u+d=x)
    (hs : j*d < u)
    (h₁ : u*x < (u+j)*y) (h₂ : (u+j)*y < u*z) (h₃ : u*z < (u+j)*x) :
    ∃ i k, z=x+i ∧ y+k=x ∧ 0 < i ∧ i ≤ j ∧ 0 < k ∧ k ≤ j := by
  have hi := Nat.lt_of_mul_lt_mul_left (h₁.trans h₂)
  have hk := Nat.lt_of_mul_lt_mul_left (h₂.trans h₃)
  have hv : z < x+(j+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=u)
    apply h₃.trans
    rw [Nat.add_mul,Nat.mul_add u _ (_+1),Nat.mul_add u j,Nat.mul_one]
    apply Nat.add_lt_add_left
    rw [←hd,Nat.mul_add,Nat.mul_comm j u]
    omega
  have hw : x ≤ y+j := by
    have h₅ : x ≤ u+j+d := by omega
    by_contra! he
    have h₆ := Nat.mul_le_mul_left (u+j) (show y+(j+1) ≤ x by omega)
    rw [Nat.mul_add,Nat.add_mul _ _ x,Nat.mul_add (u+j) j,Nat.mul_one] at h₆
    have h₇ : j*x < (u+j)*j+(u+j) := by
      rw [←hd,Nat.mul_add,Nat.add_mul u j j,Nat.mul_comm j u];omega
    omega
  exact ⟨z-x,x-y,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem opposite_criterion (hx : 1 < x) (hd : u+d=x)
    (h₁ : 1 < d) (hk : k ≤ x) (hs : 0 < k) (hh : (d-1)*(k-1) < x-1)
    (hy : x-1 ∣ u*(x-k)) : k = 1 := by
  have hz : (x-1)*(x-1) + (d-1)*(k-1) =
      u*(x-k)+(x-1)*((d-1)+(k-1)) := by
    have he : x-1=u+(d-1) := by omega
    have hv : x-1=(x-k)+(k-1) := by omega
    nlinarith [congrArg (fun m => m*(x-1)) he,congrArg (fun m => m*u) hv]
  have he : x-1 ∣ (d-1)*(k-1) := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right (x-1) (x-1))).mpr
    rw [hz]
    exact Nat.dvd_add hy (Nat.dvd_mul_right ..)
  by_contra! hi
  exact hh.not_ge (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) he)

theorem both_one (hd : u+d=x) (ht : j < d) (hh : 0 < j)
    (ho : (u+j)*(x-1) < u*(x+1)) : j=1 := by
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_add,Nat.mul_one,Nat.add_mul] at ho
  by_contra! he
  have := Nat.mul_le_mul_right x (show 2 ≤ j by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.inner_range
#print axioms A211384Rounding.LastFall.opposite_criterion
#print axioms A211384Rounding.LastFall.both_one
