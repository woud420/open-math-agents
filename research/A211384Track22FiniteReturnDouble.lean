import A211384Track22FiniteReturnInterp

/-!
# At wide prime deletions the smaller ratio pays a reserve
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_double_coeff (hp : 5≤p) (hr : 2*p<r) (hrp : IsPrime r) (hz : 0<z) (he : r*(z/r)=z) :
    ∃ u, 0<u ∧ p*u<r ∧ z/(2*p-3)+1≤u*(z/r) := by
  let u := (r-1)/p
  have hu : 2≤u := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by omega)
  have hv : p*u≤r-1 := Nat.mul_div_le _ _
  have hw : r≤p*u+p := by
    have := Nat.div_add_mod (r-1) p
    have := Nat.mod_lt (r-1) (by omega : 0<p)
    unfold u;omega
  have hh : r≤(2*p-3)*u := by
    have := Nat.mul_le_mul_left (p-3) hu
    rw [show 2*p-3=p+(p-3) by omega,Nat.add_mul]
    by_cases hh : 6≤p
    · omega
    by_cases hh' : 3≤u
    · have := Nat.mul_le_mul_left (p-3) hh'
      omega
    have he' : u=2 := by omega
    rw [he'] at hw ⊢
    have hr15 : r≠15 := by intro he;subst r;have := hrp.factors 3 (by decide);omega
    omega
  by_cases hv' : r=(2*p-3)*u
  · have := hrp.factors (2*p-3) ⟨u,hv'⟩
    omega
  have hi := Nat.mul_lt_mul_of_pos_right (show r<(2*p-3)*u by omega)
    (Nat.pos_of_mul_pos_left (show 0<r*(z/r) by omega))
  rw [he,Nat.mul_assoc,Nat.mul_comm (2*p-3)] at hi
  exact ⟨u,by omega,by omega,(Nat.div_lt_iff_lt_mul (by omega : 0<2*p-3)).mpr hi⟩

end A211384Rounding
#print axioms A211384Rounding.return_double_coeff
