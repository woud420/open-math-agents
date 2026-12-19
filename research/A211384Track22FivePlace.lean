import A211384Track22FiveTransfer

/-!
# Rounding a pair of tripling intervals for large prime ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem ceil_mul (hx : 0<x) (hy : 0<y) :
    ∃ m, 0<m ∧ y≤m*x ∧ m*x<y+x := by
  refine ⟨(y-1)/x+1,Nat.succ_pos _,?_⟩
  have hi := Nat.div_mul_le_self (y-1) x
  have ht := Nat.lt_mul_div_succ (y-1) hx
  rw [Nat.mul_comm x] at ht
  rw [Nat.add_mul,Nat.one_mul] at ht ⊢
  omega

theorem fits_of_m (hm : 0<m) (ht : 0<t) (hu : t≤m*(2*x)) (hl : 5*(m*x)≤3*t)
    (hv : 9*m≤t) : fits_five x t := by
  obtain ⟨u,_,hy,he⟩ := ceil_mul hm ht
  rw [Nat.mul_comm u m] at hy he
  refine ⟨m,u,hm,?_,?_,hy,by omega⟩
  · by_cases hh : u≤2*x
    · exact hh
    have hi := Nat.mul_le_mul_left m (by omega : 2*x+1≤u)
    rw [Nat.mul_add,Nat.mul_one] at hi
    omega
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 5,Nat.mul_left_comm m 3]
  omega

theorem fits_big (hx : 20≤x) (ht : 10*x≤t) : fits_five x t := by
  obtain ⟨m,hm,hu,hl⟩ := ceil_mul (by omega : 0<2*x) (by omega : 0<t)
  have hi := Nat.mul_le_mul_left m hx
  rw [Nat.mul_comm m 20] at hi
  rw [Nat.mul_left_comm m 2] at hl
  exact fits_of_m hm (by omega) hu (by omega) (by omega)

theorem fits_close (hx : 20≤x) (hl : 5*x≤t+3) (hu : t≤5*x+3) : fits_five x t := by
  let u := (5*x+5)/3
  have hh : 5*x+3≤3*u ∧ 3*u≤5*x+5 := by unfold u;omega
  exact ⟨3,u,by omega,by omega,by omega,by omega,by omega⟩

theorem fits_product (hx : 20≤x) (hq : 7≤q) : fits_five x (q*x) := by
  let m := (q+1)/2
  have hh : q≤2*m ∧ 2*m≤q+1 := by unfold m;omega
  have hi := Nat.mul_le_mul_left q hx
  rw [Nat.mul_comm q 20] at hi
  have hs := Nat.mul_le_mul_right x hh.1
  have hv := Nat.mul_le_mul_right x hh.2
  rw [Nat.mul_assoc,Nat.mul_left_comm 2 m] at hs
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at hv
  have := Nat.mul_le_mul_right x hq
  exact fits_of_m (by omega : 0<m) (by omega) hs (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.ceil_mul
#print axioms A211384Rounding.fits_of_m
#print axioms A211384Rounding.fits_big
#print axioms A211384Rounding.fits_close
#print axioms A211384Rounding.fits_product
