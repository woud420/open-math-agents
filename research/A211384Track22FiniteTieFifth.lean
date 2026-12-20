import A211384Track22FiniteTieCubeDescent

/-!
# A seven fifths telescope along all odd cofactors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_fifth_mixed (hu : u^5≤x^5*y) (hv : v^5≤z^5*y) (hk : k+t=5) :
    u^k*v^t≤x^k*z^t*y := by
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left hu k) (Nat.pow_le_pow_left hv t)
  have H : (u^k*v^t)^5≤(x^k*z^t*y)^5 := by
    rw [Nat.mul_pow,Nat.mul_pow _ y,Nat.mul_pow (x^k) (z^t),
      ←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
    rw [Nat.mul_pow,Nat.mul_pow (z^5) y,Nat.mul_mul_mul_comm,←Nat.pow_add,hk,
      ←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
      Nat.mul_comm 5 k,Nat.mul_comm 5 t] at ht
    exact ht
  exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge H (Nat.pow_lt_pow_left hg (by decide)))

theorem tie_fifth_add (hu : u^5≤x^5*y) (hv : v^5≤z^5*y) :
    (u+v)^5≤(x+z)^5*y := by
  have h₁ := tie_fifth_mixed hu hv (by decide : 1+4=5)
  have h₂ := tie_fifth_mixed hu hv (by decide : 2+3=5)
  have h₃ := tie_fifth_mixed hu hv (by decide : 3+2=5)
  have h₄ := tie_fifth_mixed hu hv (by decide : 4+1=5)
  linarith only [hu,hv,h₁,h₂,h₃,h₄]

theorem tie_fifth_combine (hu : u^5*r^7≤y) (hv : (4*v)^5*r^2≤5^5*y) :
    (4*(u+v))^5*(r-2)^2≤5^5*y := by
  by_cases hr : r≤2
  · simp [show r-2=0 by omega]
  have hu' : (4*u*r^7)^5≤4^5*(y*(r^7)^4) := by
    rw [show (4*u*r^7)^5=4^5*((u^5*r^7)*(r^7)^4) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
  have hv' : (4*v*r^7)^5≤(5*r)^5*(y*(r^7)^4) := by
    rw [show (4*v*r^7)^5=r^5*((4*v)^5*r^2*(r^7)^4) by ring,
      show (5*r)^5*(y*(r^7)^4)=r^5*(5^5*y*(r^7)^4) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv)
  have ht := tie_fifth_add hu' hv'
  rw [show (4*u*r^7+4*v*r^7)^5=(4*(u+v))^5*r^7*(r^7)^4 by ring,
    ←Nat.mul_assoc] at ht
  have hv := Nat.le_of_mul_le_mul_right ht (Nat.pow_pos (Nat.pow_pos (by omega)))
  have he : (4+5*r)^5*(r-2)^2≤5^5*r^7 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤r by omega)
    rw [Nat.add_sub_cancel_left]
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0<r) (n:=7))
  exact Nat.le_trans (Nat.le_of_eq (by ring))
    (Nat.le_trans (Nat.mul_le_mul_right ((r-2)^2) hv) (Nat.le_trans (Nat.le_of_eq (by ring))
      (Nat.le_trans (Nat.mul_le_mul_right y he) (Nat.le_of_eq (by ring)))))

end A211384Rounding
#print axioms A211384Rounding.tie_fifth_mixed
#print axioms A211384Rounding.tie_fifth_add
#print axioms A211384Rounding.tie_fifth_combine
