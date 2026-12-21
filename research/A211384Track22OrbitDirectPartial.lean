import A211384Track22OrbitDirectLoss

/-!
# A common factor suffices even when the full earlier term does not divide the test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_partial (hd : d ∣ n) (hi : j+1 ∣ n-1)
    (hn : 1 < n) (hj : 2 ≤ j) (hs : a n=a (n-1)+1)
    (hk : 0 < k) (hc : c ≤ k) (he : a d=k*a j+c)
    (hm : Nat.gcd (a (j+1)) k * (modulus (j+1)-1) <
      Nat.gcd (a (j+1)) ((k-c)*Q (n/d) d+1)) :
    a (j+1)=a j+1 := by
  have h₀ := quot (n/d) d
  rw [Nat.div_mul_cancel hd] at h₀
  have h₁ := Nat.pos_of_mul_pos_right (by
    rw [h₀];exact positive (by omega) : 0 < Q (n/d) d*a d)
  have h₂ : a (j+1) ∣ a d*Q (n/d) d-1 := by
    rw [Nat.mul_comm,h₀,hs,Nat.add_sub_cancel]
    exact divides hi
  have hl := (orbit_direct_residue he h₂ h₁ (positive (by omega : 0 < j)) hk hc).2
  by_cases hf : a (j+1)=a j+1
  · exact hf
  have ha := orbit_direct_loss_bound (increases j) hl hf
  have hg := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at hg
  have hb := Nat.mul_le_mul_left (Nat.gcd (a (j+1)) k)
    (by omega : a (j+1)-a j-1 ≤ modulus (j+1)-1)
  have hp : 0 < residual (a (j+1)) ((k-c)*Q (n/d) d+1) := by
    apply Nat.pos_of_mul_pos_right (b:=Nat.gcd (a (j+1)) ((k-c)*Q (n/d) d+1))
    rw [residual_mul];exact positive (by omega)
  have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hb hm) hp
  rw [residual_mul] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_partial
