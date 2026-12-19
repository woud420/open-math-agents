import A211384Track22InterpFarCost

/-!
# Choosing two rectangular products for the cost at the cofactor
-/
namespace A211384Rounding

variable {r s : Nat}

theorem interp_far_fit (hr : 3≤r) (ho : ¬2∣r) (hs : ¬2∣s)
    (hl : 2*r<s ∨ r=3 ∧ s=5)
    (he : r=5 → s≠11 ∧ s≠17) : InterpFarCost r s := by
  let u := (r+1)/2
  let v := 2*((s+1)/4)+1
  let b := (r+2)/3
  let c := 2*((s+2)/6)+1
  let j := 2*((b*(c*3))/2)+1
  have hu : 2*u=r+1 := by unfold u;omega
  have hv : s≤2*v ∧ 2*v≤s+3 ∧ ¬2∣v := by unfold v;omega
  have hb : r≤3*b ∧ 3*b≤r+2 := by unfold b;omega
  have hc : s≤3*c ∧ 3*c≤s+5 ∧ ¬2∣c := by unfold c;omega
  have hj : b*(c*3)≤j ∧ j≤b*(c*3)+1 ∧ ¬2∣j := by unfold j;omega
  constructor
  · refine ⟨u,v,by omega,by omega,by omega,by omega,.inr hv.2.2,?_⟩
    have h₀ := Nat.mul_le_mul (Nat.le_of_eq hu) hv.2.1
    rw [Nat.mul_assoc,Nat.mul_comm 2 v,Nat.add_mul r,Nat.one_mul,Nat.mul_add r,Nat.mul_comm r 3] at h₀
    by_cases hx : 5≤r
    · have h₁ := Nat.mul_le_mul_right (s-3) hx
      rw [Nat.mul_sub r,Nat.mul_comm r 3] at h₁
      omega
    rw [show r=3 by omega,show u=2 by omega]
    omega
  by_cases h₀ : r=3
  · subst r
    let d := (s+2)/3
    let i := 2*(d*3/2)+1
    exact ⟨1,d,i,by decide,by unfold d;omega,by decide,by unfold d;omega,
      .inl (by decide),by unfold i;omega,by unfold i;omega,by unfold i d;omega⟩
  by_cases h₀ : r=5
  · subst r
    have := he rfl
    rw [show b=2 by omega] at hj
    refine ⟨2,c,j,by decide,by omega,by decide,by omega,.inr hc.2.2,hj.1,hj.2.2,?_⟩
    unfold c at *
    omega
  by_cases h₀ : 11≤r
  · refine ⟨b,c,j,by omega,by omega,by omega,by omega,.inr hc.2.2,hj.1,hj.2.2,?_⟩
    have h₁ := Nat.mul_le_mul hb.2 hc.2.1
    rw [Nat.mul_assoc,Nat.mul_comm 3 c,Nat.add_mul r,Nat.mul_add r,Nat.mul_comm r 5] at h₁
    have h₂ := Nat.mul_le_mul_right (s-10) h₀
    rw [Nat.mul_sub r,Nat.mul_comm r 10] at h₂
    omega
  let d := (s+2)/3
  let i := 2*(3*(d*3)/2)+1
  have := Nat.mul_le_mul_right s (show 7≤r by omega)
  exact ⟨3,d,i,by decide,by unfold d;omega,by omega,by unfold d;omega,
    .inl (by decide),by unfold i;omega,by unfold i;omega,by unfold i d;omega⟩

end A211384Rounding
#print axioms A211384Rounding.interp_far_fit
