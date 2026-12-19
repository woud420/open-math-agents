import A211384Track22Transfer

/-!
# Placement of two odd multiples above a lower threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem odd_above (hu : 0<u) (ht : 0<t) :
    ∃ k, 0<k ∧ ¬2∣k ∧ t≤k*u ∧ k*u<t+2*u := by
  let j := (t-1)/(2*u)
  have hh := Nat.div_add_mod (t-1) (2*u)
  have hv := Nat.mod_lt (t-1) (by omega : 0<2*u)
  have hi : 2*u*j≤t-1 ∧ t-1<2*u*j+2*u := by unfold j;omega
  rw [Nat.mul_right_comm 2 u j] at hi
  by_cases he : t≤(2*j+1)*u
  · exact ⟨2*j+1,by omega,by omega,he,by rw [Nat.add_mul,Nat.one_mul];omega⟩
  rw [Nat.add_mul,Nat.one_mul] at he
  exact ⟨2*j+3,by omega,by omega,by rw [Nat.add_mul];omega,by rw [Nat.add_mul];omega⟩

theorem two_odd_above (hu : 0<u) (ht : 4*u≤t) :
    ∃ k, 0<k ∧ ¬2∣k ∧ t≤k*u ∧ (2*k+1)*u≤3*t := by
  obtain ⟨k,hk,ho,hl,hv⟩ := odd_above hu (by omega : 0<t)
  refine ⟨k,hk,ho,hl,?_⟩
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  by_cases hh : k≤5
  · have := Nat.mul_le_mul_right u hh
    omega
  have := Nat.mul_le_mul_right u (by omega : 7≤k)
  omega

def two_windows (x y t : Nat) := ∃ u v k m,
  1<u ∧ 1<v ∧ 0<k ∧ 0<m ∧ ¬2∣k ∧ ¬2∣m ∧
  u≤2*x ∧ v≤2*x ∧ y≤2*u ∧ y≤2*v ∧
  t≤k*u ∧ 2*(k*u)≤m*v ∧ m*v≤3*t

theorem windows_far (hx : 5≤x) (ho : ¬2∣x) (ht : 6*x≤t ∨ t=5*x) :
    two_windows x (3*x-1) t := by
  rcases ht with ht|ht
  · let u := (3*x-1)/2
    have hu : 2*u=3*x-1 := by unfold u; omega
    obtain ⟨k,hk,hh,hl,hv⟩ := two_odd_above (by omega : 0<u) (by omega : 4*u≤t)
    exact ⟨u,u,k,2*k+1,by omega,by omega,hk,by omega,hh,by omega,
      by omega,by omega,by omega,by omega,hl,by rw [Nat.add_mul,Nat.mul_assoc];omega,hv⟩
  exact ⟨2*x,2*x,3,7,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.odd_above
#print axioms A211384Rounding.two_odd_above
#print axioms A211384Rounding.windows_far
