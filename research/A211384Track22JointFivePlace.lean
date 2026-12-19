import A211384Track22JointFiveLayout

/-!
# A transfer between arbitrary consecutive low centers with ratio at least two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Use the largest scale at which the entire next interval will fit.
The resulting scale is at least 1.4998 times the target ratio. -/
theorem five_place (hx : 2500000000≤x) (hy : 2*x≤y) :
    ∃ k, 0<k ∧ k*(10001*x)≤20000*y ∧ 14998*y≤10000*(k*x) := by
  let k := 20000*y/(10001*x)
  have hk : k*(10001*x)≤20000*y := Nat.div_mul_le_self ..
  refine ⟨k,?_,hk,?_⟩
  · have hi := Nat.lt_div_mul_add (a:=20000*y) (show 0<10001*x by omega)
    change 20000*y<k*(10001*x)+10001*x at hi
    exact Nat.pos_of_ne_zero fun he => by rw [he,Nat.zero_mul] at hi;omega
  have hi := Nat.lt_div_mul_add (a:=20000*y) (show 0<10001*x by omega)
  change 20000*y<k*(10001*x)+10001*x at hi
  rw [Nat.mul_left_comm k] at hi
  have hl : 3≤k := by
    apply Nat.le_of_not_lt
    intro hh
    have := Nat.mul_le_mul_right x (show k≤2 by omega)
    omega
  have := Nat.mul_le_mul_right x hl
  omega

theorem five_route (hx : 2500000000≤x) (hy : 2*x≤y)
    (hw : m*u≤19997000) (hm : 1≤m) (hm' : m≤500)
    (he : 10000000+m≤m*t) (hl : 14998*t≥10000*u+30000) :
    ∃ k d, 0<k ∧ 1<d ∧ 10000000*d≤t*x ∧ x≤m*d ∧
      m*(k*d)≤2*y ∧ u*y≤10000000*(k*d) := by
  obtain ⟨k,hk,ha,hb⟩ := five_place hx hy
  have hx' := Nat.mul_le_mul_left k hx
  rw [Nat.mul_comm k 2500000000] at hx'
  rw [Nat.mul_left_comm k] at ha
  obtain ⟨i,_,hi,hj⟩ := ceil_mul (x:=m) hm (show 0<x by omega)
  rw [Nat.mul_comm i] at hi hj
  obtain ⟨j,_,hu,hv⟩ := ceil_mul (x:=10000000*k) (by omega) (show 0<u*y+1 by omega)
  rw [Nat.mul_comm j,Nat.mul_assoc] at hu hv
  have he' := Nat.mul_le_mul_right x he
  rw [Nat.add_mul,Nat.mul_assoc] at he'
  have he'' := Nat.mul_le_mul_left m hx
  rw [Nat.mul_comm m 2500000000] at he''
  have hl' := Nat.mul_le_mul_right y hl
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at hl'
  have hh := Nat.mul_le_mul_left t hb
  rw [Nat.mul_left_comm t 14998,Nat.mul_left_comm t 10000,Nat.mul_left_comm t k] at hh
  refine ⟨k,max i j,hk,?_,?_,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right i hm'
    omega
  · apply Nat.le_trans (Nat.le_of_eq (Nat.mul_max_mul_left ..).symm)
    apply Nat.max_le.mpr
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hm
      rw [Nat.mul_left_comm m 10000000]
      omega
    · apply Nat.le_of_mul_le_mul_left _ hk
      rw [Nat.mul_left_comm k 10000000]
      omega
  · exact Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
  · rcases Nat.le_total j i with h|h
    · rw [Nat.max_eq_left h,Nat.mul_left_comm m k]
      have hf := Nat.mul_le_mul_left k (show 10000*(m*i)≤10001*x by omega)
      rw [Nat.mul_left_comm k 10000,Nat.mul_left_comm k 10001] at hf
      omega
    rw [Nat.max_eq_right h]
    have hf := Nat.mul_le_mul_left m (Nat.le_of_lt hv)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm m 10000000,Nat.mul_left_comm m 10000000,
      ←Nat.mul_assoc m u,Nat.mul_one] at hf
    have hg := Nat.mul_le_mul_right y hw
    have hh' := Nat.mul_le_mul_right k hm'
    omega
  · exact Nat.le_trans (by omega : u*y≤10000000*(k*j))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_max_right ..)))

end A211384Rounding
#print axioms A211384Rounding.five_place
#print axioms A211384Rounding.five_route
