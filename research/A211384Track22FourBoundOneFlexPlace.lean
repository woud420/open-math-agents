import A211384Track22FourBoundOneTwin

/-!
# Packing flexible doubling quotients with an explicit first-step margin
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem flex_odd (hu : 10000≤u) (hz : z=3*u+1) (hx : 2*z≤x) :
    ∃ i d, 0<i ∧ ¬2∣i ∧ (z+1)/2≤d ∧ d≤2*u ∧ x≤i*d ∧
      1000*(i*d)≤1251*x ∧ (4*z≤x → 1000*(i*d)≤1001*x) := by
  obtain ⟨i,hi,ho,hl,hv⟩ := odd_above (by omega : 0<2*u) (by omega : 0<x)
  rw [Nat.mul_left_comm i] at hl hv
  obtain ⟨v,_,h₁,h₂⟩ := ceil_mul hi (by omega : 0<x)
  rw [Nat.mul_comm v] at h₁ h₂
  have ha := Nat.mul_le_mul_left i hu
  rw [Nat.mul_comm i 10000] at ha
  by_cases he : (z+1)/2≤v
  · exact ⟨i,v,hi,ho,he,Nat.le_of_not_gt (fun h=>by
      have := Nat.mul_le_mul_left i (show 2*u+1≤v from h)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm i 2] at this
      omega),
      h₁,by omega,by omega⟩
  let d := (z+1)/2
  have hb : 1000*d≤1501*u := by unfold d;omega
  have hc := Nat.mul_le_mul_left i hb
  rw [Nat.mul_left_comm i 1000,Nat.mul_left_comm i 1501] at hc
  have hm := Nat.mul_le_mul_left i (show v≤d by unfold d;omega)
  refine ⟨i,d,hi,ho,Nat.le_refl _,by unfold d;omega,by omega,?_,by omega⟩
  by_cases hl' : i≤5
  · have := Nat.mul_le_mul_right u hl'
    omega
  have := Nat.mul_le_mul_right u (by omega : 7≤i)
  omega

theorem flex_half (_hu : 10000≤u) (hz : z=3*u+1) (hc : Q 2 u≤b) (hl : (z+1)/2≤d)
    (hv : d≤2*u) : halfQ z≤b*Q 2 d := by
  have hh := Nat.mul_le_mul_right (a u) hc
  rw [quot] at hh
  have h₁ := Nat.le_trans (term_mono hv) (Nat.le_trans hh
    (Nat.mul_le_mul_left _ (term_mono (by omega : u≤(z+1)/2))))
  have h₂ := Nat.mul_le_mul_left (Q 2 d) h₁
  rw [quot,Nat.mul_left_comm] at h₂
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(z+1)/2))
  unfold halfQ
  rw [quot,Nat.mul_assoc]
  exact Nat.le_trans (term_mono (by omega : 2*((z+1)/2)≤2*d)) h₂

end A211384Rounding
#print axioms A211384Rounding.flex_odd
#print axioms A211384Rounding.flex_half
