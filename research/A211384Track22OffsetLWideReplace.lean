import A211384Track22OffsetLWideShort

/-!
# Choosing the second intermediate quotient with extra freedom for the final doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_wide_replace (hx : 10000≤x) (ht : 2*x+100≤t) (hv : t≤2*v)
    (hv' : 20*v≤11*t+19) (hu : 100*x≤269*u) :
    ∃ i w, 0< i ∧ 1<w ∧ w≤u ∧ x≤3*w ∧ v≤ i*w ∧ 3*(i*w)≤2*t := by
  let d := (x+2)/3
  have hd : x≤3*d ∧ 3*d≤x+2 := by unfold d;omega
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<u) (by omega : 0<v)
  obtain ⟨e,he,h₃,h₄⟩ := ceil_mul hi (by omega : 0<v)
  rw [Nat.mul_comm e] at h₃ h₄
  have h₅ : e≤u := by
    apply Nat.le_of_not_gt
    intro he'
    have := Nat.mul_le_mul_left i (show u+1≤e from he')
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have h₆ := Nat.mul_le_mul_left i hu
  rw [Nat.mul_left_comm i 100,Nat.mul_left_comm i 269] at h₆
  have h₇ := Nat.mul_le_mul_left i hx
  rw [Nat.mul_comm i 10000] at h₇
  have hx' := Nat.mul_le_mul_left i (show 1000≤u from by omega)
  rw [Nat.mul_comm i 1000] at hx'
  have hsmall : 1000≤e ∨ ¬x≤3*e := by omega
  by_cases h₈ : x≤3*e
  · have := Nat.mul_le_mul_left i (show 1000≤e by omega)
    rw [Nat.mul_comm i 1000] at this
    exact ⟨i,e,hi,by omega,h₅,h₈,h₃,by omega⟩
  have h₉ := Nat.mul_le_mul_left i hd.2
  rw [Nat.mul_add,Nat.mul_comm i 2,Nat.mul_left_comm i 3] at h₉
  have h₁₀ := Nat.mul_le_mul_left i (by omega : e≤d)
  have h₁₁ : 3*(i*d)≤2*t := by
    by_cases h' : i≤4
    · have := Nat.mul_le_mul_right d h';omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5≤ i)
    simp only [Nat.add_mul] at h₂ h₆ h₇ h₉ ⊢
    have h₁₂ := Nat.mul_le_mul_left j hu
    rw [Nat.mul_left_comm j 100,Nat.mul_left_comm j 269] at h₁₂
    have h₁₃ := Nat.mul_le_mul_right u (by omega : 4≤4+j)
    rw [Nat.add_mul] at h₁₃
    omega
  exact ⟨i,d,hi,by omega,by omega,hd.1,by omega,h₁₁⟩

end A211384Rounding
#print axioms A211384Rounding.off_wide_replace
