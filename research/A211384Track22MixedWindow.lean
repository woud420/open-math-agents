import A211384Track22MixedMiddle

/-!
# Fitting both contributions down to a ratio of fourteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem mixed_window_x (hz : 10000≤z) (ht : 14*z+100≤t) :
    ∃ i d, 0<i ∧ 14*z+24≤3*d ∧ d≤7*z-13 ∧ 61*t≤100*(i*d) ∧ 3*(i*d)≤2*t := by
  by_cases h₂ : t≤22*z
  · exact ⟨2,max ((14*z+26)/3) ((61*t+199)/200),by decide,by omega,by omega,by omega,by omega⟩
  by_cases h₃ : t≤33*z
  · exact ⟨3,max ((14*z+26)/3) ((61*t+299)/300),by decide,by omega,by omega,by omega,by omega⟩
  by_cases h₄ : t≤42*z
  · exact ⟨4,max ((14*z+26)/3) ((61*t+399)/400),by decide,by omega,by omega,by omega,by omega⟩
  obtain ⟨i,d,hi,hl,hr,ha,hb⟩ := mixed_x_fit (by omega) (by omega : 42*z≤t)
  exact ⟨i,d,hi,by omega,by omega,ha,hb⟩

theorem mixed_window_y (hz : 10000≤z) (ht : 14*z+100≤t) :
    ∃ i d, 0<i ∧ 7*z≤3*d ∧ 125*d≤44*(7*z) ∧ 56*t≤100*(i*d) ∧ 3*(i*d)≤2*t := by
  by_cases h₄ : 100*t≤1755*z
  · exact ⟨4,max ((7*z+2)/3) ((56*t+399)/400),by decide,by omega,by omega,by omega,by omega⟩
  by_cases h₅ : 10*t≤219*z
  · exact ⟨5,max ((7*z+2)/3) ((56*t+499)/500),by decide,by omega,by omega,by omega,by omega⟩
  by_cases h₆ : 10*t≤262*z
  · exact ⟨6,max ((7*z+2)/3) ((56*t+599)/600),by decide,by omega,by omega,by omega,by omega⟩
  let d := (7*z+2)/3
  have : 7*z≤3*d ∧ 3*d≤7*z+2 := by unfold d;omega
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<100*d) (by omega : 0<56*t)
  rw [Nat.mul_left_comm i 100] at h₁ h₂
  exact ⟨i,d,hi,by omega,by omega,h₁,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.mixed_window_x
#print axioms A211384Rounding.mixed_window_y
