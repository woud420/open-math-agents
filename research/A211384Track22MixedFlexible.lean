import A211384Track22MixedPay

/-!
# A flexible compression at ratios of at least fourteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem mixed_fit_wide (hx : 1000≤x) (hy : 14*x≤y) (hu : 125*u≤44*y) :
    ∃ m d i, 0<m ∧ m≤5 ∧ 0<i ∧ (¬2∣m ∨ ¬2∣i) ∧ d≤2*x ∧ 7*x≤m*d ∧
      u≤i*d ∧ m*(i*d)≤2*y := by
  by_cases he : y≤17*x
  · exact ⟨4,max ((7*x+3)/4) ((u+2)/3),3,by decide,by decide,by decide,.inr (by decide),
      by omega,by omega,by omega,by omega⟩
  by_cases he' : y≤18*x
  · exact ⟨5,max ((7*x+4)/5) ((u+3)/4),4,by decide,by decide,by decide,.inl (by decide),
      by omega,by omega,by omega,by omega⟩
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<250*x) (by omega : 0<44*y)
  rw [Nat.mul_left_comm i 250] at h₁ h₂
  have hk := Nat.mul_le_mul_left i hx
  rw [Nat.mul_comm i 1000] at hk
  have ht : 1000*(i*x)≤278*y := by
    by_cases hs : i≤5
    · have := Nat.mul_le_mul_right x hs
      omega
    have := Nat.mul_le_mul_right x (by omega : 7≤i)
    omega
  obtain ⟨d,_,hd,hd'⟩ := ceil_mul hi (by omega : 0<u+1)
  rw [Nat.mul_comm d] at hd hd'
  let e := max (min d (2*x)) ((7*x+3)/4)
  have hh : 7*x≤4*((7*x+3)/4) ∧ 4*((7*x+3)/4)≤7*x+3 := by omega
  have h₃ := Nat.mul_le_mul_left i hh.2
  rw [Nat.mul_left_comm i 4,Nat.mul_add,Nat.mul_left_comm i 7,Nat.mul_comm i 3] at h₃
  refine ⟨4,e,i,by decide,by decide,hi,.inr ho,by unfold e;omega,by unfold e;omega,?_,?_⟩
  · have hv : u≤i*(min d (2*x)) := by
      by_cases hd₀ : d≤2*x
      · rw [Nat.min_eq_left hd₀];omega
      rw [Nat.min_eq_right (by omega),Nat.mul_left_comm]
      omega
    exact Nat.le_trans hv (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
  unfold e
  by_cases ht : min d (2*x)≤(7*x+3)/4
  · rw [Nat.max_eq_right ht];omega
  rw [Nat.max_eq_left (by omega)]
  have := Nat.mul_le_mul_left i (Nat.min_le_left d (2*x))
  omega

theorem Prior.mixed_flexible (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hn : 2*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b)
    (hl : y≤3*u) (hu : 125*u≤44*y) :
    Q 7 x≤b^2*Q 3 u := by
  obtain ⟨m,d,i,hm,hm',hi,ho,h₁,h₂,h₃,h₄⟩ := mixed_fit_wide hx hy hu
  have hd : 1<d := by
    by_cases he : d≤1
    · by_cases he' : d=0
      · rw [he',Nat.mul_zero] at h₂;omega
      have := Nat.mul_le_mul_left m he
      rw [Nat.mul_one] at this
      omega
    omega
  have ha := h.fo_compress hd hm hi ho h₃ h₄ hl hn hf
  have hb := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hb
  have hh := Nat.mul_le_mul_left (Q m d) (Nat.le_trans (term_mono h₁) hb)
  rw [quot,Nat.mul_left_comm] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot,Nat.pow_two,Nat.mul_assoc b b,Nat.mul_assoc b]
  exact Nat.le_trans (term_mono h₂) (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ ha)))

end A211384Rounding
#print axioms A211384Rounding.mixed_fit_wide
#print axioms A211384Rounding.Prior.mixed_flexible
