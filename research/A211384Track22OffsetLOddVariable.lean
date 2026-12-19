import A211384Track22OffsetLEvenCancel

/-!
# Arbitrary prescribed growth of the jump at an odd reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Successive prices for moving the low index to the left when the
desired size of the odd jump depends on its quotient bound. -/
def oddPrice (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => b
  | i+1 => (max 2 (f (oddPrice f b i)))*oddPrice f b i

variable {f : Nat → Nat}

variable {C : Nat}

/-- Passing one step to the left costs a factor C unless the index is an exact reset. -/
theorem offset_back_large (hx : 3≤x) (hc : Q 2 x≤b) (hs : a x≤C*a (x-1)) :
    Q 2 (x-1)≤C*b := by
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x-1))
  have hi := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hi
  rw [quot,Nat.mul_comm C b,Nat.mul_assoc]
  exact Nat.le_trans (term_mono (by omega : 2*(x-1)≤2*x))
    (Nat.le_trans hi (Nat.mul_le_mul_left _ hs))



theorem oddPrice_mono (f : Nat → Nat) (b : Nat) (h : i≤j) :
    oddPrice f b i≤oddPrice f b j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [oddPrice]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by omega))

/-- The desired obstruction is absent for all bounds up to B. -/
def OffsetCap (n B t : Nat) (f : Nat → Nat) :=
  ∀ b, b≤B → OffsetNoOdd n b (f b) t

theorem OffsetCap.weaken (h : OffsetCap n b t f) (hk : k≤b) :
    OffsetCap n k t f := fun i hi => h i (Nat.le_trans hi hk)

/-- Four backward steps suffice even for arbitrarily fast growing f. -/
theorem offset_variable_walk (h : Prior n) (hx : t+44≤x) (hn : 2*x<n) (hl : Q 2 x≤b)
    (hs : OffsetCap n (oddPrice f b 3) t f)
    (he : ∀ d, x-3≤2*d → 2*d≤x → OffsetEvenReset n (oddPrice f b 3) d → False)
    (i : Nat) (hi : i≤4) : Q 2 (x-i)≤oddPrice f b i := by
  induction i with
  | zero => exact hl
  | succ i ih =>
    have hh := ih (by omega)
    have hi' := oddPrice_mono f b (by omega : i≤3)
    rw [oddPrice,show x-(i+1)=x-i-1 by omega]
    apply offset_back_large (by omega) hh
    apply Nat.le_of_not_lt
    intro ha
    have hm := high_reset (by omega : 3≤x-i)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2≤max 2 (f (oddPrice f b i)))) ha)
    by_cases ho : 2∣x-i
    · obtain ⟨d,hd⟩ := ho
      have hq : Q 2 (2*d)≤oddPrice f b 3 := by rw [←hd];exact Nat.le_trans hh hi'
      have hp := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<2*d)) hq
      apply he d (by omega) (by omega)
      exact ⟨⟨h,by omega,by omega,hq⟩,by rw [←hd,hm];exact Nat.le_mul_of_pos_left _ hp⟩
    exact hs _ hi' _ (by omega) (by omega) ho hh hm
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) ha)

theorem AboveTwo.offset_variable_window (hg : AboveTwo) (f : Nat → Nat) (b t : Nat) :
    ∃ w, ∀ n x, OffsetCap n (oddPrice f b 3) t f → Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ d, x-3≤2*d ∧ 2*d≤x ∧ OffsetEvenReset n (oddPrice f b 3) d := by
  obtain ⟨u,hu⟩ := hg.triples.isolated (oddPrice f b 4)
  refine ⟨u+t+44,?_⟩
  intro n x hs h hx hn hl
  apply Classical.byContradiction
  intro he
  have hv := offset_variable_walk h (by omega) hn hl hs
    (fun d h₁ h₂ h₃ => he ⟨d,h₁,h₂,h₃⟩) 4 (Nat.le_refl _)
  have hi : b≤oddPrice f b 4 := oddPrice_mono f b (by decide : 0≤4)
  exact hu n (x-4) x h (by omega) (by omega) (by omega) hn hv (Nat.le_trans hl hi)

theorem oddPrice_fixed (hc : 2≤c) (b i : Nat) :
    oddPrice (fun _ => c) b i=c^i*b := by
  induction i with
  | zero => rw [oddPrice,Nat.pow_zero,Nat.one_mul]
  | succ i ih =>
    rw [oddPrice,ih,Nat.pow_succ',Nat.mul_assoc,show max 2 c=c by omega]

theorem OffsetNoOdd.fixed (h : OffsetNoOdd n b c t) :
    OffsetCap n b t (fun _ => c) := fun _ => h.weaken

end A211384Rounding
#print axioms A211384Rounding.oddPrice_mono
#print axioms A211384Rounding.OffsetCap.weaken
#print axioms A211384Rounding.offset_variable_walk
#print axioms A211384Rounding.AboveTwo.offset_variable_window
#print axioms A211384Rounding.offset_back_large
#print axioms A211384Rounding.oddPrice_fixed
#print axioms A211384Rounding.OffsetNoOdd.fixed
