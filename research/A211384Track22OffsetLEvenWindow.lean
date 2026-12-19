import A211384Track22OffsetLOddVariable

/-!
# An exact reset within the four positions ending at any sufficiently large low index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {C : Nat}

theorem offset_large_step (ht : 44≤x) (hx : x-3≤y) (hy : y≤x)
    (hl : Q 2 y≤c) (hc : c≤C^3*b)
    (h : ∀ z, x-3≤z → z≤x → Q 2 z≤C^3*b → a z≤C*a (z-1)) : Q 2 (y-1)≤C*c :=
  offset_back_large (by omega) hl (h y hx hy (Nat.le_trans hl hc))

theorem AboveTwo.offset_large_window (hg : AboveTwo) (hC : 2≤C) (b : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, x-3≤y ∧ y≤x ∧ Q 2 y≤C^3*b ∧ C*a (y-1)<a y ∧ a y=modulus y := by
  obtain ⟨u,hu⟩ := hg.triples.isolated (C*(C^3*b))
  refine ⟨u+44,?_⟩
  intro n x h hx hn hc
  apply Classical.byContradiction
  intro he
  have hs : ∀ z, x-3≤z → z≤x → Q 2 z≤C^3*b → a z≤C*a (z-1) := by
    intro z hz ht hh
    apply Nat.le_of_not_lt
    intro hd
    exact he ⟨z,hz,ht,hh,hd,high_reset (by omega) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hC) hd)⟩
  have eq : C^3*b=C*(C*(C*b)) := by
    rw [Nat.pow_succ',Nat.pow_succ',Nat.pow_one,Nat.mul_assoc,Nat.mul_assoc]
  have l₁ := Nat.le_mul_of_pos_left b (by omega : 0<C)
  have l₂ := Nat.le_mul_of_pos_left (C*b) (by omega : 0<C)
  have l₃ := Nat.le_mul_of_pos_left (C*(C*b)) (by omega : 0<C)
  have l₄ := Nat.le_mul_of_pos_left (C^3*b) (by omega : 0<C)
  have h₁ := offset_large_step (by omega : 44≤x) (by omega) (by omega) hc (by omega) hs
  have h₂ := offset_large_step (by omega : 44≤x) (by omega) (by omega) h₁ (by omega) hs
  have h₃ := offset_large_step (by omega : 44≤x) (by omega) (by omega) h₂ (by omega) hs
  have h₄ := offset_large_step (by omega : 44≤x) (by omega) (by omega) h₃ (by omega) hs
  rw [show x-1-1-1-1=x-4 by omega] at h₄
  rw [←eq] at h₄
  exact hu n (x-4) x h (by omega) (by omega) (by omega) hn (by omega) (by omega)

theorem AboveTwo.offset_wide_window (hg : AboveTwo) (hC : 2≤C) (b t : Nat) :
    ∃ w, ∀ n x, OffsetNoOdd n (C^3*b) C t → Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ d, x-3≤2*d ∧ 2*d≤x ∧ OffsetEvenReset n (C^3*b) d := by
  have hh := hg.offset_variable_window (fun _ => C) b t
  rw [oddPrice_fixed hC] at hh
  obtain ⟨w,hw⟩ := hh
  exact ⟨w,fun n x hs => hw n x hs.fixed⟩

theorem AboveTwo.offset_window (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, x-3≤y ∧ y≤x ∧ Q 2 y≤8*b ∧ 2*a (y-1)<a y ∧ a y=modulus y :=
  hg.offset_large_window (C:=2) (by decide) b

theorem AboveTwo.offset_even_window (hg : AboveTwo) (hs : OffsetOddStop (8*b) 2 t) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ d, x-3≤2*d ∧ 2*d≤x ∧ OffsetEvenReset n (8*b) d :=
  by
    obtain ⟨w,hw⟩ := hg.offset_wide_window (C:=2) (by decide) b t
    exact ⟨w,fun n x h => hw n x (fun y => hs n y h) h⟩

end A211384Rounding
#print axioms A211384Rounding.offset_large_step
#print axioms A211384Rounding.AboveTwo.offset_large_window
#print axioms A211384Rounding.AboveTwo.offset_wide_window
#print axioms A211384Rounding.AboveTwo.offset_window
#print axioms A211384Rounding.AboveTwo.offset_even_window
