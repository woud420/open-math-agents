import A211384Track22RecoverStepBounds

/-!
# A close pair of smooth integers with a controlled nonzero separation
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {X Y A B F : ℕ}

def stepSmooth (b k : ℕ) := ∀ p, p.Prime → p ∣ k → p ≤ b

theorem stepSmooth.mul (hx : stepSmooth b x) (hy : stepSmooth b y) :
    stepSmooth b (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)

theorem stepSmooth.small (hx : 0 < x) (hb : x ≤ b) : stepSmooth b x :=
  fun _ _ hp => (Nat.le_of_dvd hx hp).trans hb

theorem logStep_integers (hx : 0 < X) (hn : X+n ≤ Y) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ A ≤ Y^(2^n) ∧ B ≤ Y^(2^n) ∧
      stepSmooth Y A ∧ stepSmooth Y B ∧
      logStep n X = Real.log (A:ℝ)-Real.log (B:ℝ) := by
  induction n generalizing X with
  | zero =>
    refine ⟨X,1,hx,by decide,by simpa using hn,by simpa using (show 1 ≤ Y by omega),
      stepSmooth.small hx (by omega),stepSmooth.small (by decide) (by omega),?_⟩
    simp [logStep]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h₁,h₂,ha',hb',he⟩ := ih hx (by omega)
    obtain ⟨c,d,hc,hd,h₃,h₄,hc',hd',hf⟩ := ih (by omega : 0 < X+1) (by omega)
    rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]
    refine ⟨a*d,b*c,Nat.mul_pos ha hd,Nat.mul_pos hb hc,Nat.mul_le_mul h₁ h₄,
      Nat.mul_le_mul h₂ h₃,ha'.mul hd',hb'.mul hc',?_⟩
    rw [Nat.cast_add,Nat.cast_one] at hf
    rw [logStep,he,hf,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring

structure Anchor (A B F G Y M : ℕ) : Prop where
  num : 0 < A
  den : 0 < B
  bound : A ≤ M ∧ B ≤ M
  smooth : stepSmooth Y A ∧ stepSmooth Y B
  lower : G*B+B ≤ G*A
  upper : F*A ≤ F*B+2*B

theorem step_anchor (hx : 0 < X) (hy : X+n+1 ≤ Y)
    (hf : F*n.factorial ≤ X^(n+1)) (hf' : 2 ≤ F) :
    ∃ A B, Anchor A B F (Y^(n+1)) Y (Y^(2^(n+1))) := by
  obtain ⟨B,A,hb,ha,hb',ha',hb'',ha'',he⟩ :=
    logStep_integers hx (by omega : X+(n+1) ≤ Y)
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  obtain ⟨y,⟨hl,hu⟩,ht⟩ := logStep_mean hx' n
  have hh : y+n ≤ (Y:ℝ) := by
    have : (X:ℝ)+n+1 ≤ Y := by exact_mod_cast hy
    linarith
  obtain ⟨hm,hk⟩ := logRate_bounds hx hl.le hh hf (by omega)
  have hg : Real.log ((A:ℝ)/B) = logRate n y := by
    rw [Real.log_div (by positivity) (by positivity)]
    linarith
  rw [←hg,←Nat.cast_pow] at hm
  rw [←hg] at hk
  have hv := step_log_bounds ha hb (Nat.pow_pos (by omega : 0 < Y)) hf' hm hk
  exact ⟨A,B,ha,hb,⟨ha',hb'⟩,⟨ha'',hb''⟩,hv.1,hv.2⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.stepSmooth.mul
#print axioms A211384Rounding.LastFall.stepSmooth.small
#print axioms A211384Rounding.LastFall.logStep_integers
#print axioms A211384Rounding.LastFall.step_anchor
