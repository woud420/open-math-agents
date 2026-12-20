import A211384Track22FiniteSquareBinaryPair

/-!
# A long string of low doubling quotients cannot span a dyadic interval

A new record between any two points forces growth by a factor
at least (c+1)/c. The cumulative cost rules out c² steps.
-/
namespace A211384Rounding

variable {x y b c n v u k : ℕ}

theorem Prior.binary_gain (h : Prior n) (hx : 0<x) (hn : 2*y≤n)
    (hs : x+2*binaryGridBox b≤y) (hc : Q 2 y≤c) :
    (b+1)*a x≤c*a y := by
  obtain ⟨d,hd,hh,hv⟩ := h.binary_grid_record (r:=b) (by omega)
  obtain ⟨i,hi,ho,hl,hu⟩ := odd_above (by omega : 0<d) hx
  have h₁ := h.row (by decide : 0<2) hi hd (.inr ho) (by omega)
  have h₂ := Nat.mul_le_mul (by omega : b+1≤Q 2 (i*d)) (term_mono hl)
  have h₃ := Nat.mul_le_mul_right (a y) hc
  rw [quot] at h₂ h₃
  exact Nat.le_trans h₂ (Nat.le_trans (term_mono (by omega)) h₃)

theorem Prior.binary_chain (h : Prior n) (f : ℕ → ℕ)
    (hx : 0<f 0) (hn : 2*f k≤n)
    (hs : ∀ i, i<k → f i+2*binaryGridBox b≤f (i+1))
    (hc : ∀ i, i≤k → Q 2 (f i)≤c) :
    f 0≤f k ∧ (b+1)^k*a (f 0)≤c^k*a (f k) := by
  induction k with
  | zero => exact ⟨le_rfl,by simp⟩
  | succ k ih =>
    have h₁ := hs k (by omega)
    obtain ⟨hu,hv⟩ := ih (by omega) (fun i hi=>hs _ (by omega)) (fun i hi=>hc _ (by omega))
    have h₂ := h.binary_gain (by omega) hn h₁ (hc _ le_rfl)
    refine ⟨by omega,?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hv)
    rw [Nat.mul_left_comm,Nat.mul_left_comm c]
    exact Nat.mul_le_mul_left _ h₂

theorem Prior.binary_barrier (h : Prior n) (f : ℕ → ℕ)
    (hx : 0<f 0) (hn : 2*f k≤n) (hu : f k≤2*f 0)
    (hs : ∀ i, i<k → f i+2*binaryGridBox b≤f (i+1))
    (hc : ∀ i, i≤k → Q 2 (f i)≤c) :
    (b+1)^k≤c^(k+1) := by
  have h₁ := (h.binary_chain f hx hn hs hc).2
  have h₂ := Nat.mul_le_mul_right (a (f 0)) (hc 0 (Nat.zero_le _))
  rw [quot] at h₂
  have h₃ := Nat.mul_le_mul_left (c^k) (Nat.le_trans (term_mono hu) h₂)
  rw [←Nat.mul_assoc,←Nat.pow_succ] at h₃
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h₁ h₃) (positive hx)

end A211384Rounding
#print axioms A211384Rounding.Prior.binary_gain
#print axioms A211384Rounding.Prior.binary_chain
#print axioms A211384Rounding.Prior.binary_barrier
