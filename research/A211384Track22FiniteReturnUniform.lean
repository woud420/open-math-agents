import A211384Track22FiniteReturnRatio

/-!
# Unbounded separation from every bounded cofactor, uniformly in both primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_separate_uniform (b c : Nat) :
    ∃ t, ∀ p q z x, Peak p q z → t≤z → 0<x → x≤b → x∣q*z →
      c*Q p x<Q p z := by
  obtain ⟨u,hu⟩ := uniform_quotients (c*a (24*b))
  refine ⟨30*b+6*u+1,?_⟩
  intro p q z x h hz hx hb hd
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hl (k : Nat) (hk : k≤24) : c*Q k x≤c*a (24*b) := by
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (positive hx))
      (by rw [quot];exact term_mono (Nat.mul_le_mul hk hb))
  by_cases hh : p≤24
  · have ht := Nat.mul_le_mul_right z (Nat.mul_le_mul hp hq)
    exact Nat.lt_of_le_of_lt (hl p hh)
      (hu _ p z h.before hp (by omega) (by omega))
  obtain ⟨w,hw⟩ := hd
  have hq' : 30≤w := by
    apply Nat.le_of_not_lt
    intro he
    have hv := Nat.mul_le_mul hb he.le
    rw [←hw,Nat.mul_comm b] at hv
    have := Nat.le_mul_of_pos_left z (by omega : 0<q)
    omega
  have hn : Prior (p*w*x) := by
    rw [Nat.mul_assoc,Nat.mul_comm w x,←hw,←Nat.mul_assoc];exact h.before
  apply Nat.lt_of_le_of_lt _ h.loss
  apply Nat.le_of_not_lt
  intro hm
  rw [hw,Nat.mul_comm x] at hm
  obtain ⟨y,h₁,h₂,h₃⟩ := hn.return_six_ratio hx (by omega) hq' hm.le
  have h₄ := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<p)) h₁
  rw [Nat.mul_comm w,←hw] at h₄
  rw [←Nat.mul_assoc p] at h₂
  have := Nat.le_mul_of_pos_left z (by omega : 0<q)
  exact Nat.not_lt_of_ge (Nat.le_trans (hl 6 (by decide))
    (hu _ 3 y hn (by decide) (by omega) (by omega)).le) h₃

theorem return_freeze_uniform (b : Nat) :
    ∃ w, ∀ p q z, Widest p q z → Peak p q z → 27≤z → w≤z →
      ¬Nat.Prime z → p≤q → hasPower (Q p z) →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      b*q≤z ∧ a b*Q p z≤a (z-1) := by
  obtain ⟨w,hw⟩ := return_separate_uniform b 1
  refine ⟨w,?_⟩
  intro p q z hs h hz hw' hc hi hu ht hf
  obtain ⟨r,x,hr,hn,hl,hx,he,hy,_⟩ := hs.attained h
    (fun hh=>hc (prime_iff.mp hh)) hu (h.step_resets (by omega) (by omega) ht hf).2.1
  have hd : x∣q*z := by rw [he,←Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have hv : b≤x := by
    apply Nat.le_of_not_lt
    intro hv
    have hh := hw _ _ _ _ h hw' (by omega) hv.le hd
    rw [Nat.one_mul,hy] at hh
    omega
  have ha := Nat.mul_lt_mul_of_pos_right (by omega : p<r) (by omega : 0<x)
  constructor
  · rw [he,Nat.mul_comm b];exact Nat.mul_le_mul hl hv
  rw [←hy,Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hv))
  rw [quot]
  exact term_mono (by omega)

end A211384Rounding
#print axioms A211384Rounding.return_separate_uniform
#print axioms A211384Rounding.return_freeze_uniform
