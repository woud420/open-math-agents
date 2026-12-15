import A211384ScaleOrigin

/-!
# Packing starts of constant doubling intervals

The indices where the doubling quotient falls to two are sparse.
A dyadic interval contains at most two such starts. If a second
start occurs, all earlier doubling quotients between the two are
either two or three, in nondecreasing order.
-/

namespace A211384Scale
open Filter Finset OMA.S_oeis_a211384 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {x y z : ℕ}

theorem Fall.rise (h : Fall x) (hx : 0<x) : 3*a (x-1)<2*a x :=
  h.2.trans_lt ((increasing (by omega : 2*(x-1)<2*x)).trans_eq h.1)

theorem Fall.third (hx : Fall x) (hy : Fall y) (hz : Fall z)
    (hxy : x<y) (hyz : y<z) : 2*x<z := by
  have h₀ := hy.rise (by omega)
  have h₁ := hz.rise (by omega)
  have h₂ := increasing.monotone (by omega : x≤y-1)
  have h₃ := increasing.monotone (by omega : y≤z-1)
  by_contra! hh
  have h₄ := (increasing.monotone hh).trans hx.1.le
  omega

theorem dyadic {s : Finset ℕ} {N : ℕ}
    (hs : ∀ i ∈ s, N ≤ i ∧ i ≤ 2*N ∧ Fall i) : #s ≤ 2 := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  let t := s.min' he
  have ht : t ∈ s := min'_mem _ he
  have hb : #(s.erase t) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi' : t < i := min'_lt_of_mem_erase_min' _ he hi
    have hj' : t < j := min'_lt_of_mem_erase_min' _ he hj
    obtain ⟨h₁,_,h₂⟩ := hs t ht
    obtain ⟨_,h₃,h₄⟩ := hs i (mem_erase.mp hi).2
    obtain ⟨_,h₅,h₆⟩ := hs j (mem_erase.mp hj).2
    rcases lt_trichotomy i j with h|h|h
    · have := h₂.third h₄ h₆ hi' h
      omega
    · exact h
    have := h₂.third h₆ h₄ hj' h
    omega
  rw [card_erase_of_mem ht] at hb
  omega

theorem count (N : ℕ) {s : Finset ℕ}
    (hs : ∀ i ∈ s, 1 ≤ i ∧ i ≤ N ∧ Fall i) : #s ≤ 2*Nat.log 2 N := by
  induction N using Nat.strong_induction_on generalizing s with
  | h N ih =>
    by_cases h : N<2
    · have h₀ : s=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨h₀,h₁,h₂⟩ := hs i hi
        have hx : i=1 := by omega
        exact (by decide : a (2*1)≠2*a 1) (hx ▸ h₂.1)
      simp [h₀]
    have h₀ := ih (N/2) (by omega) (s:=s.filter fun i => i ≤ N/2)
      (fun i hi => by
        obtain ⟨hi,hi'⟩ := mem_filter.mp hi
        exact ⟨(hs _ hi).1,hi',(hs _ hi).2.2⟩)
    have h₁ : #(s.filter fun i => ¬ i ≤ N/2) ≤ 2 := by
      apply dyadic (N:=N/2+1)
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨_,h₂,h₃⟩ := hs _ hi
      exact ⟨by omega,by omega,h₃⟩
    have h₂ := card_filter_add_card_filter_not (s:=s) (fun i => i ≤ N/2)
    have h₃ := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1 ≤ N)
    rw [Nat.log_div_base] at h₀
    omega

theorem Fall.pair (hx : Fall x) (hy : Fall y) (hxy : x<y) (hyx : y≤2*x) :
    3*a (y-1)<4*a x ∧ a (2*(y-1))=3*a (y-1) ∧
    ∀ t : ℕ, x≤t → t<y → 2≤mult 2 t ∧ mult 2 t≤3 := by
  have h₀ := (increasing.monotone hyx).trans hx.1.le
  have h₁ := (increasing (by omega : 2*(y-1)<2*y)).trans_eq hy.1
  have h₂ := hy.rise (by omega)
  have hh (t : ℕ) (ht : x≤t) (ht' : t<y) : 2≤mult 2 t ∧ mult 2 t≤3 := by
    refine ⟨mult_lower (by omega) _,?_⟩
    have h₃ := increasing.monotone ht
    have h₄ := (increasing (by omega : 2*t<2*y)).trans_eq hy.1
    rw [mult_eq 2 t] at h₄
    by_contra! h
    have := Nat.mul_le_mul_right (a t) (show 4≤mult 2 t by omega)
    omega
  have h₃ := Nat.mul_le_mul_right (a (y-1)) (hh (y-1) (by omega) (by omega)).2
  rw [←mult_eq] at h₃
  exact ⟨by omega,le_antisymm h₃ hy.2,hh⟩

theorem Fall.monotone_between (hx : Fall x) (hy : Fall y) (hxy : x<y) (hyx : y≤2*x)
    {i j : ℕ} (hi : x ≤ i) (hij : i≤j) (hj : j<y) :
    mult 2 i ≤ mult 2 j := by
  have h₀ := (hx.pair hy hxy hyx).2.2
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ij =>
    apply (ij (by omega)).trans
    by_contra! hh
    have h₁ := h₀ j (by omega) (by omega)
    have h₂ := h₀ (j+1) (by omega) hj
    have hf : Fall (j+1) := by
      unfold Fall
      rw [Nat.add_sub_cancel,mult_eq 2 (j+1),mult_eq 2 j,show mult 2 (j+1)=2 by omega,
        show mult 2 j=3 by omega]
      exact ⟨rfl,le_rfl⟩
    exact (hx.third hf hy (by omega) hj).not_ge hyx

end A211384Scale
#print axioms A211384Scale.count
#print axioms A211384Scale.Fall.pair
#print axioms A211384Scale.Fall.monotone_between
