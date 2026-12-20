import A211384Track22FiniteSpanGridRatio

/-!
# Adaptive prime powers and the number of primes where they exceed the base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat}

def spanSlice (B r : Nat) := r^(Nat.log r (B-1)+1)

theorem span_slice_bounds (hr : 1<r) (hb : 1<B) :
    B≤spanSlice B r ∧
    (∀ d : Nat, r^d<spanSlice B r → r^d<B) ∧
    (B≤r → spanSlice B r=r) := by
  have h₀ := Nat.lt_pow_succ_log_self hr (B-1)
  have h₁ := Nat.pow_log_le_self r (by omega : B-1≠0)
  rw [Nat.succ_eq_add_one] at h₀
  unfold spanSlice
  refine ⟨by omega,?_,?_⟩
  · intro d hd
    have h₂ : d≤Nat.log r (B-1) := Nat.le_of_not_lt fun he=>
      Nat.not_lt_of_ge (Nat.pow_le_pow_right (by omega) he) hd
    have := Nat.le_trans (Nat.pow_le_pow_right (by omega) h₂) h₁
    omega
  intro hr'
  have h₂ : Nat.log r (B-1)=0 := by
    by_contra h
    have := Nat.le_self_pow h r
    omega
  rw [h₂,Nat.zero_add,Nat.pow_one]

def spanVisible (x B i : Nat) :=
  x.primeFactors.filter (fun r=>spanSlice B r∣x/i)

def spanHidden (x B i : Nat) :=
  x.primeFactors.filter (fun r=>¬spanSlice B r∣x/i)

def spanShort (x B : Nat) := x.primeFactors.filter (fun r=>r<B)

theorem span_short_bound (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*(B^spanGridDepth z)^4≤q)
    (hb : 1<B) (hx : x∣z) :
    (spanShort x B).card≤spanGridDepth z := by
  let S := (spanShort x B).erase 2
  have hm : 0<spanGridDepth z := by unfold spanGridDepth;omega
  have ht : 2≤B^spanGridDepth z := Nat.le_trans hb (Nat.le_self_pow hm.ne' _)
  have he : ∀ r∈S, Factor z r ∧ 2<r ∧ r≤B := by
    intro r hr
    obtain ⟨hr',hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨hr,hr''⟩ := Finset.mem_filter.mp hr
    have h₀ := Nat.mem_primeFactors.mp hr
    have := h₀.1.two_le
    exact ⟨⟨prime_iff.mpr h₀.1,Nat.dvd_trans h₀.2.1 hx⟩,by omega,by omega⟩
  have h₀ := h.span_grid_medium hz hs hf hh hd hq ht he (Nat.le_self_pow (by decide) _)
  have h₁ : spanShort x B ⊆ insert 2 S := by
    intro p hp
    by_cases hh : p=2
    · exact Finset.mem_insert.mpr (.inl hh)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨hh,hp⟩))
  exact Nat.le_trans (Nat.le_trans (Finset.card_le_card h₁) (Finset.card_insert_le ..)) h₀

end A211384Rounding
#print axioms A211384Rounding.span_slice_bounds
#print axioms A211384Rounding.span_short_bound
