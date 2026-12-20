import A211384Track22FiniteSpanGridCeiling

/-!
# A close pair and an admissible shift among the small primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l : Finset Nat}

theorem SpanGrid.close (h : SpanGrid z B m l) (hz : 27≤z)
    (hh : a (z-1)<2*(Q 2 z+1)) :
    ∃ p r, SpanFriend z p r ∧ p<r ∧ SpanActive z p l ∧ SpanActive z r l := by
  by_contra! hn
  have h₁ : ∀ i∈l, ∀ j∈l, i<j → 2*i≤j := by
    intro i hi j hj hl
    by_contra! ha
    obtain ⟨p,r,hf,hi',hj'⟩ := span_sheet_friend hz (h.removed hi) (h.removed hj) hl ha
    have hp : SpanActive z p l := ⟨i,hi,hi'⟩
    have hr : SpanActive z r l := ⟨j,hj,hj'⟩
    have := hf.2.2.2.2.1
    by_cases he : p<r
    · exact hn _ _ hf he hp hr
    exact hn _ _ hf.symm (by omega) hr hp
  have h₂ := Nat.le_trans h.paid (span_project_chain h.bound h₁ (by have := h.low;omega))
  have := above (by omega : 1<z-1)
  omega

theorem SpanLocal.without (h : SpanLocal z (B^2) 2) (hf : SpanFriend z p r)
    (hz : 27≤z) (hl : SpanGrid z B m l) (hx : x∈l) (hi : z=p*x) :
    ∀ i∈l.erase x, ∀ j∈l.erase x, i<j → 2*i≤j := by
  intro i hi' j hj hu
  by_contra! hh
  obtain ⟨hi',hi''⟩ := Finset.mem_erase.mp hi'
  obtain ⟨hj,hj'⟩ := Finset.mem_erase.mp hj
  obtain ⟨t,u,hf',ht,hu'⟩ := span_sheet_friend hz (hl.removed hi'') (hl.removed hj') hu hh
  have hp' := hf.2.2.1
  rcases h.unique hf hf' (hl.limit hx hi) (hl.limit hi'' ht) with ⟨e,_⟩|⟨_,e⟩
  · exact hi' (Nat.mul_left_cancel (by omega : 0<p) (by rw [←hi,←e,←ht]))
  exact hj (Nat.mul_left_cancel (by omega : 0<p) (by rw [←hi,←e,←hu']))


theorem SpanLocal.shift (h : SpanLocal z (B^2) 2) (hp : Prior n) (hn : z≤n)
    (hz : 27≤z) (hl : SpanGrid z B d l) (hh : SpanFriend z p r)
    (hs : SpanShiftable p) (ht : ¬3∣z) (he : SpanActive z p l) :
    Q 2 z*7≤a (z-1) := by
  obtain ⟨i,hi',hi⟩ := he
  have hp' := hh.2.2.1
  have hd' := hl.floor
  have hd'' := hl.low
  have hi'' := (hl.bound _ hi').1
  obtain ⟨m,hm,ho,hm',hm''⟩ := hs
  have h₁ := Nat.mul_le_mul_right i hm'
  have h₂ := Nat.mul_lt_mul_of_pos_right hm'' (by omega : 0< i)
  rw [Nat.mul_assoc,←hi,Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc,←hi] at h₂
  have h₃ := hp.scale twoPrime (by omega : 1< i) hm (.inr ho) (by omega)
  have h₄ : ∀ j∈l.erase i,j≥d ∧ 2*j≤m*i := by
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).2
    obtain ⟨s,fs,hs,hj''⟩ := hl.removed hj'
    have hs' : s≠3 := by intro h;subst s;exact ht ⟨j,hj''⟩
    have hs'' := fs.large
    have hs''' := lane_small_prime fs (by omega)
    have := Nat.mul_le_mul_right j (by omega : 5≤s)
    exact ⟨(hl.bound _ hj').1,by omega⟩
  have h₅ := span_project_chain h₄ (h.without hh hz hl hi' hi) (by omega)
  apply Nat.le_trans hl.paid
  rw [←Finset.mul_prod_erase _ _ hi',Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul h₃ h₅) (by rw [quot];exact term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.SpanGrid.close
#print axioms A211384Rounding.SpanLocal.without
#print axioms A211384Rounding.SpanLocal.shift
