import A211384Track22MixedStretch

/-!
# The predecessor test with a variable common factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem mixed_gap (ht : 100≤t) (hs : ∀ y z, t≤y → y+4≤z → z≤2*y → 2*z<n → Q 2 y≤b → Q 2 z≤b → False)
    (hu : 20≤u)
    (hp : 1<p) (hp' : 2*t≤u*p) (hq : IsPrime q) (hl : p<q) (hh : q≤6*p)
    (hq' : Q 2 (u*q)≤b) (hn : 2*(u*q)<n) (hc : Q 2 (u*p)≤b) (hd : 3∣u*q-1)
    (hf : Q 2 ((u*q-1)/3)≤b) : False := by
  have h₁ := Nat.mul_le_mul_left u (by omega : p+1≤q)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.mul_le_mul_left u hh
  rw [Nat.mul_left_comm u 6] at h₂
  have h₄ := Nat.mul_le_mul_right p hu
  have hi : 2*(u*p)<u*q := Nat.lt_of_not_ge fun he =>
    hs _ _ (by omega) (by omega) he hn hc hq'
  have hv : u*q=3*((u*q-1)/3)+1 := by omega
  rw [Nat.mul_comm u q] at hv
  rcases tri_away hu hq (by omega : 1<p) hv with hd'|hd'
  · rw [Nat.mul_comm q u,Nat.mul_comm p u] at hd'
    exact hs _ _ (by omega) hd' (by omega) (by omega) hf hc
  rw [Nat.mul_comm q u,Nat.mul_comm p u] at hd'
  exact hs _ _ (by omega) hd' (by omega) (by omega) hc hf

theorem mixed_close (ht : 100≤t)
    (hs : ∀ y z, t≤y → y+4≤z → z≤2*y → 2*z<n → Q 2 y≤b → Q 2 z≤b → False)
    (hu : 20≤u) (hp : 1<p) (hp' : 2*t≤u*p) (hq : IsPrime q) (hl : p<q) (hh : q≤6*p)
    (h₁ : Q 2 (u*q)≤b) (h₂ : Q 2 (u*p)≤b)
    (h₃ : Q 2 (11*(u*q))≤b) (h₄ : Q 2 (11*(u*p))≤b)
    (hn : 22*(u*q)<n) (ha : Q 2 (u*q-1)≤b) (hb : Q 2 (11*(u*q)-1)≤b)
    (h : Prior n) (ho : ¬3∣u*q) : False := by
  have h₅ := Nat.mul_le_mul_right q hu
  by_cases hr : 3∣u*q-1
  · exact mixed_gap ht hs hu hp hp' hq hl hh h₁ (by omega) h₂ hr
      (h.low_div hr (by decide) (by omega) (by omega) ha)
  have hr' : 3∣11*(u*q)-1 := by
    have he : u*q%3=2 := by omega
    exact ⟨11*(u*q/3)+7,by omega⟩
  have hv := h.low_div hr' (by decide) (by omega) (by omega) hb
  rw [←Nat.mul_assoc] at h₃ h₄ hr' hv
  exact mixed_gap ht hs (by omega : 20≤11*u) hp (by rw [Nat.mul_assoc];omega) hq hl hh h₃
    (by rw [Nat.mul_assoc];omega) h₄ hr' hv


end A211384Rounding
#print axioms A211384Rounding.mixed_gap
#print axioms A211384Rounding.mixed_close
