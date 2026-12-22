import A211384Track22FinitePowerSquareNeighbor

/-!
# A count and a gap at an exact square

Every qualifying lower prime term supplies a distinct multiple
of the common divisor in a half interval. Cancellation against
the jump above p gives a product bound on the gap below p.
-/

namespace A211384Rounding.PowerLoss

variable {p i s t k b u : ℕ}

theorem stride_gap (hp : p.Prime) (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : a p+1 < 2*a s) : stride p ∣ a p - a s := by
  have h := strict_index hl
  have := positive hs.pos
  have hd := Nat.dvd_sub (stride_prime hp (by omega) he)
    (stride_common hx he hs hs₃ hl ha)
  rwa [show a p-1-(a s-1)=a p-a s by omega] at hd

theorem count_differences (D : Finset ℕ) (h : ∀ s ∈ D,
    a s < a p ∧ a p+1 < 2*a s ∧ b ∣ a p-a s) :
    2*(b*D.card) < a p-1 ∨ D = ∅ := by
  by_cases hh : D = ∅
  · exact .inr hh
  left
  have aux (S : Finset ℕ) {k : ℕ} (hs : ∀ i ∈ S, a i < a p ∧ b ∣ a p-a i)
      (hk : ∀ i ∈ S, a p-a i ≤ k) : b*S.card ≤ k := by
    induction S using Finset.induction_on_min generalizing k with
    | empty => simp
    | insert x S hi ih =>
      obtain ⟨h₁,h₂⟩ := hs x (Finset.mem_insert_self ..)
      have h₃ := hk x (Finset.mem_insert_self ..)
      have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) h₂
      have h₅ := ih (fun _ h => hs _ (Finset.mem_insert_of_mem h)) (k:=k-b) (by
        intro y hy
        obtain ⟨h₆,h₇⟩ := hs y (Finset.mem_insert_of_mem hy)
        have h₈ := strict_index (hi y hy)
        have := Nat.le_of_dvd (show 0 < a p-a x-(a p-a y) by omega) (Nat.dvd_sub h₂ h₇)
        omega)
      rw [Finset.card_insert_of_notMem (fun hx => (hi x hx).false),Nat.mul_succ]
      omega
  have hl := aux D (k:=(a p-2)/2) (fun s hs => ⟨(h s hs).1,(h s hs).2.2⟩) (by
    intro s hs
    have := h s hs
    omega)
  obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr hh
  have := h s hs
  omega

theorem stride_count (hp : p.Prime) (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (D : Finset ℕ) (hd : ∀ s ∈ D, s.Prime ∧ 3 ≤ s ∧ s < p ∧ a p+1 < 2*a s) :
    2*(stride p*D.card) < a p-1 := by
  rcases count_differences (p:=p) (b:=stride p) D (by
    intro s hs
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hd s hs
    exact ⟨strict_index h₃,h₄,stride_gap hp hx he h₁ h₂ h₃ h₄⟩) with h|h
  · exact h
  have := above hp.one_lt
  have := hp.one_lt
  simp [h];omega

theorem stride_product (hd : stride p ∣ k) :
    a (p+1) ∣ k*(a (p+1)-(a p+1)) := by
  have hh := Nat.dvd_trans (Nat.dvd_lcm_right ..) hd
  have h : a (2*(p+1)) ∣ k*(a p+1) := by
    have ht := Nat.mul_dvd_mul hh (Nat.gcd_dvd_right (a (2*(p+1))) (a p+1))
    rw [neighbor,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at ht
    exact ht
  rw [Nat.mul_sub]
  exact Nat.dvd_sub (Nat.dvd_mul_left ..)
    (Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) h)

theorem gap_product (hp : p.Prime) (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (hs₃ : 3 ≤ s) (hl : s < p)
    (ha : a p+1 < 2*a s) :
    a (p+1) ∣ (a p-a s)*(a (p+1)-(a p+1)) := by
  exact stride_product (stride_gap hp hx he hs hs₃ hl ha)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.stride_count
#print axioms A211384Rounding.PowerLoss.gap_product
