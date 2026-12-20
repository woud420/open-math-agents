import A211384Track22FiniteSquareThird

/-!
# From two nearby doubling quotients to a whole prefix

When 5d/3≤D≤2d (up to rounding), bounding Q₂(d) and Q₂(D) by k bounds
Q₂ everywhere up to D by k⁴. This covers all multiples e of
15 by taking d=e/5 and D=e/3. At the boundary of Prior one
can use the two quotients separately.
-/
namespace A211384Rounding

variable {n d D k e t q : Nat}

theorem Prior.two_prefix (h : Prior n) (hd : 9≤d) (hl : 5*d≤3*D ∨ 17≤d ∧ 5*d≤3*D+4)
    (hu : D≤2*d) (hn : 2*D<n) (hk : 2≤k)
    (hs : Q 2 d≤k) (ht : Q 2 D≤k) :
    ∀ x, 0<x → x≤D → Q 2 x≤k^4 := by
  have h₁ := Nat.mul_le_mul_right (a d) hs
  have h₂ := Nat.mul_le_mul_right (a D) ht
  rw [quot] at h₁ h₂
  have h₃ := Nat.le_trans h₂ (Nat.mul_le_mul_left k (Nat.le_trans (term_mono hu) h₁))
  rw [←Nat.mul_assoc,←Nat.pow_two] at h₃
  have h₄ := Nat.pow_le_pow_left hk 2
  have low (x : Nat) (hx : 0<x) (hy : 2*x≤d+1) : Q 2 x≤k^2 := by
    by_cases he : x=1
    · subst x;rw [show Q 2 1=3 by decide];omega
    obtain ⟨m,hm,ho,hi,hj⟩ : ∃ m, 0<m ∧ ¬2∣m ∧ d≤m*x ∧ m*x≤D := by
      by_cases hh : 3*x<d
      · obtain ⟨m,hm,ho,hi,hj⟩ := odd_above hx (by omega : 0<d)
        by_cases hhh : 3*x=d-1
        · exact ⟨5,by decide,by decide,by omega,by omega⟩
        exact ⟨m,hm,ho,hi,by omega⟩
      exact ⟨3,by decide,by decide,by omega,by omega⟩
    apply Nat.le_trans (h.row (by decide : 0<2) hm (by omega : 1<x) (.inr ho) (by omega))
    apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hm hx))
    rw [quot]
    exact Nat.le_trans (term_mono (Nat.mul_le_mul_left _ hj))
      (Nat.le_trans h₃ (Nat.mul_le_mul_left _ (term_mono hi)))
  intro x hx hy
  by_cases hh : 2*x≤d+1
  · exact Nat.le_trans (low x hx hh) (Nat.pow_le_pow_right (by omega) (by decide))
  let y := (d+1)/2
  have h₅ := Nat.mul_le_mul_right (a y) (low y (by unfold y;omega) (by unfold y;omega))
  rw [quot] at h₅
  have h₆ := Nat.le_trans (term_mono (by unfold y;omega : d≤2*y))
    (Nat.le_trans h₅ (Nat.mul_le_mul_left _ (term_mono (by unfold y;omega : y≤x))))
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot,show (4:Nat)=2+2 by decide,Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans (term_mono (Nat.mul_le_mul_left _ hy))
    (Nat.le_trans h₃ (Nat.mul_le_mul_left _ h₆))

theorem Prior.two_near (h : Prior n) (hd : 9≤d) (hl : 5*d≤3*D ∨ 17≤d ∧ 5*d≤3*D+4)
    (hu : D≤2*d) (hn : 2*D<n) (hk : 2≤k)
    (hs : Q 2 d≤k) (ht : Q 2 D≤k) (he : 10≤e) (hi : e+2≤4*D) :
    a e≤e*k^(12*Nat.log 2 e) := by
  have h₁ := h.two_prefix hd hl hu hn hk hs ht
  have h₂ := Nat.pow_le_pow_left hk 4
  have h₃ : TriplingCap e (k^4) := ⟨he,by omega,fun x hx hy=>h₁ x hx (by omega)⟩
  rw [show 12*Nat.log 2 e=4*(3*Nat.log 2 e) by omega,Nat.pow_mul]
  exact h₃.total (Nat.le_refl _)

theorem Prior.fifteen (h : Prior n) (he : 45≤e) (hd : 15∣e) (hn : 2*e<n) :
    a e≤e*Q 2 e^(12*Nat.log 2 e) := by
  obtain ⟨t,rfl⟩ := hd
  have h₁ := h.row (by decide : 0<2) (by decide : 0<5) (by omega : 1<3*t)
    (.inr (by decide)) (by omega)
  have h₂ := h.row (by decide : 0<2) (by decide : 0<3) (by omega : 1<5*t)
    (.inr (by decide)) (by omega)
  rw [←Nat.mul_assoc] at h₁ h₂
  have h₃ : 2≤Q 2 (15*t) := by
    have h₄ := q_pos (by decide : 0<1) (by omega : 0<3*t)
    have h₅ := quotient_spacing (by omega : 0<3*t) (by decide : 0<1) (by decide : 1≤2)
    exact Nat.le_trans (by omega : 2≤Q 2 (3*t)) h₁
  exact h.two_near (by omega : 9≤3*t) (.inl (by omega : 5*(3*t)≤3*(5*t)))
    (by omega) (by omega) h₃ h₁ h₂ (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.two_prefix
#print axioms A211384Rounding.Prior.two_near
#print axioms A211384Rounding.Prior.fifteen
