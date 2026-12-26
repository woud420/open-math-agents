import A211384Track22RecoverCostDescent

/-!
# Transferring a change at a product of scales to a single factor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- The cost of a change is measured on one of the two intervals. -/
theorem step_change (hy : x ≤ y)
    (hq : Q p y ≤ r) (h : Q p x ≠ Q p y) :
    (r+1)*a x ≤ r*a y ∨ (r+1)*a (p*x) ≤ r*a (p*y) := by
  rcases lt_or_gt_of_ne h with hh | hh
  · right
    have hu := Nat.mul_le_mul_left r (show Q p x + 1 ≤ Q p y by omega)
    have hv : (r+1)*Q p x ≤ r*Q p y := by
      rw [Nat.mul_add,Nat.mul_one] at hu
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have hb := Nat.mul_le_mul hv (term_mono hy)
    rwa [Nat.mul_assoc,Nat.mul_assoc,quot,quot] at hb
  left
  have hb := term_mono (Nat.mul_le_mul_left p hy)
  have hi := Nat.mul_le_mul_right (a x) (show Q p y + 1 ≤ Q p x by omega)
  rw [quot,Nat.add_mul,Nat.one_mul] at hi
  rw [←quot p y] at hb
  have hu := Nat.mul_le_mul_right (a y-a x) hq
  rw [Nat.mul_sub,Nat.mul_sub] at hu
  rw [Nat.add_mul,Nat.one_mul]
  have := term_mono hy
  have := Nat.mul_le_mul_left r (term_mono hy)
  have := Nat.mul_le_mul_left (Q p y) (term_mono hy)
  omega

def ScaleCap (b r w : ℕ) : Prop :=
  ∀ p i, p.Prime → p ≤ b → 1 < i → p*i ≤ w → Q p i ≤ r

theorem step_factor (hx : 1 < x) (hy : x ≤ y) (hn : k*y ≤ w)
    (hc : ScaleCap b r w) (hf : ∀ p, p.Prime → p ∣ k → p ≤ b)
    (hk : 0 < k) (hh : Q k x ≠ Q k y) :
    ∃ d, d ∣ k ∧ (r+1)*a (d*x) ≤ r*a (d*y) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hu : k=1
    · have h₁ (i) (hi : 0 < i) : Q 1 i = 1 := by
        apply Nat.eq_of_mul_eq_mul_right (positive hi)
        rw [quot,Nat.one_mul,Nat.one_mul]
      exact (hh (by rw [hu,h₁ x (by omega),h₁ y (by omega)])).elim
    obtain ⟨p,hp,d,he⟩ := prime_factor (show 1 < k by omega)
    have hd := Nat.pos_of_mul_pos_left (show 0 < p*d by omega)
    have hlt := lt_index hp.large hd
    subst k
    have hr := hc p (d*y) (prime_iff.mp hp) (hf p (prime_iff.mp hp) (Nat.dvd_mul_right ..))
      (by have := Nat.le_mul_of_pos_left y hd;omega) (by rwa [←Nat.mul_assoc])
    by_cases he : Q d x = Q d y
    · have hv : Q p (d*x) ≠ Q p (d*y) := by
        intro hs
        exact hh (by rw [q_mul hd (by omega),q_mul hd (by omega : 0 < y),he,hs])
      rcases step_change (Nat.mul_le_mul_left d hy) hr hv with h | h
      · exact ⟨d,Nat.dvd_mul_left ..,h⟩
      rw [←Nat.mul_assoc p,←Nat.mul_assoc p] at h
      exact ⟨p*d,dvd_refl _,h⟩
    obtain ⟨i,hi,hw⟩ := ih d hlt ((Nat.mul_le_mul_right y hlt.le).trans hn)
      (fun p' hp' h' => hf _ hp' (h'.trans (Nat.dvd_mul_left ..))) hd he
    exact ⟨i,hi.trans (Nat.dvd_mul_left ..),hw⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_change
#print axioms A211384Rounding.LastFall.step_factor
