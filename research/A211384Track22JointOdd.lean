import A211384Track22JointFiveAll

/-!
# Odd multiples of three or five at a first binary decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.joint_odd (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → ¬2∣q*z → (3∣q*z ∨ 5∣q*z) →
      a (q*z)≤c*modulus (q*z) → q*z<w := by
  obtain ⟨u,hu⟩ := hg.joint_three_all b c
  obtain ⟨v,hv⟩ := hg.joint_five_all b c
  refine ⟨3*u+5*v,?_⟩
  intro q z h hb ho hd hm
  have he := h.joint_all (fun hh => ho (Nat.dvd_trans hh (Nat.dvd_mul_left ..))) hb
  have hh := h.before
  rw [Nat.mul_assoc] at hh
  by_cases hs : 3∣q*z
  · obtain ⟨x,hx⟩ := hs
    rw [hx] at ho hm hh he ⊢
    have := hu _ hh (by omega) he hm
    omega
  obtain ⟨x,hx⟩ := hd.resolve_left hs
  rw [hx] at ho hs hm hh he ⊢
  have := hv _ hh (by omega) (by omega) he hm
  omega

theorem AboveTwo.joint_odd_reset (hg : AboveTwo) (k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → 3≤z → z≤k → ¬2∣z → (3∣z ∨ 5∣z) →
      share p q z (a (z-1)+2) → (test p q z).fits (proposal a z 1 z) → p*q*z<w := by
  obtain ⟨u,hu⟩ := hg.triples.peak_finite k
  obtain ⟨v,hv⟩ := hg.joint_odd (a (2*k)) 1
  refine ⟨u+2*v,?_⟩
  intro p q z h hp hz hk ho hd hs hf
  by_cases hh : p*q*z<u
  · omega
  obtain ⟨rfl,_,hb⟩ := hu _ _ _ h hp hk (by omega)
  have hq := h.pair.odd.resolve_left (by decide)
  have ha := offset_not_even (odd_prime_not_even h.pair.right (by omega)) ho
  have hi := hv _ _ h hb ha (hd.imp (fun h => Nat.dvd_mul_left_of_dvd h q)
    (fun h => Nat.dvd_mul_left_of_dvd h q))
    (by rw [Nat.one_mul];exact Nat.le_of_eq ((h.crossing hz).triple_reset hs hf).2.2.2)
  rw [Nat.mul_assoc]
  omega

theorem AboveTwo.joint_odd_previous (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ q z, Peak 2 q z → Q 2 z≤b → ¬2∣q*z → (3∣q*z ∨ 5∣q*z) →
      w≤q*z → Q 2 (q*z-1)≤Q 2 (q*z) := by
  obtain ⟨w,hw⟩ := hg.joint_odd b b
  refine ⟨w+3,?_⟩
  intro q z h hb ho hd hl
  apply Nat.le_of_not_lt
  intro he
  have hu := step_small (by omega : 3≤q*z) (Nat.le_refl _) he
  have hi := hw _ _ h hb ho hd (Nat.le_trans hu
    (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt h.loss) hb)))
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.joint_odd
#print axioms A211384Rounding.AboveTwo.joint_odd_reset
#print axioms A211384Rounding.AboveTwo.joint_odd_previous
