import A211384Track22FiniteGreedyOriginWideRun

/-!
# Allocating a doubling quotient and the complete covering product above the side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_wide_across (hz : 1<z) (hp : 0<p) (he : 2*d+5≤p) :
    ∃ i,0< i ∧ ¬2∣i ∧ p*z≤ i*(2*(z-1)) ∧
      d*((4*i+1)+1)*(z-1)<p*p*z := by
  obtain ⟨i,hi,ho,ha,hb⟩ := odd_above (by omega : 0<2*(z-1)) (by positivity : 0<p*z)
  refine ⟨i,hi,ho,ha,?_⟩
  have h₁ : ((4*i+1)+1)*(z-1)≤2*(p*z)+10*z := by
    rw [Nat.mul_left_comm] at hb
    rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_assoc]
    omega
  have h₂ : d*(2*p+10)<p*p := by
    nlinarith only [Nat.mul_le_mul he he,Nat.mul_le_mul_left d he]
  rw [Nat.mul_assoc d]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ h₁) ?_
  exact lt_of_eq_of_lt (by ring) (Nat.mul_lt_mul_of_pos_right h₂ (by omega))

theorem Peak.origin_wide_across (h : Peak p p z) (hz : 27≤z)
    (f : Nat → Nat) (hu : ∀ i∈z.primeFactors,0<f i)
    (he : 2*(∏ i∈z.primeFactors,f i)+5≤p) :
    (∏ i∈z.primeFactors,Q (f i) (z-1))*Q 2 (2*(z-1))*a (p*z)≤a (p*p*z) := by
  have hp := h.pair.left.large
  obtain ⟨i,hi,ho,ha,hb⟩ := A211384Rounding.origin_wide_across (by omega : 1<z) (by omega) he
  have ht := h.before.origin_wide_run (by omega : 1<z-1) z.primeFactors f hu
    (by omega : 0<4*i+1) (by omega) le_rfl hb
  have hl : 2*(i*(2*(z-1)))<p*p*z := by
    have : 0<∏ i∈z.primeFactors,f i := Finset.prod_pos hu
    refine lt_of_le_of_lt (Nat.le_trans ?_ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ this))) hb
    rw [Nat.mul_left_comm i,Nat.succ_mul (4*i+1),Nat.succ_mul (4*i),Nat.mul_assoc 4]
    omega
  have hh := Nat.mul_le_mul (h.before.row (by decide : 0<2) hi (by omega : 1<2*(z-1))
    (.inr ho) hl) (term_mono ha)
  rw [quot] at hh
  rw [Nat.mul_assoc]
  apply le_trans _ (le_trans ht (term_mono hb.le))
  apply Nat.mul_le_mul_left
  refine le_trans hh (term_mono ?_)
  rw [Nat.mul_left_comm i,Nat.succ_mul (4*i),Nat.mul_assoc 4]
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_wide_across
#print axioms A211384Rounding.Peak.origin_wide_across
