import A211384Track22FiniteTieForceWeight

/-!
# The omitted full prime powers divide the square of three times the source
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieAllowed (p x r : Nat) : Prop :=
  r≠p ∧ (p≠2 ∨ 5≤tieHalf x r)

instance tieDecide (p x r : Nat) : Decidable (tieAllowed p x r) := by
  unfold tieAllowed
  infer_instance

def tiePaid (p x i : Nat) :=
  x.primeFactors.filter (fun r=>tieAllowed p x r ∧ i∣x/tieHalf x r)

def tieOwed (p x i : Nat) :=
  x.primeFactors.filter (fun r=>¬(tieAllowed p x r ∧ i∣x/tieHalf x r))

theorem tie_owed_missing (hi : i∣x) (hh : ¬a (p*i)∣a x)
    (hr : r∈tieOwed p x i) : r^x.factorization r∣(3*i)^2 := by
  obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hr
  have h₁ := Nat.mem_primeFactors.mp ht
  have h₂ := tie_half_bounds ht
  have h₃ := h₁.1.two_le
  by_cases he : i∣x/tieHalf x r
  · have hx : r≠p := by
      rintro rfl
      have hs : r∣tieHalf x r := by
        rw [tieHalf]
        have hu := h₁.1.factorization_pos_of_dvd h₁.2.2 h₁.2.1
        have hv := Nat.pow_dvd_pow r (show 1≤(x.factorization r+1)/2 by omega)
        rwa [Nat.pow_one] at hv
      apply hh
      apply divides
      apply Nat.dvd_trans (Nat.mul_dvd_mul hs he)
      rw [Nat.mul_div_cancel' h₂.2.1]
    have hu : ¬(p≠2 ∨ 5≤tieHalf x r) := fun hu=>hn ⟨⟨hx,hu⟩,he⟩
    have ht' : r=3 := by
      have hr : r≠4 := by intro hv;rw [hv] at h₁;exact (by decide : ¬Nat.Prime 4) h₁.1
      omega
    have hr' : x.factorization r≤2 := by
      by_contra! hg
      have hv := Nat.pow_le_pow_right h₁.1.pos hg
      have hv' := Nat.pow_le_pow_left (show tieHalf x r≤4 by omega) 2
      have hh' := Nat.le_trans hv (Nat.le_trans h₂.2.2 hv')
      rw [ht'] at hh';omega
    apply Nat.dvd_trans (Nat.pow_dvd_pow r hr')
    rw [ht',Nat.mul_pow]
    exact Nat.dvd_mul_right ..
  rw [Nat.mul_pow]
  exact Nat.dvd_trans (tie_half_missing ht hi he) (Nat.dvd_mul_left ..)

end A211384Rounding
#print axioms A211384Rounding.tie_owed_missing
