import A211384Track22FiniteOrbitHalf

/-!
# A tripling estimate using only the number of prime divisors in the window
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_three_modulus (hx : w<x) (hw : 1<w) (hl : x≤3*w)
    (hc : OrbitCount w k) : modulus x≤a w^(2*k+3) := by
  have hx' : 0<x := by omega
  have hh : modulus x∣a ((x+1)/2)*∏ r∈x.primeFactors.erase 2, a (x/r) := by
    by_contra! hm
    obtain ⟨r,i,hr,he,hv⟩ := missing_modulus hm
    have hp := hr.large
    have hi : x/r=i := by rw [he,Nat.mul_div_cancel_left _ (by omega)]
    by_cases h₂ : r=2
    · subst r
      exact hv (Nat.dvd_mul_right_of_dvd (by rw [show (x+1)/2=i by omega]) _)
    have hm : r∈x.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨i,he⟩,by omega⟩
    rw [←hi] at hv
    exact hv (Nat.dvd_mul_left_of_dvd (Finset.dvd_prod_of_mem (fun r=>a (x/r))
      (Finset.mem_erase.mpr ⟨h₂,hm⟩)) _)
  have ht : ∀ r∈x.primeFactors.erase 2, 0<x/r ∧ x/r≤w := by
    intro r hr
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨hr,hv,_⟩ := Nat.mem_primeFactors.mp hr
    have hg := Nat.mul_div_cancel' hv
    have := hr.two_le
    have := Nat.mul_le_mul_right (x/r) (by omega : 3≤r)
    exact ⟨Nat.pos_of_mul_pos_left (by omega : 0<r*(x/r)),by omega⟩
  have hw' := positive (by omega : 0<w)
  have he := orbit_half hw (by omega : (x+1)/2≤2*w) hc
  apply Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (positive (by omega))
    (Finset.prod_pos fun r hr=>positive (ht r hr).1)) hh)
  apply Nat.le_trans (Nat.mul_le_mul he (Finset.prod_le_prod' (fun r hr=>term_mono (ht r hr).2)))
  rw [Finset.prod_const,←Nat.pow_add]
  have hu := le_trans (show (x.primeFactors.erase 2).card≤x.primeFactors.card from Finset.card_erase_le) (hc x hx hl)
  exact Nat.pow_le_pow_right hw' (by omega)


theorem orbit_three_bound (hw : 3≤w) (hc : OrbitCount w k) :
    a (3*w)≤a w^(2*k+8) := by
  have hy := positive (by omega : 0<w)
  have h₁ := face_window_fee (b:=a w^(2*k+3)) (by omega) (by omega : w≤3*w)
    (fun _ hd he=>orbit_three_modulus hd (by omega) he hc)
  have h₂ := above (by omega : 1<w)
  have h₃ : 3*w≤a w^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₄ := Nat.le_self_pow (by omega : 2*k+3≠0) (a w)
  have h₅ := Nat.mul_le_mul_right (a w^(2*k+3)) h₃
  rw [←Nat.pow_add] at h₅
  exact le_trans h₁ (le_trans (le_trans (by
    have ht := Nat.mul_le_mul_right (a w^(2*k+3)) (by omega : 3*w-w+1≤3*w)
    rw [Nat.succ_mul] at ht
    omega : _≤3*w*a w^(2*k+3)) h₅) (Nat.pow_le_pow_right hy (by omega)))

end A211384Rounding
#print axioms A211384Rounding.orbit_three_modulus
#print axioms A211384Rounding.orbit_three_bound
