import A211384Track21InteriorDyadic

/-!
# A constant quotient on the long final part of an aligned interval

If an odd factor s of the width is supported on primes dividing l+1,
the multiplier l*s+1 is odd. It gives the lower bound for every divisor
of l, including even divisors. Monotonicity gives the rest.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem divisor_plateau (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=s*d) (ho : ¬2∣s) (hf : ∀ r, r.Prime → r∣s → r∣l+1)
    (hr : r∣l) (hi : (l*s+1)*d≤ i) (hj : i≤q-1) :
    mult r i = mult r d := by
  obtain ⟨hd,_,g,hg,_⟩ := reduced_width h he ht ho hf
  have hl := g.height
  have hr₀ := Nat.pos_of_dvd_of_pos hr h.size
  have hr₁ := Nat.le_of_dvd h.size hr
  have h₀ : p-1≤(l*s+1)*d := by rw [h.cofactor.1,ht,add_mul,one_mul,mul_assoc];omega
  have h₁ := h.monotone hr₁ (h₀.trans hi) hj (by omega)
  rw [h.row_at_right he hr,←hg r (.inl hr)] at h₁
  refine le_antisymm h₁ ?_
  by_cases hu : 2∣l
  · have h₂ := dvd_mul_of_dvd_left hu s
    have h₃ : r*(l*s+1)*d< n := by
      rw [mul_assoc]
      have h₄ := Nat.mul_le_mul hr₁ (hi.trans (hj.trans (Nat.sub_le ..)))
      rw [←h.second] at h₄
      have := h.bad.1
      omega
    have h₅ := mono_product he hr₀ g.width (show 0<l*s+1 by omega) (.inr (by omega)) h₃
    exact h₅.trans (h.monotone hr₁ h₀ hi (by omega))
  exact (hg r (.inl hr)).trans_le
    (h.odd_row he hr (fun hu' => hu (hu'.trans hr)) (h₀.trans hi) hj).symm.le

theorem interior_plateau (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1)
    (hr : r∣l) (hi : l*(l+1)+1≤ i) (hj : i≤(l+1)^2) :
    mult r (i*d) = mult r d ∧ mult (r*i) d = mult r d*mult i d := by
  have h₀ := divisor_plateau h he ht ho (fun _ _ hu => hu) hr
    (Nat.mul_le_mul_right d hi) (by rw [h.cofactor.2.1,ht,←mul_assoc,←sq];exact Nat.mul_le_mul_right d hj)
  have hd := Nat.pos_of_mul_pos_left (show 0<(l+1)*d by rw [←ht];exact Nat.sub_pos_of_lt h.order)
  refine ⟨h₀,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pos _ hd)
  rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,←h₀,←mult_eq]

end A211384Track20
#print axioms A211384Track20.divisor_plateau
#print axioms A211384Track20.interior_plateau
