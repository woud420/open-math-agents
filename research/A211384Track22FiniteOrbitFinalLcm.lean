import A211384Track22FiniteOrbitFinalSupport

/-!
# A pair below the threshold carrying the entire remaining quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_final_lcm (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hl : t*a (z-1)<a (z-1)^(i-2)) :
    ∃ r∈z.primeFactors,∃ s∈z.primeFactors,r<s ∧ s<q ∧ r*s<2*q ∧
      Q q z∣t*Nat.lcm (cofaceFree q z (z/r)) (cofaceFree q z (z/s)) := by
  have hv := positive (by omega : 0<z-1)
  have hx := Nat.zero_lt_of_lt h.pair.right.large
  obtain ⟨S,hS,h₁,h₂⟩ := orbit_final_support h.pair.right (by omega : 0<z)
    (h.step_resets (by omega) (by omega) hs hf).2.2 (residual_dvd _ t)
  have h₃ := le_trans h₁ hd
  have h₄ := Finset.Subset.trans hS (Finset.erase_subset _ _)
  have hd' : Q q z∣t*S.lcm (fun r=>cofaceFree q z (z/r)) := by
    rw [Nat.mul_comm]
    exact (residual_spec (q_pos hx (by omega : 0<z))).mp h₂
  have h₅ : Q q z∣t*(∏ r∈S,cofaceFree q z (z/r)) :=
    Nat.dvd_trans hd' (Nat.mul_dvd_mul_left _ (Finset.lcm_dvd fun _ hr=>Finset.dvd_prod_of_mem _ hr))
  have h₆ := lt_of_le_of_lt (Nat.mul_le_mul_left t (Nat.pow_le_pow_right hv
    (show S.card-1≤1 by omega))) (by rw [Nat.pow_one];exact hl)
  have h₇ : 1< i-2 := Nat.lt_of_not_ge fun hh'=>not_lt_of_ge (le_trans
    (by simpa using Nat.pow_le_pow_right hv hh') (Nat.le_mul_of_pos_left _ ht)) hl
  obtain ⟨r,hr,s,hs',hr₀,hs₀⟩ := h.orbit_trim_sparse hz hs hf hh
    (by omega : 2≤ i) (by omega) (by omega) (by omega)
    h₄ (fun hv=> (Finset.mem_erase.mp (hS hv)).1 rfl) ht h₅ h₆
  have hc : ({r,s} : Finset Nat)⊆S := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
  have he := Finset.eq_of_subset_of_card_le hc (by rw [Finset.card_pair hr₀.ne];exact h₃)
  rw [←he,Finset.lcm_insert,Finset.lcm_singleton,normalize_eq] at hd'
  refine ⟨r,h₄ hr,s,h₄ hs',hr₀,hs₀,?_,hd'⟩
  by_contra! hm
  have ha := h.orbit_final_cover hi hp hq hw (h₄ hr) (h₄ hs') hr₀ hs₀ hm
  have hb := orbit_trim_cover hx (by omega) h₄ h₅ ht
  rw [←he,Finset.prod_pair hr₀.ne] at hb
  have hj := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hj
  have hk := orbit_trim_family hv (positive (Nat.mul_pos hx (by omega))) (by omega) hj.le ha hb
  rw [he] at hk
  have hu := le_trans (Nat.le_mul_of_pos_right _ (orbit_trim_gcd_pos hx h₄)) hk
  apply not_lt_of_ge (le_trans _ (Nat.mul_le_mul_right _ hu)) hl
  rw [←Nat.pow_succ,show (i-(1+2)).succ=i-2 by omega]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_final_lcm
