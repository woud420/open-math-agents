import A211384Track21InteriorFactorCert

/-!
# Excluding each possible small factor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


set_option exponentiation.threshold 20000
set_option maxHeartbeats 100000000

private theorem small_clash (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : r*s=l) (hs : 4≤ s) (hr : 2≤r)
    (hu : (2^640)^d< mult r 5000000) {xs : List FactorRow} (hc : factorCheck r s d xs=true) :
    False := by
  obtain ⟨hx,ho,_⟩ := wide_both h he ht
  have hi := h.upper_prefix he ho hl (by omega) (by decide : 1<5000000)
    ((by decide : 5000000≤4*1250000).trans (Nat.mul_le_mul hs hx.le))
  exact hu.not_ge (hi.trans ((factorCheck_sound h he ho hl hr (by omega) hc).trans
    (Nat.pow_le_pow_left (wide_binary_cap hx.le ht) _)))

private theorem exclude_5 (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : 5*s=l) (hs : 16≤ s) : False := by
  refine small_clash h he ht hl (by omega) (by decide) small_lower_5
    (xs:=[(3,2,2),(3,2,4),(3,2,8),(5,5,1),(13,3,2),(5,2,0),
      (5,10,0),(5,16,0)]) ?_
  exact factorPrefix_mono (by decide +kernel) hs

private theorem exclude_7 (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : 7*s=l) (hs : 15≤ s) : False := by
  refine small_clash h he ht hl (by omega) (by decide) small_lower_7
    (xs:=[(3,2,2),(3,2,4),(3,3,5),(7,7,1),(13,2,2),(13,2,4),
      (13,2,4),(23,2,2),(7,2,0),(7,14,0),(7,15,0),(7,15,0)]) ?_
  exact factorPrefix_mono (by decide +kernel) hs

private theorem exclude_11 (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : 11*s=l) (hs : 11≤ s) : False := by
  refine small_clash h he ht hl (by omega) (by decide) (small_lower_11 (by decide))
    (xs:=[(3,3,4),(3,3,4),(3,3,12),(5,2,2),(5,2,2),(7,7,2),
      (11,2,0),(11,2,0),(11,9,0),(11,10,0)]) ?_
  exact factorPrefix_mono (by decide +kernel) hs

private theorem exclude_13 (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : 13*s=l) (hs : 13≤ s) : False := by
  refine small_clash h he ht hl (by omega) (by decide) (small_lower_11 (by decide))
    (xs:=[(3,2,4),(5,2,2),(7,7,2),(7,7,2),(11,7,2),(13,2,0),
      (13,8,0),(13,8,0),(13,12,0)]) ?_
  exact factorPrefix_mono (by decide +kernel) hs

private theorem exclude_17 (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : 17*s=l) (hs : 17≤ s) : False := by
  refine small_clash h he ht hl (by omega) (by decide) small_lower_17
    (xs:=[(3,3,6),(5,3,2),(5,5,4),(7,2,2),(11,3,2),(13,2,9),
      (29,2,2),(17,2,0),(17,2,0),(17,4,0),(17,6,0),(17,14,0)]) ?_
  exact factorPrefix_mono (by decide +kernel) hs

private theorem exclude_19 (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : 19*s=l) (hs : 19≤ s) : False := by
  refine small_clash h he ht hl (by omega) (by decide) small_lower_19
    (xs:=[(3,2,6),(3,2,34),(5,5,4),(11,2,2),(11,3,2),(11,11,2),
      (23,7,2),(19,2,0),(19,2,0),(19,11,0),(19,13,0),(19,17,0)]) ?_
  exact factorPrefix_mono (by decide +kernel) hs

private theorem exclude_65 (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : 5*13=l) : False := by
  refine small_clash h he ht hl (by decide) (by decide) small_lower_5
    (xs:=[(5,5,1),(7,3,2),(13,2,0),(5,2,0),(5,9,0)]) ?_
  decide +kernel

theorem wide_no_pair (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : r*s=l) (hrs : r≤ s) (hr : 1<r) : False := by
  have h₁ := wide_factor_bound h he ht hl hrs
  have h₂ := (wide_both h he ht).2.1
  have h₃ := wide_three_avoid h he ht
  have hd : r∣l := ⟨s,hl.symm⟩
  have hr' : ¬2∣r := fun hh => h₂ (hh.trans hd)
  have hr'' : ¬3∣r := fun hh => h₃ (hh.trans hd)
  have hs' : ¬2∣s := fun hh => h₂ (hl ▸ dvd_mul_of_dvd_right hh r)
  have hs'' : ¬3∣s := fun hh => h₃ (hl ▸ dvd_mul_of_dvd_right hh r)
  have hc := aligned_coprime h (dvd_refl l) (dvd_refl (l+1))
  have hu : r=5 ∨ r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ r=19 := by omega
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases hh : 16≤ s
    · exact exclude_5 h he ht hl hh
    have h₄ : s=5 ∨ s=7 ∨ s=11 ∨ s=13 := by omega
    rcases h₄ with rfl|rfl|rfl|rfl
    · exact he (h.odd_square_decrease h₂ (r:=5) hl.symm)
    · rw [←hl] at hc;revert hc;decide +kernel
    · rw [←hl] at hc;revert hc;decide +kernel
    exact exclude_65 h he ht hl
  · by_cases hh : 15≤ s
    · exact exclude_7 h he ht hl hh
    have h₄ : s=7 ∨ s=11 ∨ s=13 := by omega
    rcases h₄ with rfl|rfl|rfl <;> rw [←hl] at hc <;> revert hc <;> decide +kernel
  · exact exclude_11 h he ht hl hrs
  · exact exclude_13 h he ht hl hrs
  · exact exclude_17 h he ht hl hrs
  exact exclude_19 h he ht hl hrs

theorem wide_prime (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) : l.Prime := by
  by_contra! hh
  obtain ⟨r,⟨s,hl⟩,hr,h₁⟩ := (Nat.not_prime_iff_exists_dvd_lt h.limits.2.1).mp hh
  have hs : 1< s := by
    by_contra! hh
    have := (Nat.mul_le_mul_left r hh)
    rw [mul_one] at this
    omega
  rcases le_total r s with h₀|h₀
  · exact wide_no_pair h he ht hl.symm h₀ hr
  exact wide_no_pair h he ht ((mul_comm ..).trans hl.symm) h₀ hs

end A211384Track20
#print axioms A211384Track20.wide_no_pair
#print axioms A211384Track20.wide_prime
