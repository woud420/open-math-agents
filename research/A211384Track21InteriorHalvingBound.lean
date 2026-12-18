import A211384Track21InteriorHalvingPower
import A211384Track21InteriorHalvingTable

/-!
# Composite lower cofactor at widths through 2500000

A factorisation into two factors at least 21 would supply a flat quotient
at the smaller factor. Its logarithmic upper bound contradicts one of four
lower bounds from earlier terms.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


set_option exponentiation.threshold 20000

theorem wide_factor_bound (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : r*s=l) (hrs : r≤ s) : r≤20 := by
  by_contra! hr
  obtain ⟨hx,ho,_,_⟩ := wide_both h he ht
  have hr : 21≤r := by omega
  have hr₂ := Nat.mul_le_mul_left r hrs
  rw [hl] at hr₂
  have hl₀ := (Nat.mul_le_mul hr hr).trans hr₂
  have hr₀ : ¬2∣r := fun hh => ho (hl ▸ dvd_mul_of_dvd_left hh s)
  have hu : r<2048 := by
    have h₀ := (wide_tighten h he ht).2
    by_contra! hh
    have := (Nat.mul_le_mul hh hh).trans hr₂
    omega
  have hw : 2450000≤q-p := by
    rcases wide_odd_bound h he ht with h₁|h₁
    · by_contra! hh
      have := (Nat.mul_le_mul (show 100000≤5000000-2*(q-p) by omega) hl₀).trans_lt h₁
      omega
    omega
  have hi := h.upper_prefix he ho hl (by omega) (by decide : 1<5000000)
    ((by decide : 5000000≤4*1250000).trans (Nat.mul_le_mul (by omega : 4≤ s) hx.le))
  have hn := (Nat.mul_le_mul_right (q-p) hr₂).trans_lt
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left l (Nat.succ_pos l))).trans_lt h.grid_gap.2)
  have hc (d : ℕ) (hd : r<2^(d+1)) : mult r 5000000 ≤ (2^605)^(d+4) :=
    hi.trans ((flat_half_power he h.grid_gap.1 hn hr hr₀
      (fun i hi hj => (h.exact_prefix he ho hl (by omega) hi (hj.trans hrs)).1) hd).trans
        (Nat.pow_le_pow_left (flat_binary_cap hw ht) _))
  by_cases ha : r<32
  · exact (flat_lower_8 hr).not_ge (hc 4 ha)
  by_cases hb : r<64
  · exact (flat_lower_9 (by omega : 27≤r)).not_ge (hc 5 hb)
  by_cases hc' : r<128
  · exact (flat_lower_10 (by omega : 37≤r)).not_ge (hc 6 hc')
  exact (flat_lower_14 (by omega : 125≤r)).not_ge (hc 10 hu)

end A211384Track20
#print axioms A211384Track20.wide_factor_bound
