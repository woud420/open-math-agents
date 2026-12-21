import A211384Track22FiniteGreedyOriginWideBundlePressure

/-!
# Total cost of the four-row multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem OriginBundles.total (o : OriginBundles p z k K)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (ha : 3375≤p) (hk : 5≤k) (hi : (k-1).choose 4+1≤ i) (hb : 24*(i*i)≤p) :
    (a (p*z)*a (z-1)^(3*(i-(k-1).choose 4)-1))^k≤
      (∏ d∈originBundleSheet K (p*p*z) (p*z),multiplier d)^12 := by
  have hp := h.pair.left.large
  have hn : 0<p*p*z := by positivity
  have h₁ := Nat.pow_le_pow_left (origin_bundle_column hn (p*z) K) 3
  rw [←Finset.prod_pow,←Nat.pow_mul] at h₁
  apply le_trans _ h₁
  conv_lhs =>
    arg 2
    rw [←o.size]
  rw [←Finset.prod_const]
  apply Finset.prod_le_prod'
  intro r hr
  apply o.pressure h hz hs hf hh ha hk hi hb hr _ (o.sheet hn hr (p*z))
  apply Finset.prod_pos
  intro d hd
  have h₂ := (Finset.mem_filter.mp hd).1
  have h₃ := (Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1).1
  exact mul_pos_of_step (Nat.pos_of_dvd_of_pos h₃ hn)



theorem Peak.origin_bundle_sheet (h : Peak p p z) (K : Finset Nat) :
    a z*(∏ d∈originBundleSheet K (p*p*z) (p*z),multiplier d)<
      originDebtQ p (p*z)*a (p*z) := by
  have hp := h.pair.left.large
  have hz := h.base
  have h₁ : p*z∣p*p*z := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have h₂ := origin_bundle_bound (by positivity : 0<p*p*z) h₁ K
  have h₃ : residual (a (p*p*z)) (a (p*z))∣Q p (p*z) := by
    rw [residual_spec (positive (by positivity)),quot,Nat.mul_assoc p p]
  have h₄ := Nat.le_of_dvd (q_pos (by omega : 0<p) (by positivity : 0<p*z)) h₃
  have h₅ := origin_debt_q_pos (by omega : 0<p) (by positivity : 0<p*z)
  have h₆ := Nat.mul_lt_mul_of_pos_right h.loss (positive (by omega : 0<z))
  rw [quot,Nat.mul_comm] at h₆
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left h₆ h₅)
  rw [Nat.mul_left_comm (originDebtQ ..),originDebtQ,←Nat.mul_assoc p p]
  exact Nat.mul_le_mul_left _ (le_trans h₂ (Nat.mul_le_mul_left _ h₄))

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.total
#print axioms A211384Rounding.Peak.origin_bundle_sheet
