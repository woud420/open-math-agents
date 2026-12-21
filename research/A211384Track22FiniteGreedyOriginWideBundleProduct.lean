import A211384Track22FiniteGreedyOriginWideBundleTotal

/-!
# No gap in the allowed small prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_bundle_product (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hv : (p/3)^k≤originBundlePart p z) (hk : 12≤k)
    (hi : (k-1).choose 4+1≤ i) (ha : 24*(i*i)≤p) :
    a z^12*a (p*z)^(k-12)*a (z-1)^((3*(i-(k-1).choose 4)-1)*k)<
      originDebtQ p (p*z)^12 := by
  have h₁ := Nat.choose_le_choose 4 (show 11≤k-1 by omega)
  have hv' : 12≤Nat.choose 11 4 := by decide
  have h₂ := Nat.mul_le_mul (show 12≤ i by omega)
    (show 12≤ i by omega)
  have h₃ : 3375≤p := by omega
  obtain ⟨K,o⟩ := origin_bundle_primes (by omega) hv
  have h₁ := o.total h hz hs hf hh h₃ (by omega) hi ha
  rw [Nat.mul_pow,←Nat.pow_mul] at h₁
  have h₂ := Nat.pow_lt_pow_left (h.origin_bundle_sheet K) (by decide : 12≠0)
  rw [Nat.mul_pow,Nat.mul_pow] at h₂
  apply Nat.lt_of_mul_lt_mul_right (a:=a (p*z)^12)
  apply lt_of_le_of_lt _ h₂
  apply le_trans _ (Nat.mul_le_mul_left _ h₁)
  rw [Nat.mul_right_comm, Nat.mul_assoc (a z^12),←Nat.pow_add,Nat.sub_add_cancel hk]
  exact le_of_eq (by ring)

theorem Peak.origin_bundle_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hv : (p/3)^k≤originBundlePart p z) (hk : 12≤k)
    (hi : (k-1).choose 4+1≤ i) (ha : 24*(i*i)≤p)
    (hc : originDebtQ p (p*z)^12≤a z^12*a (p*z)^(k-12)*
      a (z-1)^((3*(i-(k-1).choose 4)-1)*k)) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_le_of_gt
    (h.origin_bundle_product hz hs hf hh hv hk hi ha) hc

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_bundle_product
#print axioms A211384Rounding.Peak.origin_bundle_descent
