import A211384Track22RidgeDescent
import A211384Track22FiniteRepeat

/-!
# Original rounding failure and earlier counterexamples in OMA notation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.ridge_earlier (h : Peak p q z) (hi : 26 ≤ i) (hl : i ≤ z)
    (hc : ¬Nat.Prime i) (hd : d ∣ a i) (hs : (test p q z).nontrivial (proposal a i d z))
    (ha : a z≤2*proposal a i d z ∨ a (p*z)≤2*a (p*z-1) ∨ a (q*z)≤2*a (q*z-1)) :
    ¬(test p q z).fits (proposal a i d z) ∧ Earlier (p*q*z) := by
  have ht := h.crossing (by omega)
  have hf : ¬(test p q z).fits (proposal a i d z) := by
    intro hf
    obtain ⟨_,_,hu,hv⟩ := ht.ridge_reset proposal_pos hs.1 hf
    have he := ht.ridge_nontrivial proposal_pos hs hf
    omega
  exact ⟨hf,composite_from_failure h hi hl hc hd hf⟩

theorem Peak.ridge_earlier_semi (h : Peak p q (r*t)) (hr : Nat.Prime r) (ht : Nat.Prime t)
    (hz : 26≤r*t) (hs : (test p q (r*t)).nontrivial (a (r*t-1)+2)) :
    (∀ d, 0<d → ¬(test p q (r*t)).fits (proposal a (r*t) d (r*t))) ∧ Earlier (p*q*(r*t)) := by
  have hn := lt_index (show 1<p*q from Nat.lt_of_lt_of_le h.pair.left.large
    (Nat.le_mul_of_pos_right _ (by have := h.pair.right.large;omega))) (by omega : 0<r*t)
  have hi := h.before.joint_semi (prime_iff.mpr hr) (prime_iff.mpr ht) hn
  have hx := h.crossing (by omega)
  have hf := (hx.ridge_base hs.1 (fun he => Nat.not_lt_of_ge (by omega)
    (hx.ridge_nontrivial (by omega) hs (hx.reset he.1 he.2 (by omega))))).1
  have hc : ¬Nat.Prime (r*t) := by
    intro hp
    have := ((prime_iff.mpr hp).factors r (Nat.dvd_mul_right ..))
    have := lt_index ht.one_lt hr.pos
    rw [Nat.mul_comm t r] at this
    have := hr.one_lt
    omega
  exact ⟨hf,composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) (hf 1 (by decide))⟩

theorem Peak.ridge_earlier_power (h : Peak p q (r^(k+2))) (hr : Nat.Prime r)
    (hz : 26≤r^(k+2)) (hs : (test p q (r^(k+2))).oneSided (a (r^(k+2)-1)+2)) :
    Earlier (p*q*r^(k+2)) := by
  have hf := (h.ridge_power (prime_iff.mpr hr) hs).1
  have hc : ¬Nat.Prime (r^(k+2)) := by
    intro hp
    have := (prime_iff.mpr hp).factors r (dvd_pow_self _ (by omega))
    have he : r<r^(k+2) := by
      have hh := Nat.pow_lt_pow_right hr.one_lt (by omega : 1<k+2)
      rwa [Nat.pow_one] at hh
    have := hr.one_lt
    omega
  exact composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) (hf 1 (by decide))

end A211384Rounding
#print axioms A211384Rounding.Peak.ridge_earlier
#print axioms A211384Rounding.Peak.ridge_earlier_semi
#print axioms A211384Rounding.Peak.ridge_earlier_power
