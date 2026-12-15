import A211384ScalePrimeStep

/-!
# Descent at an interior prime using only the endpoint quotient
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem interval_descent (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ Q q b e W : ℕ, 0<Q → Q^1601≤p → 2≤q →
      2≤b → b≤e → e<p^2 → p^2≤Q*(b+1) → p≤2*Q*W →
      a (q*e)≤a (q*b)+p^D*a p → a (q*e)≤a (q*b)+a b →
      (∀ i, b < i → i≤e → a (q*e)*M i≤((p^D*a p)^2)^2) →
      (∃ j, b+W≤j ∧ j≤e ∧ ∀ i, j-W < i → i≤j → a (q*e)*M i≤a b^2) →
      ∀ t, b<t → t<e → 26≤q*t → Nat.Prime t →
        mult q e ≤ (a (q*(t-1))).gcd (a (q*t-1))+1 →
        Bad (q*t) ∧ q*t<q*e := by
  filter_upwards [steady_test D] with p h Q q b e W hQ hq hk hb hbe he hl hw hs ht hc hI t htb hte hqt hp hg
  exact inside hk hb htb hte hqt hp (h Q q b e W hQ hq (by omega) hb hbe he hl hw hs ht hc hI) hg

theorem aligned_interval (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ Q q b e W : ℕ, 0<Q → Q^1601≤p → 3≤q → q.Prime →
      2≤b → b≤e → e<p^2 → p^2≤Q*(b+1) → p≤2*Q*W →
      a (q*e)≤a (q*b)+p^D*a p → a (q*e)≤a (q*b)+a b →
      (∀ i, b < i → i≤e → a (q*e)*M i≤((p^D*a p)^2)^2) →
      (∃ j, b+W≤j ∧ j≤e ∧ ∀ i, j-W < i → i≤j → a (q*e)*M i≤a b^2) →
      mult q e < 2*a q → ∀ t, b<t → t<e → 26≤q*t → Nat.Prime t → q-1∣t-1 →
        ∃ i<q*e, Bad i := by
  filter_upwards [steady_test D] with p h Q q b e W hQ hq hk hp hb hbe he hl hw hs ht hc hI hv t htb hte hqt hpr hg
  have hh := h Q q b e W hQ hq hp.pos hb hbe he hl hw hs ht hc hI b le_rfl hbe
  exact aligned_descent hk hp hpr hqt hg hb htb hte.le ht (by omega)
    (Nat.mul_lt_mul_of_pos_left hte hp.pos)

end A211384Scale
#print axioms A211384Scale.interval_descent
#print axioms A211384Scale.aligned_interval
