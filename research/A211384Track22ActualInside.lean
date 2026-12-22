import A211384Track22ActualPay

/-!
# Two large factor terms cannot meet the crossing cost
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem small_pair (hp : p ≤ q) (hq : q ≤ 256) : a p*a q ≤ 2^46 := by
  apply le_trans (Nat.mul_le_mul (term_mono (hp.trans hq)) (term_mono hq))
  rw [←table_sound 256 (by decide) (by decide)]
  decide +kernel

theorem Boundary.product (h : Boundary r t) (g : Summit n r) (hn : 4096 ≤ n)
    (hu : a t ≤ Q 2 t * u) (hp : 5 ≤ p) (ho : p ≤ q) (hy : p*q ≤ r) :
    a p * a q < u := by
  by_cases hq : q ≤ 256
  · exact (small_pair ho hq).trans_lt (h.minimum g hn hu)
  by_cases he : p ≤ 256
  · obtain ⟨k,hk,hv,hl⟩ := small_dilation_factor hp he (by omega : 257 ≤ q)
    have hq' := (Nat.le_mul_of_pos_left q (by omega : 0 < p)).trans hy
    exact (Nat.mul_le_mul_right _ hv).trans_lt
      (h.single g hn hu (by omega) hq' hk (hl.trans (rank_mono hy)))
  exact h.pair g hn hu (by omega) (by omega) hy

theorem Boundary.semiprime (h : Boundary r t) (g : Summit n r) (hn : 4096 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (ho : p ≤ q) (he : p*q=t) :
    p = 2 ∨ p = 3 := by
  have ht := h.half
  have hr := (g.large hn).2
  have hm := semi_mod (prime_iff.mpr hp) (prime_iff.mpr hq)
  rw [he] at hm
  have hs : p < 5 := lt_of_not_ge fun hh => hm.not_gt
    (h.product g hn (h.cost (by omega)).1 hh ho (he.le.trans h.upto))
  have hp' := hp.two_le
  have h4 : p ≠ 4 := fun hh => (by decide : ¬ Nat.Prime 4) (hh ▸ hp)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.small_pair
#print axioms A211384Rounding.LastFall.Boundary.product
#print axioms A211384Rounding.LastFall.Boundary.semiprime
