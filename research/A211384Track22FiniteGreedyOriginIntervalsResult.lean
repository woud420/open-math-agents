import A211384Track22FiniteGreedyOriginIntervalsSum

/-!
# Failure of the aggregate collision-cost inequality gives an earlier composite unit step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginBandTrace (p q z b d k : Nat) (l : Finset Nat) :=
  OriginRectTrace p q z b d k l ∧
    (∀ i∈l,originRectPrivate p q z b l i∣originBandBill p q z b l i^3 ∧
      originWeight z d k i<originBandBill p q z b l i^3) ∧
    d^l.card*(∏ i∈l,(z/i)^k) < originBandAll (p*q*z) b^6

theorem OriginRectSet.bands (h : OriginRectSet p q z b d k l)
    (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q) (hz : 0<z) (hd : 0<d) :
    OriginBandTrace p q z b d k l :=
  ⟨⟨h.1,h.2.1,fun _ hi=>⟨h.large (Nat.zero_lt_of_lt hp.large) hq hz hi,
    fun _ ht=>origin_rect_duo hp hq hne hz h.1 hi ht⟩⟩,fun _ hi=>h.bill hp hq hne hz hi,h.sum hp hq hne hz hd⟩

theorem Peak.origin_band_descent (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hb : 72≤jointBits z) (hp : p≤z) (hq : q≤z) (hk : (2*z^k)^2≤a (z-1))
    (hne : p≠q)
    (he : ∀ l,¬OriginBandTrace p q z (originRateCut z) (originRate z) k l) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl⟩ := h.origin_rect_rate hz hn hs hf hh hb hp hq hk
  exact he l (hl.bands h.pair.left h.pair.right hne (Nat.zero_lt_of_lt h.base) (Nat.two_pow_pos _))

theorem Peak.origin_band_small (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hb : 72≤jointBits z) (hp : p≤z) (hq : q≤z) (hk : (2*z^k)^2≤a (z-1))
    (hne : p≠q) (he : originBandAll (p*q*z) (originRateCut z)^3≤originRate z*2^k) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.origin_band_descent hz hn hs hh hb hp hq hk hne
  intro l hl
  have hx : (2^k)^l.card≤∏ i∈l,(z/i)^k := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _=>Nat.zero_le _)
      (fun _ hi=>Nat.pow_le_pow_left ((prime_rows_iff (by omega : 0<z)).mp (hl.1.1 hi)).2.large k)
  apply Nat.not_le_of_gt hl.2.2
  rw [show (6:Nat)=3*2 by decide,Nat.pow_mul]
  have hu := Nat.pow_le_pow_right (n:=originRate z*2^k) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) hl.1.2.1
  apply le_trans (Nat.pow_le_pow_left he _)
  apply le_trans hu
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ hx

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_band_small
#print axioms A211384Rounding.Peak.origin_band_descent
