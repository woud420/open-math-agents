import A211384Track22FiniteGreedyOriginIntervalsBound

/-!
# The cube of the actual paired common-factor product covers the full private amount
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originBandBill (p q z b : Nat) (l : Finset Nat) (i : Nat) :=
  originBandCost b (originBandPairs p q z l i)

theorem origin_band_partial (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q)
    (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (b t : Nat) :
    (originRectPrivate p q z b l i).factorization t ≤
      (originBandBill p q z b l i).factorization t*3 := by
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1.1
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hv := origin_band_pairs (l:=l) hp' hq' hz hi'
  apply le_trans (origin_band_value hp hq hz hl hi b t)
  rw [show ∀ n:Nat,n*3=n+n+n by intro n;omega]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact origin_band_pay hv (fun _ h u=>origin_band_meet hp hq hne hz hl hi h u)
    apply origin_band_pay hv
    intro k hk hh
    obtain ⟨v,hv',hw⟩ := origin_band_first hp hq hne hz hl hi hk
      (lt_min_iff.mp hh).1 (lt_min_iff.mp hh).2
    exact ⟨v,Finset.mem_union.mpr (.inl hv'),hw⟩
  apply origin_band_pay hv
  intro k hk hh
  obtain ⟨v,hv',hw⟩ := origin_band_second hp hq hz hl hi hk
    (lt_min_iff.mp hh).1 (lt_min_iff.mp hh).2
  exact ⟨v,Finset.mem_union.mpr (.inr hv'),hw⟩

theorem OriginRectSet.bill (h : OriginRectSet p q z b d k l) (hp : IsPrime p)
    (hq : IsPrime q) (hne : p≠q) (hz : 0<z) (hi : i∈l) :
    originRectPrivate p q z b l i ∣ originBandBill p q z b l i ^ 3 ∧
    originWeight z d k i < originBandBill p q z b l i ^ 3 := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hv := origin_band_pairs (l:=l) hp' hq' hz ((prime_rows_iff hz).mp (h.1 hi)).1.1
  have hu := h.large hp' hq hz hi
  have hh : 0<originBandBill p q z b l i^3 :=
    Nat.pow_pos (origin_band_cost_pos b (fun v h=>(hv v h).1))
  suffices hd : originRectPrivate p q z b l i ∣ originBandBill p q z b l i ^ 3 from
    ⟨hd,lt_of_lt_of_le hu (Nat.le_of_dvd hh hd)⟩
  rw [←Nat.factorization_prime_le_iff_dvd (Nat.zero_lt_of_lt hu).ne' hh.ne']
  intro t _
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.mul_comm]
  exact origin_band_partial hp hq hne hz h.1 hi b t

end A211384Rounding
#print axioms A211384Rounding.OriginRectSet.bill
