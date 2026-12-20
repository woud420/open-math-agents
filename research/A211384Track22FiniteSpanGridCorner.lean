import A211384Track22FiniteSpanGridStrict
import A211384Track22FiniteCornerTallDescent
import A211384Track22FiniteCornerSupply

/-!
# Explicit divisor-count bounds on the pair of source cofactors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j z b : Nat}

theorem Peak.span_corner_spend (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : cornerFee b z^4≤a (z-1)) :
    (Nat.lcmUpto b)^(2*z.log2-1)*
      (spanReserve p z 8*spanReserve q z 8*Nat.sqrt (a (z-1)))<requirement p q z := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hu := (h.high_slot (by omega) hs hf hh).2.1
  have hv : (2*(Nat.lcmUpto b)^(2*z.log2-1))^4≤a (z-1) := by
    rw [cornerFee,Nat.pow_mul] at ht
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (tie_lcm_limit b) _)) _) ht
  have hi := h.before.span_reserve_strict h.pair.left (by omega : 1<z) (corner_four_lift hu _) hn 8
  have hj := h.before.span_reserve_strict h.pair.right (by omega : 1<z) (corner_four_lift hu _) hn 8
  have hl := Nat.lt_of_le_of_lt (corner_root_spend hv hi hj) hh
  exact Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left hl)
    (corner_slot_limit h.pair.left.large h.pair.right.large (by omega))

def SpanCornerPoint (p z i : Nat) :=
  CornerIndex z i ∧ ¬a (p*i)∣spanReserve p z 8*a z ∧
    z/i<spanLimit p z 8 ∧ ¬p∣z/i ∧ (∀ k, p^k∣z → p^k∣i)

theorem span_corner_point (hp : IsPrime p) (hz : 1<z)
    (hi : i∈tieSupply p z (spanReserve p z 8*a z)) :
    SpanCornerPoint p z i := by
  obtain ⟨hu,hh,hd,he⟩ := tie_supply_iff.mp hi
  have h₀ : CornerIndex z i := ⟨hu,hh,hd⟩
  have h₁ := h₀.exact hp (fun h=>he (Nat.dvd_trans h (Nat.dvd_mul_left ..)))
  exact ⟨h₀,he,span_reserve_fresh (Nat.zero_lt_of_lt hp.large) hz (by decide) hi,h₁⟩

def SpanCorner (p q z b r : Nat) :=
  ∃ i j, SpanCornerPoint p z i ∧ SpanCornerPoint q z j ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    Nat.sqrt (a (z-1))<cornerCut p q z (Nat.lcmUpto b) (i,j)^cornerCost r z i j

theorem Peak.span_corner (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : cornerFee b z^4≤a (z-1)) (hr : z≤r*z.totient) :
    SpanCorner p q z b r := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' : 0<z := by omega
  have hv : 0<spanReserve p z 8*spanReserve q z 8 :=
    Nat.mul_pos (span_reserve_pos hp' hz' _) (span_reserve_pos hq' hz' _)
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have hy := step_base_size (by omega : 26≤z)
  obtain ⟨i,j,hi,hj,hn,hl⟩ := corner_rest_surplus hp hq (by omega) ha hb (Nat.lcmUpto_pos b) hv hr
    (Nat.sqrt_pos.mpr (by omega : 0<a (z-1))) (h.span_corner_spend hz hs hf hh ht)
  obtain ⟨h₁,h₂⟩ := corner_rest_independent hp.large hq.large hz' hi hj hn
  have hu : 1<cornerRaw p q z i j := by
    have hw := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz' hi hj)
      (requirement_pos hp' hq' hz')
    by_contra! he
    exact hn (by rw [show cornerRaw p q z i j=1 by omega];exact Nat.one_dvd _)
  exact ⟨i,j,span_corner_point hp (by omega) h₁,span_corner_point hq (by omega) h₂,
    fun he=>corner_link_sep hp hq hz' he hi.1 hj.1 hi.2.2 hj.2.2 hu (Nat.dvd_refl _),hl⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.span_corner_spend
#print axioms A211384Rounding.span_corner_point
#print axioms A211384Rounding.Peak.span_corner
