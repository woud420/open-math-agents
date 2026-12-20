import A211384Track22FiniteGreedyOriginSquareStrict

/-!
# A strict earlier ratio increase with a large common divisor across the greedy and loss factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginHighSquare (p z c s : Nat) :=
  ∃ i x, 1< i ∧ a (z-1)<x^(2*originExponent p s) ∧
    OriginSideBill p p z c (originCommonPair z) s i x ∧
    x∣residual (requirement p p z) (c*originCommonPair z) ∧
    x∣residual (lossDiv p p i) (c*originCommonPair z) ∧ Q p i<Q p (p*i)

theorem Peak.origin_square_spill (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^4≤a (z-1))
    (ho : OriginThinSide p p z c s) (hr : originRadius p s≤z) :
    OriginHighSquare p z c s := by
  obtain ⟨i,hi,hx⟩ := h.origin_diagonal_large hz hs hf hh hn hu hc he ho
  have hp := h.pair.left.large
  have hp' := Nat.zero_lt_of_lt hp
  have hz' := Nat.zero_lt_of_lt h.base
  have hi' := origin_close_row hz' hi
  have hl := origin_shallow_nonunit hr hi
  obtain ⟨hu,hv⟩ := origin_diagonal_dvd_both hp' hi'.1 z c (originCommonPair z)
  refine ⟨i,_,hl,hx,?_,Nat.dvd_trans hv (origin_extra_required hp hp' hi' c _),hu,
    h.origin_strict_loss hi' hl (origin_factor_large (positive (by omega)) hx) hu⟩
  obtain ⟨_,hr,hp,_,_⟩ := origin_side_bill hp hp' hz' hi hi' (Nat.dvd_refl c)
  exact ⟨hi',hr,hp,Nat.dvd_trans hv (origin_extra_source hp' hi'.1 _ _ _).2,
    fun _ h₀=>Nat.dvd_trans hv (origin_extra_charge hp' hi' h₀ _ _)⟩

theorem Peak.origin_square_spill_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^4≤a (z-1))
    (ho : ¬OriginWide p z (originSmallPair z) s) (hr : originRadius p s≤z)
    (hv : ¬OriginHighSquare p z c s) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn (fun hf=>hv (h.origin_square_spill hz hs hf hh hn hu hc he
    (origin_thin (Nat.zero_lt_of_lt h.pair.left.large) (by omega) ho _) hr))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_square_spill
#print axioms A211384Rounding.Peak.origin_square_spill_descent
