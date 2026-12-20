import A211384Track22FiniteGreedyOriginRetainCross

/-!
# A repeated side requires both a multiplier drop and an earlier gain unless incomparable multipliers share a large prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_inner_excursion (hp : IsPrime p) (hz : 0<z) (hs : 2≤s)
    (ho : z.primeFactors.card≤s)
    (he : OriginInner p z (d*Nat.lcmUpto b^((p*z).log2+1)) k) :
    (∃ j∈originSheets p z k,OriginSharedForeign (p*z) (p*j) b) ∨ OriginExcursion p z d k s := by
  obtain ⟨i,hi,u,hu,hh,j,hj,hv,hc⟩ := he
  have hp' := Nat.zero_lt_of_lt hp.large
  obtain ⟨hj',hj₀⟩ := origin_sheet_row hp hz hi hj
  by_cases hm : OriginMinor (p*z) (p*j) (Nat.lcmUpto b)
  · right
    have hi' := ((origin_caps_iff hz).mp hi).1.1
    have hu' := ((origin_caps_iff hz).mp hu).1.1
    obtain ⟨hr,hr',hl⟩ := origin_inner_digit hz hi hu hh
      (origin_local_sub hp.large hi'.1 k hj) hv
    obtain ⟨ht,ht',_⟩ := origin_inner_digit hz hu hi hh.symm
      (origin_local_sub hp.large hu'.1 k hv) hj
    have hb := Nat.lcmUpto_pos b
    have hd := Nat.le_of_dvd (Nat.mul_pos (face_debit_pos hp' hj'.1)
      (Nat.pow_pos hb)) (origin_debit_on_row hp' hz hj' hb hm hj₀)
    refine ⟨j,hj',hj₀,?_,lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) ?_,
      z/i,hr,z/u,ht,origin_caps_distinct hz hi hu hh,hr',ht'⟩
    · have h₁ := (origin_layer_row hu'.1 hl).2.2
      have h₂ : z/j=z/u*(u/j) := by
        apply Nat.eq_of_mul_eq_mul_right hj'.1
        rw [Nat.div_mul_cancel hj'.2.2,Nat.mul_assoc,
          Nat.div_mul_cancel h₁,Nat.div_mul_cancel hu'.2.2]
      have h₃ := Nat.le_trans (Finset.card_le_card (Nat.primeFactors_mono hu'.2.2 hz.ne')) ho
      have h₄ := origin_layer_cap hu'.1 h₃ (Nat.zero_lt_of_lt ht') hl
      rw [h₂,Nat.pow_two]
      exact Nat.mul_lt_mul_of_le_of_lt (le_trans ht'.le (Nat.le_self_pow (by omega) _)) h₄
        (Nat.pow_pos (Nat.zero_lt_of_lt ht'))
    rw [Nat.mul_comm (faceDebit ..),←Nat.mul_assoc]
    exact lt_of_lt_of_le hc (Nat.le_of_dvd (mul_pos_of_step
      (Nat.mul_pos (Nat.mul_pos hp' hp') hj'.1)) (face_credit_charge hp hp hz hj'))
  exact .inl ⟨j,Finset.mem_biUnion.mpr ⟨i,hi,hj⟩,origin_minor_shared (Nat.mul_pos hp' hj'.1) hm⟩

def OriginCollisionEither (p z b s : Nat) :=
  OriginCollision p z b s ∨
  ∃ j∈originSheets p z (originRepeatedCut p s),OriginSharedForeign (p*z) (p*j) b

def originExcursionPrice (p z b d s : Nat) :=
  originInnerPrice p z b (d*Nat.lcmUpto b^((p*z).log2+1)) s

theorem Peak.origin_excursion (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hs' : 2≤s) (hd : 0<d)
    (he : originExcursionPrice p z b d s^4≤a (z-1)) :
    OriginCollisionEither p z b s ∨ OriginExcursion p z d (originRepeatedCut p s) s := by
  rcases h.origin_threat hz hs hf hh hn ho hs'
      (Nat.mul_pos hd (Nat.pow_pos (Nat.lcmUpto_pos _))) he with hu|hu
  · exact .inl (.inl hu)
  exact (origin_inner_excursion h.pair.left (by omega) hs' ho hu).imp_left Or.inr

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_excursion
