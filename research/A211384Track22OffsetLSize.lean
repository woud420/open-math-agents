import A211384Track22OffsetLExpectation

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

def number (S : SetP) := ∏ p ∈ S, p
def mass (S : SetP) : ℝ := ∏ p ∈ S, ((p : ℝ)-1)⁻¹
def err (S : SetP) : ℝ := ∏ p ∈ S, ((p : ℝ)+1)/((p : ℝ)-1)

variable {M : ℕ} {P S : SetP}

theorem Good.pos (h : Good M S) : 0 < number S :=
  Finset.prod_pos (fun p hp => (h p hp).1.pos)

theorem Good.card (h : Good M S) : 2 ^ S.card ≤ number S := by
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod' fun p hp => (h p hp).1.two_le

theorem Good.log (h : Good M S) :
    Real.log (number S) = ∑ p ∈ S, Real.log p := by
  rw [number, Nat.cast_prod, Real.log_prod]
  exact fun p hp => by exact_mod_cast (h p hp).1.ne_zero

theorem Good.mass_pos (h : Good M S) : 0 < mass S :=
  Finset.prod_pos (fun p hp => inv_pos.mpr
    (sub_pos.mpr (by exact_mod_cast (h p hp).1.one_lt : (1 : ℝ) < p)))

theorem Good.err_pos (h : Good M S) : 0 < err S :=
  Finset.prod_pos (fun p hp => div_pos (by positivity)
    (sub_pos.mpr (by exact_mod_cast (h p hp).1.one_lt : (1 : ℝ) < p)))

theorem Good.err_le (h : Good M S) :
    err S ≤ ((S.card : ℝ) + 1)*((S.card : ℝ) + 2) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · subst S; norm_num [err]
    let p := S.max' hn
    have hp : p ∈ S := max'_mem _ _
    have hs := h.sub (erase_subset p S)
    have hu : S ⊆ Icc 2 p := by
      intro q hq
      exact mem_Icc.mpr ⟨(h q hq).1.two_le,le_max' S q hq⟩
    have hc := Finset.card_le_card hu
    rw [Nat.card_Icc] at hc
    have hv := card_erase_add_one hp
    have hw : ((S.erase p).card : ℝ) + 2 ≤ p := by
      have := (h p hp).1.two_le
      exact_mod_cast (by omega : (S.erase p).card+2 ≤ p)
    have he : err S=((p:ℝ)+1)/(p-1)*err (S.erase p) := by
      unfold err
      exact (Finset.mul_prod_erase _ _ hp).symm
    rw [he,←hv,Nat.cast_add,Nat.cast_one]
    have hm := ih _ (erase_ssubset hp) hs
    have hx : (1:ℝ) < p := by linarith [(show 0 ≤ ((S.erase p).card : ℝ) by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left hm
      (div_nonneg (by positivity) (by linarith))) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hw
      (show 0 ≤ ((S.erase p).card : ℝ) + 2 by positivity)]

theorem Good.factors (h : Good M S) : (number S).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [number]
  | @insert p S hp ih =>
    have hs := h.sub (subset_insert p S)
    have hr := (h p (mem_insert_self ..)).1
    rw [show number (insert p S)=p*number S by simp [number,hp],
      Nat.primeFactors_mul hr.ne_zero hs.pos.ne',hr.primeFactors,ih hs]
    simp

theorem Good.card_support (h : Good M P) (R : ℕ) :
    #{S ∈ P.powerset | number S ≤ R} ≤ R := by
  refine le_trans ?_ (show #(Finset.Icc 1 R) ≤ R by simp)
  refine Finset.card_le_card_of_injOn number ?_ ?_
  · intro S hS
    rw [mem_coe,mem_filter,mem_powerset] at hS
    exact Finset.mem_Icc.mpr ⟨(h.sub hS.1).pos,hS.2⟩
  · intro S hS T hT he
    rw [mem_coe,mem_filter,mem_powerset] at hS hT
    exact (h.sub hS.1).factors.symm.trans ((congrArg Nat.primeFactors he).trans
      (h.sub hT.1).factors)

theorem Good.err_bounded (h : Good M S) {Y : ℕ} (hS : number S ≤ Y)
    (hy : 2 ≤ Real.log Y) : err S ≤ 9*(Real.log Y)^2 := by
  have hc := h.card.trans hS
  have hl := Real.log_le_log (by positivity) (show (2:ℝ)^S.card ≤ Y by exact_mod_cast hc)
  rw [Real.log_pow] at hl
  have hh : 1/2 ≤ Real.log (2:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at this
    linarith
  have hm := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) S.card)
  refine le_trans h.err_le ?_
  rw [show 9*(Real.log Y)^2=3*Real.log Y*(3*Real.log Y) by ring]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)


end
end OffsetSieve
