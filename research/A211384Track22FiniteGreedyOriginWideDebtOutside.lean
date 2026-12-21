import A211384Track22FiniteGreedyOriginWideDebtOuter

/-!
# The exact discrepancy available outside an arbitrary divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_line_outside (hn : 0<n) (hd : x∣n) (t : Nat) :
    ∃ S : Finset Nat,S⊆n.divisors \ x.divisors ∧ OriginLine S ∧
      (∑ d∈(n.divisors \ x.divisors) \ S,(multiplier d).factorization t)≤
        (originDebt n/originDebt x).factorization t := by
  obtain ⟨S,hS,hL,h₁⟩ := origin_line_outer hn t x
  refine ⟨S,hS,hL,?_⟩
  have hp : ∀ d∈n.divisors \ x.divisors,0<multiplier d :=
    fun _ hv=>mul_pos_of_step (Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp (Finset.mem_sdiff.mp hv).1).1 hn)
  have hg := Nat.pos_of_dvd_of_pos (origin_debt_mono hn hd) (origin_debt_pos hn)
  have h₂ := origin_value_mul (Nat.div_pos (Nat.le_of_dvd
    (origin_debt_pos hn) (origin_debt_mono hn hd)) hg)
    (Nat.pos_of_dvd_of_pos (residual_dvd _ (a x)) (positive hn)) t
  rw [origin_debt_jump hn hd,Nat.factorization_prod (fun d hv=>(hp _ hv).ne'),
    Finsupp.finsetSum_apply,←Finset.sum_sdiff hS] at h₂
  omega

def OriginOuterCommon (n x k q : Nat) :=
  ∃ T : Finset Nat,k<T.card ∧
    (∀ d∈T,0<d ∧ d<n ∧ d∣n ∧ ¬d∣x ∧ q∣multiplier d) ∧
    (∀ d∈T,∀ e∈T,d∣e → d=e)

def OriginOuterCeiling (n x k c : Nat) :=
  ∀ t w,Nat.Prime t → 0<w → OriginOuterCommon n x k (t^w) → t^w∣c

theorem origin_outer_erase {S : Finset Nat}
    (hL : OriginLine S) (hn : 0<n) (ht : Nat.Prime t)
    (hd : OriginOuterCommon n x k (t^w)) :
    k≤(((n.divisors \ x.divisors) \ S).filter
      (fun d=>w≤(multiplier d).factorization t)).card := by
  obtain ⟨T,hT,h₁,h₂⟩ := hd
  have h₃ := origin_line_inter hL h₂
  have h₄ : k≤(T \ S).card := by rw [Finset.card_sdiff];omega
  apply le_trans h₄
  apply Finset.card_le_card
  intro d he
  obtain ⟨he,hs⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hu,_,hx,hh,hy⟩ := h₁ _ he
  have h₅ : d∈n.divisors \ x.divisors := Finset.mem_sdiff.mpr
    ⟨Nat.mem_divisors.mpr ⟨hx,hn.ne'⟩,fun h=>hh (Nat.mem_divisors.mp h).1⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h₅,hs⟩,
    (ht.pow_dvd_iff_le_factorization (mul_pos_of_step hu).ne').mp hy⟩

end A211384Rounding
#print axioms A211384Rounding.origin_line_outside
#print axioms A211384Rounding.origin_outer_erase
