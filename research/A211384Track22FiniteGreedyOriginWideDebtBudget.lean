import A211384Track22FiniteGreedyOriginWideDebtShare

/-!
# An exact antichain budget in a quotient of discrepancies
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_outer_power_iff (hn : 0<n) (ht : Nat.Prime t) (hw : 0<w) :
    t^w∣originOuterShare n x k ↔ OriginOuterCommon n x k (t^w) := by
  refine ⟨?_,origin_outer_share_dvd⟩
  intro hd
  have hh := origin_outer_share_pos hn x k
  rw [ht.pow_dvd_iff_le_factorization hh.ne'] at hd
  by_contra! he
  have h₁ : (originOuterShare n x k).factorization t≤w-1 := by
    unfold originOuterShare
    have hv := Finset.lcm_ne_zero_iff.mp (show (originOuterFamily n x k).lcm
      (fun T=>T.gcd multiplier)≠0 from hh.ne')
    apply origin_many_value_bound (S:=originOuterFamily n x k) (f:=fun T=>T.gcd multiplier) (fun T h=>Nat.pos_of_ne_zero (hv _ h))
    intro T h
    by_contra! ha
    have hb := (ht.pow_dvd_iff_le_factorization (hv _ h)).mpr
      (show w≤(T.gcd multiplier).factorization t by omega)
    obtain ⟨J,hJ,hb',hl⟩ := origin_outer_members hn h
    exact he ⟨J,hJ,fun _ h'=>⟨(hb' _ h').1,(hb' _ h').2.1,(hb' _ h').2.2.1,
      (hb' _ h').2.2.2.1,Nat.dvd_trans hb (hb' _ h').2.2.2.2⟩,hl⟩
  omega


theorem origin_outer_budget (hn : 0<n) (hd : x∣n) (V : Finset Nat) :
    (∏ k∈V,originOuterShare n x (k+1))∣originDebt n/originDebt x := by
  have h₁ : ∀ k∈V,0<originOuterShare n x (k+1) := fun _ _=>origin_outer_share_pos hn _ _
  have h₀ := Nat.div_pos (Nat.le_of_dvd (origin_debt_pos hn) (origin_debt_mono hn hd))
    (origin_debt_pos (Nat.pos_of_dvd_of_pos hd hn))
  apply (Nat.factorization_prime_le_iff_dvd (Finset.prod_pos h₁).ne' h₀.ne').mp
  intro t ht
  obtain ⟨S,hS,hL,h₂⟩ := origin_line_outside hn hd t
  rw [Nat.factorization_prod (fun _ h=>(h₁ _ h).ne'),Finsupp.finsetSum_apply]
  apply le_trans _ h₂
  apply origin_line_sum
  intro k hk w hw he
  exact origin_outer_erase hL hn ht ((origin_outer_power_iff hn ht hw).mp
    ((ht.pow_dvd_iff_le_factorization (h₁ _ hk).ne').mpr he))

end A211384Rounding
#print axioms A211384Rounding.origin_outer_power_iff
#print axioms A211384Rounding.origin_outer_budget
