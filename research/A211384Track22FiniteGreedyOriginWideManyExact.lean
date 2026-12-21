import A211384Track22FiniteGreedyOriginWideManyCommon

/-!
# Exact support of the common prime power and nested aggregate costs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_many_value_bound {S : Finset (Finset Nat)} {f : Finset Nat→Nat}
    (hh : ∀ T∈S,0<f T) (hd : ∀ T∈S,(f T).factorization t≤k) :
    (S.lcm f).factorization t≤k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert T S h ih =>
    have h₁ : ∀ U∈S,0<f U := fun _ hu=>hh _ (Finset.mem_insert_of_mem hu)
    have h₂ := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun U hu=>(h₁ U hu).ne'))
    rw [Finset.lcm_insert]
    change (Nat.lcm (f T) (S.lcm f)).factorization t≤k
    rw [origin_value_lcm (hh T (Finset.mem_insert_self ..)) h₂]
    exact max_le (hd T (Finset.mem_insert_self ..)) (ih h₁
      (fun _ hu=>hd _ (Finset.mem_insert_of_mem hu)))

theorem origin_many_power_iff (hn : 0<n) (ht : Nat.Prime t) (hw : 0<w) :
    t^w∣originManyShare n k ↔ OriginGreedyCommon n k (t^w) := by
  refine ⟨?_,origin_many_share_dvd⟩
  intro hd
  have hh := origin_many_share_pos hn k
  rw [ht.pow_dvd_iff_le_factorization hh.ne'] at hd
  by_contra! he
  have h₁ : (originManyShare n k).factorization t≤w-1 := by
    unfold originManyShare
    have hv := Finset.lcm_ne_zero_iff.mp (show (originManyFamily n k).lcm
      (fun T=>T.gcd multiplier)≠0 from hh.ne')
    apply origin_many_value_bound (S:=originManyFamily n k) (f:=fun T=>T.gcd multiplier) (fun T h=>Nat.pos_of_ne_zero (hv _ h))
    intro T h
    by_contra! ha
    have hb := (ht.pow_dvd_iff_le_factorization (hv _ h)).mpr
      (show w≤(T.gcd multiplier).factorization t by omega)
    obtain ⟨J,hJ,hb',hl⟩ := origin_many_members hn h
    exact he ⟨J,hJ,fun _ h'=>⟨(hb' _ h').1,(hb' _ h').2.1,(hb' _ h').2.2.1,
      Nat.dvd_trans hb (hb' _ h').2.2.2⟩,hl⟩
  omega

theorem origin_many_nested (hn : 0<n) (hk : k≤m) :
    originManyShare n m∣originManyShare n k := by
  apply Finset.lcm_dvd
  intro T h
  obtain ⟨J,hJ,h₁,h₂⟩ := origin_many_members hn h
  exact origin_many_share_dvd ⟨J,lt_of_le_of_lt hk hJ,h₁,h₂⟩

theorem origin_many_modulus (hn : 0<n) (k : Nat) :
    originManyShare n k∣modulus n := by
  apply Finset.lcm_dvd
  intro T h
  obtain ⟨J,hJ,h₁,h₂⟩ := origin_many_members hn h
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (by omega : 0<J.card)
  obtain ⟨h₃,h₄,h₅,h₆⟩ := h₁ d hd
  have h₇ := (part_spec n n (modulus n)).mp (Nat.dvd_refl _) d h₃ h₄ h₅
  rw [←multiplier_eq h₃] at h₇
  exact Nat.dvd_trans (Nat.dvd_mul_right_of_dvd h₆ _) h₇

end A211384Rounding
#print axioms A211384Rounding.origin_many_power_iff
#print axioms A211384Rounding.origin_many_nested
#print axioms A211384Rounding.origin_many_modulus
#print axioms A211384Rounding.origin_many_value_bound
