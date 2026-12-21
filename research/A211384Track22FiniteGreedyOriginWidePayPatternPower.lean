import A211384Track22FiniteGreedyOriginWidePayPatternLevel

/-!
# A common power contributes exponentially to the multiplier excess
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

def OriginPatternPower (K : Finset Nat) (n x z b v m : Nat) :=
  ∃ t∈(residual (Q (n/x) x) b).primeFactors,
    ∃ w,0<w ∧ v<t^w ∧
      m<(originPatternSets K n x z (t^w)).card ∧
      (t^w)^(m+1-(K.card-1))∣originDebt n/originDebt x ∧
      ∀ j,j*(K.card-1)≤m → OriginHeightCommon n x z j (t^w)

theorem OriginFace.power (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hz : 1<z) (hl : n<2^k*z)
    (hb : 0<b) (hv : 0<v)
    (hc : (a (z-1)*v^k)^(residual (Q (n/x) x) b).primeFactors.card*b≤c)
    (hm : (m+1)^(residual (Q (n/x) x) b).primeFactors.card<2^K.card-1) :
    OriginPatternPower K n x z b v m := by
  classical
  let D := (residual (Q (n/x) x) b).primeFactors
  choose! f hf using fun t (ht : t∈D)=>origin_tall_threshold (Nat.mem_primeFactors.mp ht).1 hv
  have h₁ := o.capacity (f:=f) h hn hz hl hb hv hc (fun _ h=>⟨(hf _ h).1,(hf _ h).2.2⟩)
  have h₂ : ∃ t∈D,m<(originPatternSets K n x z (t^(f t))).card := by
    by_contra! he
    exact Nat.not_le_of_gt (lt_of_lt_of_le hm h₁)
      (Finset.prod_le_pow_card _ _ _ (fun _ ht=>Nat.succ_le_succ (he _ ht)))
  obtain ⟨t,ht,h₂⟩ := h₂
  obtain ⟨g,hg⟩ := origin_patterns_map K n x z (t^(f t))
  have ht' := (Nat.mem_primeFactors.mp ht).1
  have h₃ := hg.debt hn (Nat.dvd_trans (Nat.dvd_mul_left ..) o.total) (Nat.pow_pos ht'.pos)
  exact ⟨t,ht,_,(hf _ ht).1,(hf _ ht).2.1,h₂,
    Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.sub_le_sub_right h₂ _)) h₃,
    fun _ hj=>hg.level (lt_of_le_of_lt hj h₂)⟩

end A211384Rounding
#print axioms A211384Rounding.OriginFace.power
