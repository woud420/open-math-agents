import A211384Track22FiniteReturnLogFactorSet
import A211384Track22FiniteReturnLogChartsHigh

/-!
# Combining the six prime intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_log_ramp {S : Finset Nat} (h₀ : 64≤s) (hu : s<4096)
    (hs : Nat.Prime s)
    (hm : m+1=S.card) (hp : (∏ y∈S,y)≤z) (hh : ∀ y∈S, Nat.Prime y ∧ s≤y) :
    ∃ u, (u=6 ∨ 131≤s ∧ u=5) ∧
      Nat.log 2 s*m+Nat.log 2 s≤Nat.log 2 z ∧ ReturnRamp (Nat.log 2 s) u m (Nat.log 2 z) := by
  let i := Nat.log 2 s
  have hi : 6≤ i := Nat.le_log_of_pow_le (by decide) h₀
  have hv : i<12 := Nat.log_lt_of_lt_pow (by omega) hu
  have ht : 2^i<s := by
    apply Nat.lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega : s≠0))
    intro he
    have hd : 2∣s := by
      rw [←he]
      exact dvd_pow_self _ (by omega : i≠0)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp hd
    omega
  have hl (y : Nat) (hy : y∈S) := Nat.lt_of_lt_of_le ht (hh _ hy).2
  have ha := return_log_factor_lower hm hp hl
  have hc (hi' : 7≤ i) : 131≤s := by
    have hv := Nat.pow_le_pow_right (by decide : 0<2) hi'
    by_cases hb : s≤130
    · have : 129≤s := by omega
      interval_cases s <;> first | omega | contradiction
    omega
  have hd (j : Nat) (hj : i=j) {u b p r : Nat} {T : Finset Nat}
      (ht : ReturnRampTable j u b p r T) :
      ReturnRamp i u m (Nat.log 2 z) := by
    rw [←hj] at ht
    exact (ht.infinite (fun y hy=>⟨(hh y hy).1,hl y hy⟩) hm).mono
      (Nat.log_mono_right hp)
  by_cases he : i=6
  · exact ⟨6,.inl rfl,ha,hd 6 he return_ramp_6⟩
  refine ⟨5,.inr ⟨hc (by omega),rfl⟩,ha,?_⟩
  have : i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases this with h|h|h|h|h
  · exact hd 7 h return_ramp_7
  · exact hd 8 h return_ramp_8
  · exact hd 9 h return_ramp_9
  · exact hd 10 h return_ramp_10
  · exact hd 11 h return_ramp_11

end A211384Rounding
#print axioms A211384Rounding.return_log_ramp
