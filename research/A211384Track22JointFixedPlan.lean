import A211384Track22JointFixedTwenty
import A211384Track22FiniteFixed

/-!
# Local compression between consecutive deletion indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- At a wide gap the first quotient can be charged twice.
At a short gap, charge the next quotient once as well. -/
structure FixedPlan (p k : Nat) : Prop where
  prime : IsPrime p
  lower : 23≤p
  upper : p≤35
  residue : p%3=2
  square : ∀ {n x t b}, Prior n → 10000≤x → 2*(p*x)+100≤t → 2*(p*t)<n →
    Q 2 x≤b → Q 2 (p*x)≤b → Q 2 t≤b → Q 2 (p*t)≤b → Q p x^2≤b^k*Q p t
  short : ∀ {n y z t b}, Prior n → 10000≤y → 6*y≤z → 2*z≤p*y → 6*(p*z)≤t →
    2*(p*t)<n → Q 2 y≤b → Q 2 (p*y)≤b → Q 2 z≤b → Q 2 (p*z)≤b →
    Q 2 t≤b → Q 2 (p*t)≤b → Q p y^2*Q p z≤b^k*Q p t

theorem twentyThreePrime : IsPrime 23 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<23) hd
  revert hd
  interval_cases d <;> decide

theorem twentyNinePrime : IsPrime 29 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<29) hd
  revert hd
  interval_cases d <;> decide

theorem fixed_plan_of_middle (hp : IsPrime p) (hl : 23≤p) (hu : p≤29) (hr : p%3=2)
    (hm : ∀ {n y z t b}, Prior n → 10000≤y → 6*y≤z → 2*z≤p*y → 6*(p*z)≤t →
      2*(p*t)<n → Q 2 y≤b → Q 2 (p*y)≤b → Q 2 z≤b → Q 2 (p*z)≤b →
      Q 2 t≤b → Q 2 (p*t)≤b → Q p y≤b^6*Q 3 ((t+2)/3)) :
    FixedPlan p 17 := by
  refine ⟨hp,hl,by omega,hr,?_,?_⟩
  · intro n x t b h hx ht hn hc hf hh hg
    have hl' : OffFivePlan p 0 3 := ⟨.inl rfl,by omega,by omega,by omega,by omega⟩
    exact Nat.le_trans (h.off_five_square (by omega) hl' hx ht hn hc hf hh hg)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hc) (by decide)))
  intro n y z t b h hy hz he ht hn hc hf hg hi hj hk
  have ha := hm h hy hz he ht hn hc hf hg hi hj hk
  have := Nat.le_mul_of_pos_left t (by omega : 0<p)
  have hb := h.fixed_last (by omega) (by omega : 17≤p) hu (by have := Nat.le_mul_of_pos_left z (by omega : 0<p);omega) (by omega) hg hi hj
  have hi' := Nat.mul_le_mul hb (Nat.pow_le_pow_left ha 2)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_mul_mul_comm,←Nat.pow_add] at hi'
  rw [Nat.mul_comm _ (Q p z),Nat.pow_succ b 16,Nat.mul_assoc (b^16)]
  apply Nat.le_trans hi'
  apply Nat.mul_le_mul_left
  have := Nat.le_mul_of_pos_left z (by omega : 0<p)
  have ht' := h.off_five_pack_five (by omega : 21*4^0≤p) (by omega : 10000≤t) hn
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc b,quot]
  have hk' := Nat.mul_le_mul_right (a (p*t)) hk
  rw [quot] at hk'
  exact Nat.le_trans ht' hk'

end A211384Rounding
#print axioms A211384Rounding.twentyThreePrime
#print axioms A211384Rounding.twentyNinePrime
#print axioms A211384Rounding.fixed_plan_of_middle
