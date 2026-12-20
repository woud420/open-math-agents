import A211384Track22FiniteGreedyOriginUniform
import A211384Track22FiniteJointLossOrigin
import A211384Track22OriginCornerSplit
import A211384Track22OriginCornerPrice

/-!
# Retaining a large power in either the final multiplier or the true denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_halves (hb' : 0<b) (ht : IsPrime t) (hb : b*b<t^n) (hd : t^n∣x*y) :
    ∃ v, 0<v ∧ b<t^v ∧ t^v∣t^n ∧ (t^v∣x ∨ t^v∣y) := by
  by_cases hn : n=0
  · rw [hn,Nat.pow_zero] at hb
    have h₀ : b<1 := by
      by_contra! he
      exact Nat.not_le_of_gt hb (Nat.mul_le_mul he he)
    exact False.elim (by omega)
  let v := (n+1)/2
  have he : 0<v := by unfold v;omega
  have hu : b<t^v := by
    by_contra! hh
    apply Nat.not_le_of_gt hb
    apply le_trans _ (Nat.mul_le_mul hh hh)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt ht.large) (by unfold v;omega)
  refine ⟨v,he,hu,Nat.pow_dvd_pow _ (by unfold v;omega),?_⟩
  by_cases hx : t^v∣x
  · exact .inl hx
  exact .inr (corner_split_power (u:=v-1) ht
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold v;omega)) hd)
    (by rwa [Nat.sub_add_cancel he]))

theorem origin_choice (hp : 1<p) (hq : 1<q) (hz : 1<z)
    (hb : 0<b) (ht : IsPrime t) (hw : b*b<t^n) (hd : t^n∣requirement p q z) :
    ∃ v, 0<v ∧ b<t^v ∧ t^v∣t^n ∧ OriginEither p q z b (t^v) := by
  have hx := Nat.mul_le_mul (by omega : 2≤p) (by omega : 2≤q)
  have hm := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
  obtain ⟨v,hv,hh,hd',he⟩ := origin_halves hb ht hw (x:=lossDiv p q z) (y:=multiplier (p*q*z))
    (Nat.dvd_trans hd (by
                         rw [need_greedy (by omega) (by omega) (by omega)]
                         exact (residual_spec (requirement_pos (by omega)
                           (by omega) (by omega))).mp (Nat.dvd_refl _)))
  refine ⟨v,hv,hh,hd',?_⟩
  rcases he with he|he
  · exact Or.inl he
  exact Or.inr ⟨he,shift_mult_le (by omega) (lt_of_lt_of_le hh
    (Nat.le_of_dvd (mul_pos_of_step (by omega)) he))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_halves
#print axioms A211384Rounding.origin_choice
