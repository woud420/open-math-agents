import A211384Track22RecoverNarrowFactor

/-!
# Two separate recoveries by a factor exceeding 695 at the same earlier composite
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure SevenLow (z q i : ℕ) : Prop where
  lo : z < i
  hi : i ≤ 2*q
  composite : ¬i.Prime
  drop : DoubleFall i
  term : a (2*q) ≤ 58*a i
  jump : a (2*q) < 58*(2*q-z)*(a i-a (i-1))
  two : 695*Q 2 i < Q 2 z
  three : 695*Q 3 i < Q 2 z

theorem FirstTilt.seven_low (h : FirstTilt n z (2*z) (7*q))
    (hy : 3*z < 7*q) (hp : q.Prime) (hq : 4419 ≤ q) :
    ∃ i, SevenLow z q i := by
  have hm : modulus (7*q) ≤ 13*a q :=
    semi_mod (prime_iff.mpr (by decide : Nat.Prime 7)) (prime_iff.mpr hp)
  obtain ⟨hu,hv,_⟩ := h.shrink_seven hy hp (by omega)
  have hn := h.floor
  have hh := h.by_two (by omega : 150 ≤ q) (by omega)
  have hl := h.joint_mass hy hu.le (by omega) (by omega) hm (by omega) hh le_rfl
  obtain ⟨i,h₁,h₂,hd,ht,hg⟩ := joint_top hl
  have hi : ¬ i.Prime := by
    intro he
    rw [prime_step (prime_iff.mpr he) (by omega),Nat.add_sub_cancel_left,Nat.mul_one] at hg
    have := above (by omega : 1 < q)
    omega
  have hs := h.many_levels hy hm ht (by omega : 2*i ≤ 7*q) hq (by omega)
  have hr := h.many_levels hy hm ht (by omega : 3*i ≤ 7*q) hq (by omega)
  exact ⟨i,h₁,h₂,hi,hd,ht,hg,by omega,by omega⟩

theorem FirstTilt.seven_return (h : FirstTilt n z (2*z) (7*q)) (hy : 3*z < 7*q) :
    Q 2 z ≤ Q 2 (3*z) ∧ Q 2 z ≤ Q 3 (2*z) := by
  have hz := h.base
  have hn := h.floor
  have ht : Q 2 z ≤ Q 3 z := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < z))
    rw [quot,quot]
    exact term_mono (by omega)
  exact ⟨h.binary_pre hz le_rfl (by omega),ht.trans (h.ternary_pre hz le_rfl (by omega))⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.seven_low
#print axioms A211384Rounding.LastFall.FirstTilt.seven_return
