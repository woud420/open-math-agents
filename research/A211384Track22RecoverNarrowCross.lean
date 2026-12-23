import A211384Track22RecoverNarrowLate

/-!
# A large greedy jump strictly inside each of the two short intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def Burst (x y : ℕ) : Prop :=
  ∃ i, x < i ∧ i ≤ y ∧ ¬ i.Prime ∧
    a y < 3*(y-x)*(a i-a (i-1)) ∧ a y < 3*(y-x)*modulus i

theorem FirstTilt.burst (h : FirstTilt n z u v) (hx : 300 ≤ x)
    (hy : x < y) (hu : y ≤ 2*x) (hn : 2*x < n) (hl : 24*a x ≤ 13*a y) :
    Burst x y := by
  have hz := positive (by omega : 0 < x)
  obtain ⟨i,h₁,h₂,h₃⟩ := jump_share hy (by omega : a y < 3*(a y-a x))
  rw [Nat.mul_comm _ 3] at h₃
  have hh : 3 ≤ i := by omega
  have ht : 3*(y-x) ≤ a y := by
    have hp := h.by_two (by omega : 150 ≤ y/2) (by omega)
    have ha := term_mono (show 2*(y/2) ≤ y by omega)
    have := above (by omega : 1 < y/2)
    omega
  refine ⟨i,h₁,h₂,?_,h₃,h₃.trans_le (Nat.mul_le_mul_left _ ?_)⟩
  · intro he
    rw [prime_step (prime_iff.mpr he) hh,Nat.add_sub_cancel_left,Nat.mul_one] at h₃
    omega
  have := step_le hh
  omega

theorem FirstTilt.two_bursts (h : FirstTilt n z (2*z) (7*q))
    (hy : 3*z < 7*q) (hp : q.Prime) (hq : 540 ≤ q) :
    Burst z (2*q) ∧ Burst (3*q) (2*z) := by
  have hm : modulus (7*q) ≤ 13*a q :=
    semi_mod (prime_iff.mpr (by decide : Nat.Prime 7)) (prime_iff.mpr hp)
  have hn := h.floor
  obtain ⟨hu,hv,_⟩ := h.shrink_seven hy hp hq
  obtain ⟨h₁,h₂,ht,_⟩ := h.fast_pair hy (by omega : 150 ≤ q) (by omega) (by omega) hm
  have hh := h.by_two (by omega : 150 ≤ q) (by omega)
  exact ⟨h.burst (by omega) hu (by omega) (by omega) (by omega),
    h.burst (by omega) ht (by omega) (by omega) h₂⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.burst
#print axioms A211384Rounding.LastFall.FirstTilt.two_bursts
