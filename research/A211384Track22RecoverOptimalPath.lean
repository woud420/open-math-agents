import A211384Track22RecoverOptimalWider

/-!
# At close prime endpoints the doubling quotient strictly falls and then recovers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.prime_split (h : BestTie n z x y) (hp : x.Prime)
    (hq : y.Prime) (hl : x ≤ y) (hx₀ : 3*z ≤ x) (hs : 2*s=y-1) (hi : s+3 ≤ x)
    (hb : 2 < b) (hu : b < z) (he : z < 2*b) (ht : 3*b ≤ s)
    (hg : (y-1)^2 < (n+1)*(2*b)) :
    Q 2 (s+1) < Q 2 s ∧ Q 2 s < Q 2 (3*s) := by
  have hz := h.after_two
  have hx := h.left
  have hy := h.right
  have hf := h.floor
  have hh : 6*s < n := by
    have ha := Nat.mul_le_mul_right y hx₀
    rw [Nat.mul_right_comm 3] at ha
    have := Nat.lt_of_mul_lt_mul_right (ha.trans_lt h.fit)
    omega
  have hr := h.lower (by decide : 2 ≤ 2) hb ht (by omega)
  have hh' := h.larger he (by omega : 2*(2*b) ≤ y-1) (by omega : 3*(2*b) ≤ y-1)
    (by rwa [←sq])
  have hc := (Nat.mul_lt_mul_of_pos_right hh' (positive (by omega : 0 < z)))
  rw [Nat.mul_right_comm (a n),←sq] at hc
  have hc := hc.trans_le (Nat.mul_le_mul_right _ h.contact)
  obtain ⟨hd,hw⟩ := h.prime_width hp hq hl hs hi
  have hv := prime_step (prime_iff.mpr hq) (by omega)
  have hd' : 3*a b ≤ a s := by
    have h₁ := h.lower_odd (t:=b) (by decide : 3 ≤ 3) (by decide : 2 < 3)
    by_cases hl' : 3 ≤ b ∧ b < 6
    · have h₂ := term_mono (show b ≤ 5 by omega)
      have h₃ := term_mono (show 9 ≤ s by omega)
      rw [show a 5=7 by decide] at h₂
      rw [show a 9=20 by decide] at h₃
      by_cases hb' : b ≤ 4
      · have := term_mono hb'
        rw [show a 4=6 by decide] at this
        omega
      have := term_mono (show 10 ≤ s by omega)
      rw [show a 10=21 by decide] at this
      omega
    have h₂ := Nat.mul_le_mul_right (a b) (h₁ (by omega : 2*3 ≤ b) (by omega))
    rw [quot,show Q 3 3=5 by decide] at h₂
    have := term_mono ht
    omega
  refine ⟨?_,h.lower (by decide : 2 ≤ 2) (by omega) le_rfl (by omega)⟩
  by_contra! hj
  obtain ⟨_,_,h₁⟩ := half_or_drop (by omega) hw hj
  rw [h₁] at hd
  have h₂ := Nat.mul_le_mul_left (Q 2 s-1) (term_mono (by omega : s ≤ x-1))
  have h₃ := q_pos (by decide : 0 < 2) (by omega : 0 < s)
  have h₄ := Nat.le_mul_of_pos_left (a s) h₃
  have hm : (Q 2 s-1)*(a (x-1)-a s) ≤ a s+1 := by
    rw [Nat.mul_sub,Nat.sub_mul (Q 2 s) 1 (a s),Nat.one_mul]
    rw [Nat.sub_mul (Q 2 s) 1 (a s),Nat.one_mul] at h₂
    rw [←quot 2 s] at hd
    omega
  rw [prime_step (prime_iff.mpr hp) (by omega),hv,←hs,←quot 2 b] at hc
  exact split_impossible h₃ (positive (by omega)) (quot 2 s) hd'
    (strict_index hu) (term_mono (by omega)) hr hm hc

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.prime_split
