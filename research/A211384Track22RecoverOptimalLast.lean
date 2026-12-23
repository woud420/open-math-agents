import A211384Track22RecoverOptimalOffset

/-!
# The last prime offset either gives descent or a return before the contact
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.prime_last (h : BestTie n z x y) (hp : x.Prime)
    (hq : y.Prime) (hl : x ≤ y) (hx : x=3*z+2) (hs : 2*s=y-1)
    (hs' : 25 ≤ s) :
    Earlier n ∨ (Q 2 (s+1) < Q 2 s ∧ Q 2 s < Q 2 (3*s)) := by
  have hz := h.after_two
  have ht := h.right
  have hv := h.floor
  have ho := (h.prime_spread hp hq hl).2
  have h₀ := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hy : x+2 ≤ y := by omega
  have sw : FirstTie n z y x := by
    refine ⟨⟨h.base,by omega,by omega,?_,?_⟩,h.late,h.before,h.last⟩
    · rw [Nat.mul_comm];exact h.fit
    rw [Nat.mul_comm (a y)];exact h.contact
  have hb := sw.box
  have hi : s+3 ≤ x := by omega
  have h₃ : ¬3 ∣ y := by
    intro he
    have := (Nat.dvd_prime hq).mp he
    omega
  by_cases hd : 3 ∣ s
  · obtain ⟨b,rfl⟩ := hd
    have hm : (y-1)*z ≤ x*(2*b) := by
      rw [←hs,hx]
      nlinarith
    have he := Nat.mul_le_mul_right (y-1) hm
    have hw := Nat.mul_le_mul_right (2*b) (Nat.mul_le_mul_left x (Nat.sub_le y 1))
    have hh := Nat.mul_lt_mul_of_pos_right h.fit (by omega : 0 < 2*b)
    rw [Nat.mul_right_comm (y-1),Nat.mul_right_comm x] at he
    rw [Nat.mul_right_comm (n+1)] at hh
    have hg : (y-1)^2 < (n+1)*(2*b) := by
      rw [sq]
      exact Nat.lt_of_mul_lt_mul_right ((he.trans hw).trans_lt hh)
    exact .inr (h.prime_split hp hq hl (by omega) hs hi (by omega) (by omega)
      (by omega) le_rfl hg)
  have hc : ¬(s+1).Prime := by
    intro hi'
    have : 3 ∣ s+1 := by
      rcases (show s%3=0 ∨ s%3=1 ∨ s%3=2 by omega) with ht'|ht'|ht'
      · exact (hd (Nat.dvd_of_mod_eq_zero ht')).elim
      · exact (h₃ (show 3 ∣ y from ⟨2*(s/3)+1,by omega⟩)).elim
      exact ⟨s/3+1,by omega⟩
    have := (Nat.dvd_prime hi').mp this
    omega
  have hh : 6*s < n := by
    have ha := Nat.mul_le_mul_right y (show 3*z ≤ x by omega)
    rw [Nat.mul_right_comm 3] at ha
    have := Nat.lt_of_mul_lt_mul_right (ha.trans_lt h.fit)
    omega
  by_cases hf : Q 2 (s+1) < Q 2 s
  · exact .inr ⟨hf,h.lower (by decide : 2 ≤ 2) (by omega) le_rfl (by omega)⟩
  have ha := (half_or_drop (by omega) (h.prime_width hp hq hl hs hi).2 (by omega)).2.1
  exact .inl ⟨s+1,by omega,by omega,hc,by omega,by omega,by
    rw [←a_eq,←a_eq,Nat.add_sub_cancel];exact ha⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.prime_last
