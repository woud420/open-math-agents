import A211384Track22RecoverPowerRecord

/-!
# A polynomial lower bound at every sufficiently large scale
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {L : ℕ}

theorem power_record_scale (h : PowerWindow k L)
    (hs : 33*k ≤ 32*Nat.log 2 w) (ht : 32*Nat.log 2 w < 33*(k+1)) :
    ∃ d, 2 < d ∧ 3*d ≤ w ∧ w < Q 2 d^4352 := by
  have hl := h.low
  have hr := h.large
  have hm := h.margin
  obtain ⟨d,hd,hu,hg⟩ := h.record
  have he : 2 < d := by
    by_contra! he
    have hh : 4120+1 ≤ powerGain k L := hm.2.2
    rw [show d=2 by omega,show Q 2 2=2 by decide] at hg
    have hpow {i j : ℕ} (h : i ≤ j) : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) h
    exact hg.not_ge (hpow hh)
  have hw : w ≠ 0 := by
    intro hw
    rw [hw,Nat.log_zero_right] at hs
    omega
  refine ⟨d,he,?_,?_⟩
  · apply (Nat.mul_le_mul (by decide : 3 ≤ 2^2) hu).trans
    rw [←Nat.pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
      (Nat.pow_log_le_self 2 hw)
  have hh : (Nat.log 2 w+1)*(4120+1) ≤ powerGain k L*4352 := by omega
  have haux {a b c d : ℕ} (h : 2^a < b^c) (hd : d ≠ 0) : 2^(a*d) < (b^d)^c := by
    rw [Nat.pow_mul,←Nat.pow_mul b,Nat.mul_comm d,Nat.pow_mul b]
    exact Nat.pow_lt_pow_left h hd
  have ha := haux hg (by decide : 4352 ≠ 0)
  have hlt {e : ℕ} (he : e ≠ 0) : w^e < 2^((Nat.log 2 w+1)*e) := by
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w) he
  have h₁ := hlt (by decide : 4120+1 ≠ 0)
  have hfinal {x y a b e : ℕ} (hl : x^e < 2^a) (hm : a ≤ b) (hu : 2^b < y^e) : x < y :=
    Nat.lt_of_not_ge fun hx => (hl.trans_le (Nat.pow_le_pow_right (by decide) hm)).not_ge
      (hu.le.trans (Nat.pow_le_pow_left hx _))
  exact hfinal h₁ hh ha

theorem power_record_at (hw : 2^(1024+1) ≤ Nat.log 2 w) :
    ∃ d, 2 < d ∧ 3*d ≤ w ∧ w < Q 2 d^4352 := by
  let k := 32*Nat.log 2 w/33
  have hv {i : ℕ} (h : 2^(i+1) ≤ Nat.log 2 w) : 2^i ≤ k := by
    rw [Nat.pow_succ] at h
    unfold k
    omega
  have hh := hv (i:=1024) hw
  exact power_record_scale (power_record_window hh) (by unfold k;omega) (by unfold k;omega)

theorem FirstTie.polynomial (ht : FirstTie n z x y)
    (hb : 2^(1024+1) ≤ Nat.log 2 b) (hn : 2*b < n) :
    b < Q 2 b^4352 := by
  obtain ⟨d,hd,hu,he⟩ := power_record_at hb
  have hp : Q 2 d ≤ Q 2 b :=
    (Nat.le_succ _).trans (ht.lower (by decide : 2 ≤ 2) hd hu hn)
  have hpow (i : ℕ) : Q 2 d^i ≤ Q 2 b^i := Nat.pow_le_pow_left hp _
  exact he.trans_le (hpow _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_record_scale
#print axioms A211384Rounding.LastFall.power_record_at
#print axioms A211384Rounding.LastFall.FirstTie.polynomial
