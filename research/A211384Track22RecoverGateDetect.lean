import A211384Track22RecoverGateRead

/-!
# A necessary and sufficient one-step rounding test at a large multiplier
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem last_allowed (hp : 1 < p) (hi : 3 ≤ i) :
    gate p i (Q p i-1) = Q p i-K p i := by
  have hh := q_pos (by omega : 0 < p) (by omega : 0 < i)
  have hk := pitch_pos hp (by omega : 0 < i)
  obtain ⟨t,ht⟩ := pitch_dvd hp hi
  have hr := Nat.pos_of_mul_pos_left (ht ▸ hh : 0 < K p i*t)
  have hv : (Q p i-1)/K p i = t-1 := by
    apply Nat.le_antisymm
    · have := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm t];omega :
        Q p i-1 < t*K p i)
      omega
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm t]
    omega
  rw [gate,hv,Nat.sub_mul,Nat.one_mul,Nat.mul_comm t,ht]

theorem detect (hp : 1 < p) (hi : 3 ≤ i) (hm : a i < multiplier (p*i)) :
    a i = a (i-1)+1 ↔ a (p*i-1) < gate p i (Q p i-1)*(a (i-1)+2) := by
  have hh := q_pos (by omega : 0 < p) (by omega : 0 < i)
  have hg := (gate_iff hp hi).mp (by omega : Q p i-1 < Q p i)
  constructor
  · intro he
    have hc := Nat.mul_le_mul_right (K p i) (show a i+1 ≤ multiplier (p*i) by omega)
    rw [multi_quot hp (by omega),Nat.add_mul,Nat.one_mul,Nat.mul_comm (a i)] at hc
    have hv := (late_band hp hi hm).2
    rw [last_allowed hp hi,show a (i-1)+2=a i+1 by omega,Nat.sub_mul,
      Nat.mul_add,Nat.mul_add (K p i),Nat.mul_one,Nat.mul_one]
    omega
  intro hl
  have := Nat.lt_of_mul_lt_mul_left (hg.trans_lt hl)
  have := gap (Nat.sub_le i 1)
  omega

theorem power_detect (hp : IsPrime p) (hi : 3 ≤ p^s) (d : ℕ) :
    ∃ r, d < r ∧
      (a (p^s) = a (p^s-1)+1 ↔
        a (p^r*p^s-1) < gate (p^r) (p^s) (Q (p^r) (p^s)-1)*(a (p^s-1)+2)) := by
  obtain ⟨r,hr,hm⟩ := multiple_power_multiplier hp (a (p^s)) d s
  have hu := hp.large.trans_le (Nat.le_self_pow (by omega : r ≠ 0) p)
  exact ⟨r,hr,detect hu hi hm⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.last_allowed
#print axioms A211384Rounding.LastFall.detect
#print axioms A211384Rounding.LastFall.power_detect
