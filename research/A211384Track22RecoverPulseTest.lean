import A211384Track22RecoverPulseRead

/-!
# A universal necessary and sufficient recovery test for earlier counterexamples
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem gain_test (hi : 1 < i) (c d : ℕ) :
    a i = a (i-1)+1 ↔
    ∀ p, d < p → c * Q p (i-1) < Q p i →
      a (p*i-1) < Q p i * (a (i-1)+1) := by
  constructor
  · intro he p hp _
    rw [←he,quot]
    have ht := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < i)
    have := gap (Nat.sub_le (p*i) 1)
    omega
  intro hh
  obtain ⟨p,hp,hg,hr⟩ := late_gain_read hi c d
  have hl := hh p hp hg
  rw [Nat.mul_comm (Q p i)] at hl
  have := (Nat.div_lt_iff_lt_mul (q_pos (by omega : 0 < p) (by omega : 0 < i))).mpr hl
  have := gap (Nat.sub_le i 1)
  omega

theorem earlier_gain_test (n c d : ℕ) :
    Earlier n ↔ ∃ i, i < n ∧ 1 < i ∧ ¬Nat.Prime i ∧ i ≠ 10 ∧ i ≠ 25 ∧
      ∀ p, d < p → c * Q p (i-1) < Q p i →
        a (p*i-1) < Q p i * (a (i-1)+1) := by
  constructor
  · rintro ⟨i,hl,hi,hn,ha,hb,he⟩
    exact ⟨i,hl,hi,hn,ha,hb,(gain_test hi c d).mp (by rwa [a_eq,a_eq])⟩
  rintro ⟨i,hl,hi,hn,ha,hb,he⟩
  exact ⟨i,hl,hi,hn,ha,hb,by rw [←a_eq,←a_eq];exact (gain_test hi c d).mpr he⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gain_test
#print axioms A211384Rounding.LastFall.earlier_gain_test
