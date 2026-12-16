import A211384SuperTripleThirdPrimes

/-!
# Earlier prime grids or simultaneous large decreases at both binary pairs

The thresholds for the two conclusions vary with the recovered cost.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
namespace Third
variable {i j K L k E u v h m n : ℕ}

def Tables (q r B L K : ℕ) :=
  PrimeTable 90 142 1 q r B L K ∨ PrimeTable 67 96 2 q r B L K

def Obstruction (q r B E L K : ℕ) :=
  Tables q r B L K ∨ Tables r q B L K ∨
    (Wide E q ∧ Wide E r)

theorem either_table (hK : 0<K) (C : ℕ) :
    ∃ m, ∀ q r, m≤q → m≤r → ∀ E B L, L.factorial^3≤B →
      E*B^2*Q 4 (q*r)^2 ≤ C*(Q 2 q*Q 2 r)^2 →
      Obstruction q r B E L K := by
  obtain ⟨a,ha⟩ := table hK (by decide : 0<90) (by decide : 0<142)
  obtain ⟨b,hb⟩ := table hK (by decide : 0<67) (by decide : 0<96)
  obtain ⟨c,hc⟩ := eventually_atTop.mp (alternative C)
  refine ⟨a+b+c+1,fun q r hq hr E B L hL hh => ?_⟩
  by_cases he : ¬Wide E r
  · left
    rcases hc r (by omega) q E B (by omega) he hh with h|h
    · exact .inl (ha q r (by omega) (by omega) 1 B L hL h)
    exact .inr (hb q r (by omega) (by omega) 2 B L hL h)
  right
  by_cases he' : ¬Wide E q
  · left
    rw [mul_comm q r,mul_comm (Q 2 q)] at hh
    rcases hc q (by omega) r E B (by omega) he' hh with h|h
    · exact .inl (ha r q (by omega) (by omega) 1 B L hL h)
    exact .inr (hb r q (by omega) (by omega) 2 B L hL h)
  exact .inr ⟨not_not.mp he',not_not.mp he⟩

theorem prime_low (hK : 0<K) (C G : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B L, q≤r → q.Prime → r.Prime →
      a (4*(q*r)) ≤ G*M (2*q*r) →
      L.factorial^3≤B → E*B^2 ≤ C*deficit q r^2 →
      Obstruction q r B E L K := by
  obtain ⟨m,hm⟩ := either_table hK (C*G^2)
  filter_upwards [eventually_ge_atTop m] with q hq₀ r E B L ho hq hr ha hL he
  apply hm q r hq₀ (hq₀.trans ho) E B L hL
  have hj : Q 4 (q*r) ≤ G*joint q r := by
    apply Nat.le_of_mul_le_mul_right _ (apos (Nat.mul_pos hq.pos hr.pos))
    rw [mul_Q,mul_assoc G,←joint_M hq hr]
    exact ha
  apply (Nat.mul_le_mul he (Nat.pow_le_pow_left hj 2)).trans_eq
  unfold deficit
  rw [←joint_identity q r]
  ring

theorem at_drop (hK : 0<K) (C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B L, q≤r → q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      L.factorial^3≤B → E*B^2 ≤ C*deficit q r^2 →
      Obstruction q r B E L K := by
  filter_upwards [prime_low hK C 4] with q h r E B L ho hq hr hv hw hL he
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
  have ha := two_m (by omega) hv hw
  rw [show 2*(2*q*r)=4*(q*r) by ring] at ha
  exact h r E B L ho hq hr ha hL he

theorem linear (hK : 0<K) (C E L : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q≤r → q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      Obstruction q r (max C (L.factorial^3)*deficit q r) E L K := by
  filter_upwards [at_drop hK (E*(max C (L.factorial^3))^2)]
    with q h r ho hq hr hv hw
  apply h r E _ L ho hq hr hv hw
  · exact (le_max_right ..).trans (Nat.le_mul_of_pos_right _ (deficit_pos hq.pos hr.pos))
  exact le_of_eq (by ring)

end Third
end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.either_table
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.at_drop
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.linear
