import A211384TripleRatio

/-!
# A sharp alternative for a drop at three primes
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple

variable {p q r : ℕ}

theorem eight (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) : 8 ≤ p*q*r :=
  Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le

/-- The second alternative specifies both multipliers exactly. -/
theorem split_drop (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    (a (p*q*r)*singles p q r ≤ pairs p q r*overlap p q r ∧
      3*a (p*q*r-1)*singles p q r < 2*(pairs p q r*overlap p q r)) ∨
    (mult 2 (p*q*r-1)=3 ∧ a (p*q*r)=2*M (p*q*r) ∧
      M (p*q*r)*singles p q r = pairs p q r*overlap p q r) := by
  have hn := eight hp hq hr
  have hd := modulus_product hp hq hr
  have hpos := Nat.mul_pos (pairs_pos hp.pos hq.pos hr.pos) (overlap_pos hp.pos q r)
  have hs := singles_pos hp.pos hq.pos hr.pos
  have h := Nat.mul_lt_mul_of_pos_right (drop_two hn hv hw).1 hs
  rw [mul_assoc 2] at h
  suffices a (p*q*r)*singles p q r ≤ pairs p q r*overlap p q r ∨
      (mult 2 (p*q*r-1)=3 ∧ a (p*q*r)=2*M (p*q*r) ∧
        M (p*q*r)*singles p q r = pairs p q r*overlap p q r) from
    this.imp_left fun hb => ⟨hb,by omega⟩
  rcases (sharp_drop hn hv hw).2 with ha|⟨ha,hb,_⟩
  · rw [ha]
    exact .inl (Nat.le_of_dvd hpos hd)
  obtain ⟨k,hk⟩ := hd
  have hk' := Nat.pos_of_mul_pos_left (hk ▸ hpos : 0 < M (p*q*r)*singles p q r*k)
  by_cases h₁ : k=1
  · exact .inr ⟨hb,ha,by rw [hk,h₁,mul_one]⟩
  left
  rw [ha,mul_assoc,hk,mul_comm _ k]
  exact Nat.mul_le_mul_right _ (by omega)

theorem narrow (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (h : 2*(pairs p q r*overlap p q r) ≤ 3*a (p*q*r-1)*singles p q r) :
    mult 2 (p*q*r-1)=3 ∧ a (p*q*r)=2*M (p*q*r) ∧
    M (p*q*r)*singles p q r = pairs p q r*overlap p q r :=
  (split_drop hp hq hr hv hw).resolve_left fun hh => h.not_gt hh.2

theorem obstruction (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    3*a (p*q*r-1)*singles p q r < 4*(pairs p q r*overlap p q r) ∧
    a (2*(p*q*r)-1)*singles p q r < 4*(pairs p q r*overlap p q r) := by
  have hn := eight hp hq hr
  have hh := Nat.le_of_dvd
    (Nat.mul_pos (pairs_pos hp.pos hq.pos hr.pos) (overlap_pos hp.pos q r))
    (modulus_product hp hq hr)
  have h := (drop_two hn hv hw)
  have hb := Nat.mul_le_mul_right (singles p q r)
    (show a (p*q*r)≤2*M (p*q*r) by rcases h.2.1 with h|h <;> omega)
  rw [mul_assoc 2] at hb
  have hs := singles_pos hp.pos hq.pos hr.pos
  have h₀ := Nat.mul_lt_mul_of_pos_right h.1 hs
  have h₁ := Nat.mul_lt_mul_of_pos_right ((double_iff (by omega) |>.mp hv).1) hs
  rw [mul_assoc 2] at h₀ h₁
  constructor <;> omega
end Triple

end A211384Short
#print axioms A211384Short.Triple.split_drop
#print axioms A211384Short.Triple.narrow
#print axioms A211384Short.Triple.obstruction
