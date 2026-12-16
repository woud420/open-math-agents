import A211384TripleCharge

/-!
# Only one odd pair can supply the factor three at equality
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple

variable {p q r : ℕ}

theorem Tight.noloss (h : Tight p q r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ht : LocalTest (p*q*r) 2 4) (i j k : ℕ) : losses p q r i j k=1 := by
  have hd := recover_div hp hq hr ht i j k
  rw [←h] at hd
  have hn := eight hp hq hr
  have hb := Nat.mul_pos (modulus_pos (by omega : 3 ≤ p*q*r)) (singles_pos hp.pos hq.pos hr.pos)
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left hb (by rwa [mul_one]))

theorem Tight.double_coprime (h : Tight p q r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ht : LocalTest (p*q*r) 2 4) :
    (expense p q).Coprime (missing (mult 2 (p*q)) 4) := by
  have h₀ := h.noloss hp hq hr ht 1 0 0
  simp only [losses,lost,pow_zero,pow_one,Nat.gcd_one_right,mul_one] at h₀
  exact h₀

theorem Tight.single_three (h : Tight p q r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : ¬2∣p) (ho' : ¬2∣q) (ho'' : ¬2∣r) (hd : 3∣M (p*q*r)) :
    (3∣a (p*q) ∧ ¬3∣a (p*r) ∧ ¬3∣a (q*r)) ∨
    (3∣a (p*r) ∧ ¬3∣a (p*q) ∧ ¬3∣a (q*r)) ∨
    (3∣a (q*r) ∧ ¬3∣a (p*q) ∧ ¬3∣a (p*r)) := by
  have alone {x y X Y Z : ℕ} (hx : a x%3=1) (hy : a y%3=1)
      (ha : X.gcd (Y.lcm Z) = (a x).lcm (a y)) (hX : 3∣X) :
      ¬3∣Y ∧ ¬3∣Z := by
    have hn : ¬3∣Y.lcm Z := by
      intro ht
      have h₀ := Nat.dvd_gcd hX ht
      rw [ha] at h₀
      have := Nat.prime_three.dvd_mul.mp (h₀.trans (Nat.lcm_dvd_mul ..))
      omega
    exact ⟨fun h₀ => hn (h₀.trans (Nat.dvd_lcm_left ..)),fun h₀ => hn (h₀.trans (Nat.dvd_lcm_right ..))⟩
  have ha := odd_prime_mod hp ho
  have hb := odd_prime_mod hq ho'
  have hc := odd_prime_mod hr ho''
  have hh := dvd_mul_of_dvd_left hd (singles p q r)
  rw [h,pairs] at hh
  have hn : ¬3∣overlap p q r := by
    intro ht
    have : 3∣a r := ht.trans (Nat.gcd_dvd_right ..)
    omega
  rcases Nat.prime_three.dvd_mul.mp ((Nat.prime_three.dvd_mul.mp hh).resolve_right hn) with h₁|h₁
  · rcases Nat.prime_three.dvd_mul.mp h₁ with h₂|h₂
    · exact .inl ⟨h₂,alone ha hb (h.no_overlap hp hq hr) h₂⟩
    have hd' := h.rotate.rotate.no_overlap hr hp hq
    rw [mul_comm r p,mul_comm r q,Nat.lcm_comm (a (q*r)) (a (p*q))] at hd'
    exact .inr (.inl ⟨h₂,alone hc ha hd' h₂⟩)
  have hd' := h.rotate.no_overlap hq hr hp
  rw [mul_comm q p,mul_comm r p] at hd'
  exact .inr (.inr ⟨h₁,alone hb hc hd' h₁⟩)

end Triple

end A211384Short
#print axioms A211384Short.Triple.Tight.noloss
#print axioms A211384Short.Triple.Tight.double_coprime
#print axioms A211384Short.Triple.Tight.single_three
