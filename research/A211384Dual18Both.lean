import A211384Dual18Test

/-!
# Applying the simultaneous divisibility tests on the 4,5,6 branch
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

open A211384Short.Triple (singles)

theorem Ladder.even_multiple (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    2 * M (p*q*r) ∣ twicePairs p q r := by
  have h₀ := lower_twice hp hq hr (one_dvd _) (one_dvd _) (one_dvd _)
  rw [one_mul] at h₀
  have h₁ := pos _ (Nat.mul_pos hp.pos hq.pos)
  have h₂ := pos _ (Nat.mul_pos hp.pos hr.pos)
  have h₃ := pos _ (Nat.mul_pos hq.pos hr.pos)
  have h₄ : (M (p*q*r)).factorization 2 = val (p*q) 2 := by
    have hx := h.two
    unfold val at hx ⊢
    rw [A211384OddTriple.triple_lcm hp hq hr,Nat.factorization_lcm
      (Nat.lcm_pos h₂ h₃).ne' h₁.ne',Nat.factorization_lcm h₂.ne' h₃.ne',
      Finsupp.sup_apply,Finsupp.sup_apply]
    omega
  obtain ⟨m,hm⟩ := h₀
  rw [hm,mul_comm 2]
  apply Nat.mul_dvd_mul_left
  by_contra he
  have h₅ : 2*a (p*q) ∣ twicePairs p q r := by
    unfold twicePairs
    rw [mult_eq 2 (p*q),h.qv]
    exact (Nat.mul_dvd_mul_right (by decide : 2∣6) _).trans (Nat.dvd_lcm_right ..)
  rw [hm] at h₅
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have h₆ := modulus_pos (by omega : 3≤p*q*r)
  have h₇ : 0< m := Nat.pos_of_ne_zero (by intro hh;rw [hh] at he;exact he (dvd_zero _))
  have h₈ := (Nat.factorization_le_iff_dvd (Nat.mul_pos (by decide : 0<2) h₁).ne'
      (Nat.mul_pos h₆ h₇).ne').mpr h₅ 2
  rw [Nat.factorization_mul (by decide : 2≠0) h₁.ne', Nat.factorization_mul h₆.ne' h₇.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd he,
    h₄,Nat.Prime.factorization_self Nat.prime_two] at h₈
  unfold val at h₈
  omega

def jointCharge (p q r : ℕ) :=
  Nat.lcm 9 (missing (mult 2 p*mult 2 q*mult 2 r) (60*gain3 p q r))

theorem Ladder.joint (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 3≤p) (hq' : 3≤q) (hr' : 3≤r) :
    jointCharge p q r ∣ defect p q r := by
  have hd := doubled hp hq hr (h.even_multiple hp hq hr)
  rw [h.qx,h.qy,h.qv,show 6*5*4=2*60 by decide,mul_assoc 2,mul_assoc 2] at hd
  have hpos (x : ℕ) (hx : x.Prime) : 0< mult 2 x :=
    (by decide : 0<2).trans_le (mult_lower hx.pos 2)
  exact Nat.lcm_dvd (h.nine hp hq hr hp' hq' hr')
    ((lift_iff (Nat.mul_pos (Nat.mul_pos (hpos p hp) (hpos q hq)) (hpos r hr))).mp
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd))

theorem Ladder.descent (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 3≤p) (hq' : 3≤q) (hr' : 3≤r)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)=M (p*q*r))
    (hl : a (p*q)*a (p*r)*g3 p q r ≤ 2*p^2*singles p q r*jointCharge p q r) :
    Earlier (2*(p*q*r)) :=
  Classical.byContradiction fun he => hl.not_gt
    (weighted_necessary hp hq hr hv he ha (h.joint hp hq hr hp' hq' hr'))

end A211384Dual18
#print axioms A211384Dual18.Ladder.descent
