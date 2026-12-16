import A211384TripleBalance

/-!
# Equality in the product bound fixes all three overlaps
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384OddTriple A211384GrowthTriple

variable {p q r : ℕ}

def Tight (p q r : ℕ) : Prop :=
  M (p*q*r)*singles p q r = pairs p q r*overlap p q r

theorem Tight.rotate (h : Tight p q r) : Tight q r p := by
  unfold Tight singles pairs overlap at *
  rw [show q*r*p=p*q*r by ring,mul_comm q p,mul_comm r p,
      Nat.gcd_comm _ (a p),← Nat.gcd_assoc]
  convert h using 1 <;> ring

theorem Tight.paid (h : Tight p q r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (a (p*r)).gcd (a (q*r)) = ((a p).gcd (a q)).lcm (a r) ∧
    part p q r = expense p q := by
  let L := (a (p*r)).lcm (a (q*r))
  let g := (a p).gcd (a q)
  have ha : ((a p).lcm (a q))* expense p q = a (p*q) :=
    Nat.mul_div_cancel' (Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have hs := Nat.mul_pos (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos))
    (Nat.mul_pos (Nat.lcm_pos (pos _ (Nat.mul_pos hp.pos hr.pos))
      (pos _ (Nat.mul_pos hq.pos hr.pos))) (overlap_pos hp.pos q r))
  have he : part p q r*(g.lcm (a r)) = expense p q*((a (p*r)).gcd (a (q*r))) := by
    apply Nat.eq_of_mul_eq_mul_left hs
    calc
      _ = (part p q r * L) * ((g*((a p).lcm (a q))) *
          a r) := by
        rw [show g*((a p).lcm (a q))*a r = ((a p).lcm (a q)) *
          (g.gcd (a r)*g.lcm (a r)) by rw [Nat.gcd_mul_lcm g (a r)];ring]
        change _ * (L * (g.gcd (a r))) * _ = _
        ring
      _ = M (p*q*r)*singles p q r := by
        rw [part_eq hp hq hr]
        unfold L singles g
        rw [Nat.gcd_mul_lcm]
      _ = pairs p q r*overlap p q r := h
      _ = _ := by
        unfold pairs
        rw [←ha,mul_assoc _ (a (p*r)) (a (q*r)),←Nat.gcd_mul_lcm (a (p*r)) (a (q*r))]
        ring
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pos _ (Nat.mul_pos hp.pos hr.pos)))
    (reserve p q r)
  have hc : part p q r ≤ expense p q := cost_le hp.pos hq.pos r
  have h₀ : 0 < part p q r := cost_pos hp.pos hq.pos r
  have h₁ := Nat.lcm_pos (Nat.gcd_pos_of_pos_left (a q) (pos _ hp.pos)) (pos _ hr.pos)
  have hg' : (a (p*r)).gcd (a (q*r)) = g.lcm (a r) := by
    apply le_antisymm _ hg
    apply Nat.le_of_mul_le_mul_left _ h₀
    exact (Nat.mul_le_mul_right _ hc).trans he.symm.le
  rw [hg'] at he
  exact ⟨hg', Nat.eq_of_mul_eq_mul_right h₁ he⟩

end Triple

end A211384Short
#print axioms A211384Short.Triple.Tight.rotate
#print axioms A211384Short.Triple.Tight.paid
