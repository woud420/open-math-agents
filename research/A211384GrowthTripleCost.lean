import A211384GrowthTripleMonotone

/-!
# The cost of the two smaller primes, after removing previously supplied terms
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}


/-- The additional factor paid by the cofactor pq. -/
def cost (p q r : ℕ) := missing (a (p*q)) ((a (p*r)).lcm (a (q*r)))

def common (p q r : ℕ) := (mult p r).gcd (mult q r)

def expense (p q : ℕ) := a (p*q) / ((a p).lcm (a q))

theorem cost_dvd (hp : 0<p) (hq : 0<q) (r : ℕ) :
    cost p q r ∣ expense p q := by
  unfold cost
  apply (lift_iff (pos _ (Nat.mul_pos hp hq))).mp
  have h : (a p).lcm (a q) ∣ (a (p*r)).lcm (a (q*r)) :=
    Nat.lcm_dvd ((term_dvd (dvd_mul_right p r)).trans (Nat.dvd_lcm_left ..))
      ((term_dvd (dvd_mul_right q r)).trans (Nat.dvd_lcm_right ..))
  have hs : (a p).lcm (a q) ∣ a (p*q) :=
    Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))
  have ht := Nat.mul_dvd_mul_right h (expense p q)
  unfold expense at *
  rwa [Nat.mul_div_cancel' hs] at ht

theorem cost_le (hp : 0<p) (hq : 0<q) (r : ℕ) :
    cost p q r ≤ expense p q :=
  Nat.le_of_dvd (Nat.div_pos
    (Nat.le_of_dvd (pos _ (Nat.mul_pos hp hq))
      (Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))))
    (Nat.lcm_pos (pos _ hp) (pos _ hq))) (cost_dvd hp hq r)

theorem cost_pos (hp : 0<p) (hq : 0<q) (r : ℕ) : 0 < cost p q r :=
  missing_pos _ (pos _ (Nat.mul_pos hp hq))

theorem common_pos (hp : 0<p) (q : ℕ) (hr : 0<r) : 0 < common p q r :=
  Nat.gcd_pos_of_pos_left _ (hp.trans_le (mult_lower hr p))

theorem common_eq (p q r : ℕ) : common p q r * a r = (a (p*r)).gcd (a (q*r)) := by
  rw [common,mult_eq p r,mult_eq q r,Nat.gcd_mul_right]

theorem three_modulus (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    M (p*q*r) ∣ (a (p*r)).lcm (a (q*r)) * cost p q r := by
  apply A211384Drop.from_cofactors (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
  intro t ht
  obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp ht
  rcases ht.dvd_mul.mp hd with h|h
  · rcases ht.dvd_mul.mp h with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq ht hp).mp h,mul_assoc p q r,Nat.mul_div_cancel_left _ hp.pos]
      exact dvd_mul_of_dvd_left (Nat.dvd_lcm_right ..) _
    rw [(Nat.prime_dvd_prime_iff_eq ht hq).mp h,mul_right_comm p q r,Nat.mul_div_cancel _ hq.pos]
    exact dvd_mul_of_dvd_left (Nat.dvd_lcm_left ..) _
  rw [(Nat.prime_dvd_prime_iff_eq ht hr).mp h,Nat.mul_div_cancel _ hr.pos]
  exact (lift_iff (pos _ (Nat.mul_pos hp.pos hq.pos))).mpr (dvd_refl _)

theorem charge (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (he : ¬Decrease (2*(p*q*r))) (hn : 501≤p*q*r) (hv : mult 2 (p*q*r)=2) :
    common p q r * (a (2*(p*q*r))*a r) ≤
    (2*cost p q r) * (a (p*r)*a (q*r)) := by
  have h₀ := Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos (pos _ (Nat.mul_pos hp.pos hr.pos))
    (pos _ (Nat.mul_pos hq.pos hr.pos))) (cost_pos hp.pos hq.pos r)) (three_modulus hp hq hr)
  have h₁ := Nat.mul_le_mul_left (2*((a (p*r)).gcd (a (q*r)))) h₀
  rw [mult_eq 2,hv,(reset he hn hv).1]
  calc
    _ = 2*((a (p*r)).gcd (a (q*r)))*M (p*q*r) := by rw [←common_eq]; ring
    _ ≤ _ := h₁
    _ = _ := by rw [←Nat.gcd_mul_lcm (a (p*r)) (a (q*r))];ring

end A211384GrowthTriple
#print axioms A211384GrowthTriple.cost_dvd
#print axioms A211384GrowthTriple.cost_le
#print axioms A211384GrowthTriple.common_eq
#print axioms A211384GrowthTriple.three_modulus
#print axioms A211384GrowthTriple.charge
