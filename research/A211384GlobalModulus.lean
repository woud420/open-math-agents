import A211384GreedyBlock

/-!
# Earlier weighted increments modulo a common divisor

Take any p dividing a bad n and q dividing n−1. Write a(n)=Ua(p)
and a(n−1)=Va(q). Choose y<p and z<q arbitrarily. The two numbers
U(a(p)−a(y)) and 1+V(a(q)−a(z)) agree modulo gcd(a(y),a(z)).
An upper bound on their difference and a lower bound on the number
of steps from z to q can force a unit step at composite q.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem excess_dvd {p q y z n U V : ℕ} (hu : Bad n)
    (ha : a n=U*a p) (hb : a (n-1)=V*a q) (hy : y≤p) (hz : z≤q) :
    (a y).gcd (a z)∣V*(a q-a z)+1-U*(a p-a y) := by
  have h₀ := hu.2.2.2.2
  have h₁ := Nat.mul_le_mul_left U (increasing.monotone hy)
  have h₂ := Nat.mul_le_mul_left V (increasing.monotone hz)
  rw [Nat.mul_sub,Nat.mul_sub,
    show V*a q-V*a z+1-(U*a p-U*a y)=U*a y-V*a z by omega]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)

private theorem short_steps {q z : ℕ} (hz : z<q)
    (h : a q-a z≤q-z) : a q=a (q-1)+1 := by
  have h₀ : ∀ t, a z+t≤a (z+t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := increasing (show z+t<z+t+1 by omega)
      rw [←Nat.add_assoc z t 1]
      omega
  have h₁ := h₀ (q-1-z)
  rw [Nat.add_sub_of_le (by omega : z≤q-1)] at h₁
  have := increasing (show q-1<q by omega)
  omega

theorem modulus_descent {p q y z n U V : ℕ} (hu : Bad n)
    (ha : a n=U*a p) (hb : a (n-1)=V*a q) (hy : y≤p) (hz : z<q)
    (hq : 26≤q) (ht : q<n) (hc : ¬q.Prime)
    (hs : U*(a p-a y)≤V*(q-z+1))
    (hw : V*(a q-a z)+1<(a y).gcd (a z)+U*(a p-a y)) :
    Bad q ∧ Earlier n := by
  have hv := Nat.pos_of_mul_pos_right (show 0<V*a q by rw [←hb];exact pos _ (by omega))
  have h₀ := excess_dvd hu ha hb hy hz.le
  have h₁ : V*(a q-a z)+1≤U*(a p-a y) := by
    by_contra! h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) h₀
    omega
  have h₂ := Nat.lt_of_mul_lt_mul_left
    (show V*(a q-a z)<V*(q-z+1) by omega)
  have h₃ : Bad q := ⟨by omega,hc,by omega,by omega,short_steps hz (by omega)⟩
  exact ⟨h₃,q,ht,h₃⟩

theorem prime_modulus {p q z n U V b : ℕ} (hu : Bad n)
    (ha : a n=U*a p) (hb : a (n-1)=V*a q)
    (hp : p.Prime) (hp₀ : 3≤p) (hq : 26≤q) (ht : q<n) (hc : ¬q.Prime)
    (hz : 2≤z) (hl : z<q) (hy : b∣p-1) (hz' : b∣z)
    (hs : U≤V*(q-z+1)) (hw : V*cost z (q-z)+1<a b+U) :
    Bad q ∧ Earlier n := by
  have h₀ := cost_bound hz (q-z)
  rw [Nat.add_sub_of_le hl.le] at h₀
  have h₁ := Nat.mul_le_mul_left V (show a q-a z≤cost z (q-z) by omega)
  have h₂ := Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left (a z) (pos (p-1) (by omega)))
    (Nat.dvd_gcd (term_dvd hy) (term_dvd hz'))
  have h₃ : U*(a p-a (p-1))=U := by
    rw [OMA.A211384.prime_increment _ hp₀ hp,Nat.add_sub_cancel_left,mul_one]
  exact modulus_descent (y:=p-1) hu ha hb (by omega) hl hq ht hc (by omega) (by omega)

theorem prime_predecessor {p q n U V : ℕ} (hu : Bad n)
    (ha : a n=U*a p) (hb : a (n-1)=V*a q)
    (hp : p.Prime) (hp₀ : 3≤p) (hq : 26≤q) (ht : q<n) (hc : ¬q.Prime)
    (hs : U≤2*V) (hw : V*M q+1<(a (p-1)).gcd (a (q-1))+U) :
    Bad q ∧ Earlier n := by
  have h₀ := Nat.mul_le_mul_left V (greedy q (by omega))
  have h₁ : U*(a p-a (p-1))=U := by
    rw [OMA.A211384.prime_increment _ hp₀ hp,Nat.add_sub_cancel_left,mul_one]
  have h₂ : V*(q-(q-1)+1)=2*V := by rw [show q-(q-1)+1=2 by omega,mul_comm]
  exact modulus_descent (y:=p-1) (z:=q-1) hu ha hb (by omega) (by omega) hq ht hc
    (by omega) (by omega)

#print axioms modulus_descent
#print axioms prime_modulus
#print axioms prime_predecessor
end A211384Global
