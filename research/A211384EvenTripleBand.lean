import A211384EvenTripleOverlap

/-!
# Necessary overlap below q for a drop at 2pq

No need to compute a(2pq) or anything after it. Every index uv r
in the proof can lie above 2pq, but both of its input rows lie below.
-/
namespace A211384EvenTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Prong A211384Short
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

variable {p q m k h i b T R j z : ℕ}



variable {r u v : ℕ}

theorem band (hp : p.Prime) (hq : q.Prime) (hr : 0 < r)
    (ha : a (2*(p*q))=R*M (2*(p*q))) (hd : mult 2 (2*(p*q))=2)
    (hu : 0 < u) (hv : 0 < v) (hl : u*v*r < 4*p*q)
    (hu' : p*q ≤ u*r) (hv' : 2*q ≤ v*r) :
    a q * common p q < 2*R * outside p q * a r * (mult u r).gcd (mult v r) := by
  have hx := overlap hp hq hr ha hd hu hv hl hu' hv'
  apply Nat.lt_of_mul_lt_mul_right (a:=mult 2 q * mult p q)
  calc
    _ = _ := by ring
    _ < _ := hx
    _ = _ := by ring

theorem upper_band (hp : p.Prime) (hp' : 3 ≤ p) (hq : q.Prime)
    (ha : a (2*(p*q))=R*M (2*(p*q))) (hd : mult 2 (2*(p*q))=2)
    (hl : p*q ≤ (p+1)*r) (hu : r < q) :
    a q * common p q < 2*R * outside p q * a r * (mult (p+1) r).gcd (mult 3 r) := by
  have hr := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos hp.pos hq.pos) hl)
  apply band hp hq hr ha hd (by omega) (by decide) _ hl
  · have hx := Nat.mul_le_mul_left p (show (q-r)+r=q by omega).le
    have hy := Nat.mul_le_mul_right (q-r) hp'
    rw [Nat.add_mul,one_mul] at hl
    rw [Nat.mul_add] at hx
    omega
  have hx := Nat.mul_le_mul_right r (show (p+1)*3 ≤ 4*p by omega)
  exact hx.trans_lt (Nat.mul_lt_mul_of_pos_left hu (by omega))

theorem six_band (hq : q.Prime)
    (ha : a (2*(3*q))=R*M (2*(3*q))) (hd : mult 2 (2*(3*q))=2)
    (hl : 2*q ≤ 3*r) (hu : 5*r < 4*q) :
    a q * common 3 q < 2*R*a r*(mult 5 r).gcd (mult 3 r) := by
  have hq' := hq.pos
  simpa [third_outside] using
    band Nat.prime_three hq (r:=r) (by omega) ha hd (u:=5) (v:=3)
      (by decide) (by decide) (by omega) (by omega) hl

theorem six_descent (hq : q.Prime)
    (hd : mult 2 (2*(3*q))=2) (hw : 2 < mult 2 (2*(3*q)-1))
    (hl : 2*q ≤ 3*r) (hu : 5*r < 4*q)
    (hg : 4*a r*(mult 5 r).gcd (mult 3 r) ≤ a q * common 3 q) : False := by
  have hq' := hq.two_le
  rcases (drop_two (by omega) hd hw).2.1 with ha|ha
  · have hx := six_band (R:=1) hq (by simpa) hd hl hu
    rw [mul_assoc] at hx hg
    omega
  exact (six_band (R:=2) hq ha hd hl hu).not_ge hg

end A211384EvenTriple
#print axioms A211384EvenTriple.band
#print axioms A211384EvenTriple.upper_band
#print axioms A211384EvenTriple.six_band
#print axioms A211384EvenTriple.six_descent
