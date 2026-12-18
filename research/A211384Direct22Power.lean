import A211384Direct22Earlier
import A211384GreedyDoubledStep

/-!
# Prime power immediately before a bad double

If d is prime as well, both earlier doubling quotients must
coincide under the single quadratic bound. Moreover each divisor
of the odd base power gives a congruence on that common quotient.
-/

namespace A211384Direct22
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {r e : ℕ}

theorem before_power (hd : 10≤d)
    (hr : r.Prime) (he : 2*d-1=r^e) : M (2*d-1)+1<a d := by
  obtain ⟨t,ht,hm⟩ := (odd_modulus (by omega : 1<2*d-1) (by omega) hr he).2
  have h₀ := increasing (show t<d-1 by omega)
  have h₁ := increasing (show d-1<d by omega)
  omega

theorem prime_power_half (hd : 10≤d) (hu : Bad (2*d)) (hp : d.Prime)
    (hr : r.Prime) (he : 2*d-1=r^e)
    (hl : mult 2 (d-1)≤a d) :
    rise d=mult 2 d ∧ mult 2 (d-1)=mult 2 d ∧ 3∣mult 2 (d-1) ∧
    ∀ b, b∣2*d-1 → mult 2 (d-1)*a d ≡ 1 [MOD a b] := by
  obtain ⟨h₀,h₁,h₂⟩ := prime_half (by omega) hu hp (before_power hd hr he) hl
  refine ⟨h₀,h₁,h₂,?_⟩
  intro b hb
  rw [h₁,←mult_eq,hu.2.2.2.2]
  simpa only [zero_add] using (term_dvd hb).modEq_zero_nat.add_right 1

theorem composite_power_half (hd : 26≤d) (hu : Bad (2*d)) (hn : ¬d.Prime)
    (hr : r.Prime) (he : 2*d-1=r^e)
    (hl : mult 2 (d-1)*(a d-a (d-1))≤a d)
    (hm : M (2*d-1)+1<2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) :=
  earlier hd hu hn (before_power (by omega) hr he) hl hm

end A211384Direct22
#print axioms A211384Direct22.prime_power_half
#print axioms A211384Direct22.composite_power_half
