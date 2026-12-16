import A211384OddTripleGrowth
import A211384ScalePrimeDrop

/-!
# A strict decrease at two odd prime scales below twice a triple
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l : ℕ}

/-- The second prime factor comes from a prescribed multiplier of r. -/
def Lower (p q r m : ℕ) : Prop :=
  ∃ t z, t.Prime ∧ t ∣ m ∧ r ∣ z ∧ 1 < z ∧ t*z ∣ m*r ∧
    p*(t*z)<2*(p*q*r) ∧ mult p (t*z) < mult p z

theorem step (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hm : 0 < m) (hl : m < 2*q) (hn : ¬Lower p q r m) :
    shared p q r*a (m*r) < 4*part p q r*a (q*r) := by
  have hm' : p*(m*r)<2*(p*q*r) := by
    rw [←mul_assoc,←mul_assoc 2,mul_left_comm 2 p q]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hl hp.pos) hr.pos
  have hd : mult p r ≤ mult p (m*r) := by
    by_contra! h
    rw [mul_comm m r] at h
    obtain ⟨t,s,ht,hs,hx⟩ := local_drop hm h
    have hs' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hs hm)
    have hy : t*(r*s) ∣ m*r := by rw [mul_comm r s,←mul_assoc];exact Nat.mul_dvd_mul_right hs _
    exact hn ⟨t,r*s,ht,(dvd_mul_right ..).trans hs,dvd_mul_right ..,
      hr.one_lt.trans_le (Nat.le_mul_of_pos_right _ hs'),hy,
      (Nat.mul_le_mul_left p (Nat.le_of_dvd (Nat.mul_pos hm hr.pos) hy)).trans_lt hm',
      by rwa [mul_comm t]⟩
  have hh : a (2*(p*q*r)) ≤ 4*M (p*q*r) := by
    have hi : 8≤p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    rw [mult_eq 2 (p*q*r),hv]
    rcases (drop_two hi hv hw).2.1 with h|h <;> omega
  have hu := ((Nat.mul_le_mul_right (a (m*r)) hd).trans_eq
    (mult_eq p (m*r)).symm).trans_lt ((increasing hm').trans_le hh)
  rw [part_eq hp hq hr,mult_eq p r,mult_eq q r,Nat.lcm_mul_right] at hu
  have ht : 0 < shared p q r :=
    Nat.gcd_pos_of_pos_left _ (hp.pos.trans_le (mult_lower hr.pos p))
  have hz := Nat.mul_lt_mul_of_pos_left hu ht
  calc
    _ < _ := Nat.lt_of_mul_lt_mul_left (a:=mult p r) (by
      calc
        mult p r*(shared p q r*a (m*r)) = shared p q r*(mult p r*a (m*r)) := by ring
        _ < _ := hz
        _ = 4*part p q r*(shared p q r*(mult p r).lcm (mult q r))*a r := by ring
        _ = mult p r*(4*part p q r*a (q*r)) := by
          rw [shared,Nat.gcd_mul_lcm,mult_eq q r];ring)

theorem two_steps (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hm : 0 < m) (hm' : m < 2*q) (hl : q ≤ l) (hl' : l < 2*p)
    (hb : (4*pair p q)^2 * a (p*r) ≤ shared p q r^2 * a (m*r)) :
    Lower p q r m ∨ Lower q p r l := by
  by_contra! he
  have hs := step hp hq hr hv hw hm hm' he.1
  rw [mul_comm p q] at hv hw
  have ht := step hq hp hr hv hw (hq.pos.trans_le hl) hl' he.2
  rw [show shared q p r = shared p q r by unfold shared;rw [Nat.gcd_comm],
      show part q p r = part p q r by unfold part; rw [mul_comm q p,Nat.lcm_comm]] at ht
  have hu := (Nat.mul_le_mul_left (shared p q r)
    (increasing.monotone (Nat.mul_le_mul_right r hl))).trans_lt ht
  have hx := Nat.mul_lt_mul_of_pos_left hs
    (Nat.gcd_pos_of_pos_left (mult q r) (hp.pos.trans_le (mult_lower hr.pos p)))
  have hc := Nat.mul_lt_mul_of_pos_left hu (Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (p*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos hp.pos hq.pos))))
  have hk : 0 < pair p q := Nat.pos_of_mul_pos_left (by
    rw [←pair_eq hp hq]
    exact pos _ (Nat.mul_pos hp.pos hq.pos) : 0 < M (p*q)*pair p q)
  apply hb.not_gt
  calc
    _ = shared p q r*(shared p q r*a (m*r)) := by ring
    _ < shared p q r*(4*part p q r*a (q*r)) := hx
    _ = 4*part p q r*(shared p q r*a (q*r)) := by ring
    _ < 4*part p q r*(4*part p q r*a (p*r)) := hc
    _ = (4*part p q r)^2*a (p*r) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.le_of_dvd hk (part_dvd hp hq r))) 2)

def OddDecrease (p q r : ℕ) : Prop :=
  ∃ h t z, (h=p ∨ h=q) ∧ t.Prime ∧ ¬2∣t ∧ t≠h ∧ r∣z ∧ ¬2∣z ∧
    1<z ∧ h*(t*z)<2*(p*q*r) ∧ mult h (t*z) < mult h z

theorem Lower.to_odd (h : Lower p q r m) (hr : ¬2∣r)
    (hm : ¬2∣m) (hp : ¬p∣m) : OddDecrease p q r := by
  obtain ⟨t,z,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have hz : ¬2∣z := by
    intro h'
    exact (Nat.prime_two.dvd_mul.mp ((h'.trans (dvd_mul_left ..)).trans h₅)).elim hm hr
  exact ⟨p,t,z,.inl rfl,h₁,fun he => hm (he.trans h₂),fun he => hp (he ▸ h₂),
    h₃,hz,h₄,h₆,h₇⟩

theorem OddDecrease.swap (h : OddDecrease p q r) : OddDecrease q p r := by
  obtain ⟨x,t,z,hx,ht,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  exact ⟨x,t,z,hx.symm,ht,h₂,h₃,h₄,h₅,h₆,by rwa [mul_comm q p],h₈⟩

theorem odd_decrease (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hp' : 3 ≤ p) (h₀ : p+2 ≤ q) (h₁ : q+2 < 2*p)
    (hb : (4*pair p q)^2 * a (p*r) ≤ shared p q r^2 * a ((2*q-3)*r)) :
    OddDecrease p q r := by
  obtain ⟨m,hm,hm',ho,hd⟩ :
      ∃ m, 2*q-3 ≤ m ∧ m < 2*q ∧ ¬2∣m ∧ ¬p∣m := by
    by_cases h : p∣2*q-1
    · refine ⟨2*q-3,le_rfl,by omega,by omega,fun h' => ?_⟩
      have h₂ := Nat.dvd_sub h h'
      rw [show 2*q-1-(2*q-3)=2 by omega] at h₂
      have := Nat.le_of_dvd (by decide : 0<2) h₂
      omega
    exact ⟨2*q-1,by omega,by omega,by omega,h⟩
  have hl : ¬q∣q+2 := by
    intro h
    have h₂ := Nat.dvd_sub h (dvd_refl q)
    rw [show q+2-q=2 by omega] at h₂
    have := Nat.le_of_dvd (by decide : 0<2) h₂
    omega
  have hq₀ := hq.odd_of_ne_two (by omega)
  obtain ⟨v,hv'⟩ := hq₀
  rcases two_steps hp hq hr hv hw (by omega : 0 < m) hm' (by omega : q ≤ q+2) h₁
    (hb.trans (Nat.mul_le_mul_left _ (increasing.monotone (Nat.mul_le_mul_right _ hm)))) with h|h
  · exact h.to_odd hr' ho hd
  exact (h.to_odd hr' (by omega) hl).swap

end A211384OddTriple
#print axioms A211384OddTriple.odd_decrease
#print axioms A211384OddTriple.step
#print axioms A211384OddTriple.two_steps
