import A211384OddTripleWindow

/-!
# Odd prime decreases below twice a product of three odd primes
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

theorem large_growth (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 13≤p) (hq' : 2*p≤q+1) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (he : ¬Below (2*(p*q*r)) r) :
    shared p q r^2*a ((2*q+1)*r) < (4*part p q r)^2*a (q*r) := by
  have hπ : ¬2∣p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hπ' : ¬2∣q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    omega
  obtain ⟨l,hl,hl',ho,hα,hβ⟩ := odd_window hp' hπ hq'
  obtain ⟨x,y,hx,hy,hx',hy',hc,h₀,h₁,h₂⟩ := odd_cover hp' hπ hl hα hβ
  have hi := odd_interval hp hq hr hv hw hπ hr' (by omega : 0<l) hx hy hl' hx' hy' ho hc
    ((show p*l < 2*q by omega).trans_le (by nlinarith)) h₀ h₁ he
  have hn : ¬p∣p*l+2 := by
    intro h
    have hd := Nat.dvd_sub h (dvd_mul_right p l)
    rw [show p*l+2-p*l=2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have hm : ¬2∣p*l+2 := by have := no_two hπ hl';omega
  have hs' := step hp hq hr hv hw (by omega : 0<p*l+2)
    (show p*l+2 < 2*q by omega)
    (fun h => he ((h.to_odd hr' hm hn).below hp hq hπ hπ'))
  have hs := (Nat.mul_le_mul_left (shared p q r)
    (increasing.monotone (Nat.mul_le_mul_right r (show p*l≤p*l+2 by omega)))).trans_lt hs'
  have hh := Nat.mul_lt_mul_of_pos_left hs (Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (p*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos hp.pos hq.pos))))
  calc
    _ ≤ shared p q r^2*a (x*l*r) :=
      Nat.mul_le_mul_left _ (increasing.monotone (Nat.mul_le_mul_right r h₂))
    _ = shared p q r*(shared p q r*a (x*l*r)) := by ring
    _ ≤ shared p q r*(4*part p q r*a (p*l*r)) := Nat.mul_le_mul_left _ hi
    _ = 4*part p q r*(shared p q r*a (p*l*r)) := by ring
    _ < 4*part p q r*(4*part p q r*a (q*r)) := hh
    _ = _ := by ring

theorem two_steps_part (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hm : 0 < m) (hm' : m < 2*q) (hl : q ≤ l) (hl' : l < 2*p)
    (hb : (4*part p q r)^2 * a (p*r) ≤ shared p q r^2 * a (m*r)) :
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
  apply hb.not_gt
  calc
    _ = shared p q r*(shared p q r*a (m*r)) := by ring
    _ < shared p q r*(4*part p q r*a (q*r)) := hx
    _ = 4*part p q r*(shared p q r*a (q*r)) := by ring
    _ < 4*part p q r*(4*part p q r*a (p*r)) := hc
    _ = (4*part p q r)^2*a (p*r) := by ring

theorem nearby (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hp' : 3 ≤ p) (h₀ : p+2 ≤ q) (h₁ : q+2 < 2*p)
    (hb : (4*part p q r)^2 * a (p*r) ≤ shared p q r^2 * a ((2*q-3)*r)) :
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
  rcases two_steps_part hp hq hr hv hw (by omega : 0 < m) hm' (by omega : q ≤ q+2) h₁
    (hb.trans (Nat.mul_le_mul_left _ (increasing.monotone (Nat.mul_le_mul_right _ hm)))) with h|h
  · exact h.to_odd hr' ho hd
  exact (h.to_odd hr' (by omega) hl).swap


/-- If both rows grow fast enough then there must be an earlier decrease at
distinct odd prime scales. The base is an odd multiple of r. -/
theorem all_odd (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 13≤p) (hq' : p<q) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hg : ∀ k, k=p ∨ k=q → (4*part p q r)^2*a (k*r) ≤ shared p q r^2*a ((2*k+1)*r)) :
    Below (2*(p*q*r)) r := by
  by_cases h : 2*p≤q+1
  · exact of_not_not (fun he => (large_growth hp hq hr hp' h hr' hv hw he).not_ge (hg _ (.inr rfl)))
  have hπ : ¬2∣p := fun ht => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ht
    omega
  have hπ' : ¬2∣q := fun ht => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp ht
    omega
  have hs : 2*p+1≤2*q-3 := by omega
  exact (nearby hp hq hr hr' hv hw (by omega) (by omega) (by omega)
    ((hg _ (.inl rfl)).trans (Nat.mul_le_mul_left _ (increasing.monotone
      (Nat.mul_le_mul_right r hs))))).below hp hq hπ hπ'

end A211384OddTriple
#print axioms A211384OddTriple.large_growth
#print axioms A211384OddTriple.all_odd
