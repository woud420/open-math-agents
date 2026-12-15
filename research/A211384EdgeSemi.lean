import A211384EdgeCongruence

/-!
# The exact quotient on either side of a semiprime

At m=pq with p,q prime the lcm of doubled proper divisors is exactly
lcm(a(2p),a(2q)). In the prime predecessor branch this forces a
lower bound, and a coprimality test, on each reduced numerator.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
open A211384Global
set_option maxHeartbeats 2500000

theorem semi_lcm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    pool (p*q)=Nat.lcm (a (2*p)) (a (2*q)) := by
  have h₀ : p∈(p*q).properDivisors := Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right ..,by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos⟩
  have h₁ : q∈(p*q).properDivisors := Nat.mem_properDivisors.mpr
    ⟨dvd_mul_left ..,by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos⟩
  apply Nat.dvd_antisymm _ (Nat.lcm_dvd
    (Finset.dvd_lcm (f:=fun s => a (2*s)) h₀)
    (Finset.dvd_lcm (f:=fun s => a (2*s)) h₁))
  apply Finset.lcm_dvd
  intro s hs
  obtain ⟨⟨t,ht⟩,hl⟩ := Nat.mem_properDivisors.mp hs
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show t≠1 by rintro rfl;rw [mul_one] at ht;omega)
  have h₂ := hr.dvd_mul.mp (show r∣p*q by rw [ht];exact dvd_mul_of_dvd_right hd _)
  rcases h₂ with h|h
  · have h₃ : r=p := ((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one
    subst r
    obtain ⟨z,hz⟩ := hd
    have h₄ : s∣q := ⟨z,Nat.eq_of_mul_eq_mul_left hp.pos (by rw [ht,hz,mul_left_comm])⟩
    exact (term_dvd (Nat.mul_dvd_mul_left 2 h₄)).trans (Nat.dvd_lcm_right ..)
  have h₃ : r=q := ((Nat.dvd_prime hq).mp h).resolve_left hr.ne_one
  subst r
  obtain ⟨z,hz⟩ := hd
  have h₄ : s∣p := ⟨z,Nat.eq_of_mul_eq_mul_left hq.pos (by rw [mul_comm q,ht,hz,mul_left_comm])⟩
  exact (term_dvd (Nat.mul_dvd_mul_left 2 h₄)).trans (Nat.dvd_lcm_left ..)

theorem semi_exchange {m p q : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m))
    (hw : mult 2 (2*m-1)=3) (hv : mult 2 (2*m)=2)
    (hr : p.Prime) (ht : q.Prime) (h : m=p*q) :
    let b := missing (a (2*p)) (a (2*q))
    b.Coprime 6 ∧ mult 2 (2*q)<b ∧
      (∀ C : ℕ, Scale (p/4) C → C*mult 2 (2*q)<b) ∧
      (241≤p → (3*(p/4)+2)*mult 2 (2*q)<b) := by
  intro b
  have h₀ := (prime_pressure hm hp ha hM).2.2.2
  obtain ⟨c,hc,h₁,h₂⟩ := strong_exchange hm ha h₀ hr.two_le h
  have hd : q∈m.properDivisors := Nat.mem_properDivisors.mpr
    ⟨by rw [h];exact dvd_mul_left ..,by rw [h];simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt ht.pos⟩
  obtain ⟨z,hz,h₃,h₄,h₅⟩ := exchange_size hm hp ha hM hw hv hd
  have h₆ : 0<a (2*q) := pos _ (by have := ht.pos;omega)
  have h₇ : c=z := Nat.eq_of_mul_eq_mul_left h₆ (hc.symm.trans hz)
  subst z
  have h₈ : c=b := by
    have h₉ : 0<a (2*p) := pos _ (by have := hr.pos;omega)
    apply Nat.dvd_antisymm
    · apply Nat.dvd_of_mul_dvd_mul_left h₆
      rw [←hc,h,semi_lcm hr ht]
      exact Nat.lcm_dvd ((lift_iff h₉).mpr (dvd_refl b)) (dvd_mul_right ..)
    apply (lift_iff h₉).mp
    rw [←hc,h,semi_lcm hr ht]
    exact Nat.dvd_lcm_left ..
  rw [←h₈]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h₄).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h₅).symm,h₃,h₁,h₂⟩

#print axioms semi_exchange
end A211384Edge
