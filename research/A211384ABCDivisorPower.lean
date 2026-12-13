import A211384ABCCarry

/-!
# Descent at a unit step whose new term is a prime power

Round the exponent ratio up, so the multiplier is smaller than the
divisor term by a factor of at least two.
-/

namespace A211384Bridge.Descent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

theorem jump_lower {n d k U : ℕ} (hd : 1<d) (hdv : d∣n) (hd' : d-1∣n-1)
    (hu : a n = a (n-1)+1) (hk : 0<k) (hU : 2*U ≤ a d)
    (he : U*a n = (a d)^k) (hnu : a d ≠ a (d-1)+1) :
    U+a (d-1) ≤ (gap d)^k := by
  have hgap := gap_add (d:=d) (by omega)
  have hgp := gap_pos (d:=d) (by omega)
  have hpow : gap d ≤ gap d ^ k := Nat.le_self_pow hk.ne' _
  have hc := carry hd hdv hd' hu hk (show 0<1 by decide) (by rwa [one_mul] : U*a n = 1*(a d)^k)
  rw [one_mul] at hc
  rcases hc with h|h|h
  · exact (hnu h.1).elim
  · exact h
  · omega

theorem first_exponent {r s t : ℕ} (hr : r.Prime) (ht : 0<t) (hs : t≤s) :
    let k := (s-1)/t+1
    0<k ∧ s≤t*k ∧ t*k<s+t ∧ r^(t*k-s)*r^s=(r^t)^k ∧ 2*r^(t*k-s)≤r^t := by
  intro k
  have hl : s ≤ t*k := by
    have := Nat.lt_mul_div_succ (s-1) ht
    unfold k
    omega
  have hh : t*k<s+t := by
    have := Nat.div_mul_le_self (s-1) t
    unfold k
    rw [mul_add, mul_one, mul_comm t]
    omega
  refine ⟨Nat.succ_pos _,hl,hh,?_,?_⟩
  · rw [←pow_add,Nat.sub_add_cancel hl,pow_mul]
  · calc
      _ ≤ r^(t*k-s)*r := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hr.two_le
      _ = r^(t*k-s+1) := (pow_succ ..).symm
      _ ≤ _ := Nat.pow_le_pow_right hr.pos (by omega)

theorem divisor_power {n d r s : ℕ} (hd : 1<d) (hdv : d∣n) (hd' : d-1∣n-1)
    (hu : a n = a (n-1)+1) (hr : r.Prime) (ha : a n=r^s) :
    ∃ t k, 0<t ∧ t≤s ∧ a d=r^t ∧ k=(s-1)/t+1 ∧ s≤t*k ∧ t*k<s+t ∧
      ((a d=a (d-1)+1 ∧ s=t*k) ∨
       (a d≠a (d-1)+1 ∧ r^(t*k-s)+a (d-1)≤(gap d)^k)) := by
  obtain ⟨t,hts,had⟩ := (Nat.dvd_prime_pow hr).mp (ha ▸ term_dvd hdv : a d ∣ r^s)
  have ht : 0<t := by
    have hi : d≤a d := increasing.id_le d
    by_contra! h
    rw [show t=0 by omega,pow_zero] at had
    omega
  let k := (s-1)/t+1
  obtain ⟨hk,hl,hh,he,hb⟩ := first_exponent hr ht hts
  change r^(t*k-s)*r^s=(r^t)^k at he
  change 2*r^(t*k-s)≤r^t at hb
  rw [←ha,←had] at he
  rw [←had] at hb
  refine ⟨t,k,ht,hts,had,rfl,hl,hh,?_⟩
  by_cases hdu : a d=a (d-1)+1
  · left
    refine ⟨hdu,?_⟩
    have hg : gap d=1 := by have := gap_add (d:=d) (by omega); omega
    have hc := carry hd hdv hd' hu hk (show 0<1 by decide)
      (by rw [one_mul]; exact he : r^(t*k-s)*a n=1*(a d)^k)
    rw [hg,one_pow,one_mul] at hc
    have hi : 0<a (d-1) := pos _ (by omega)
    have hpos : 0<r^(t*k-s) := pow_pos hr.pos _
    have hpow : a n=(a d)^k := by rcases hc with h|h|h; exact h.2.1; omega; omega
    rw [ha,had,←pow_mul] at hpow
    exact (pow_right_strictMono₀ hr.one_lt).injective hpow
  · exact .inr ⟨hdu,jump_lower hd hdv hd' hu hk hb he hdu⟩

#print axioms divisor_power
end A211384Bridge.Descent
