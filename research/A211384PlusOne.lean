import A211384OrderPair

/-!
# Excluding twice a prime at a square equality

Write X=a(p). The proper divisors d of p+1 supply distinct proper
divisors a(d(p−1))/a(p−1) of X+1. If X+1=2r with r prime, this forces
p+1=2q with q prime. At 2q the step is at most 3a(q). If r divides
a(2q) then a(q)=r and the upper-half pair identities contradict this.
Otherwise a(2q)=2(X−1), which violates the step bound since
a(q) and a(q)−1 would both divide X−1.
-/

namespace A211384PlusOne
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000


theorem inject {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ f 1 = 1 ∧ f (p+1) = a p+1 ∧
      (∀ d, a (d*(p-1)) = a (p-1)*f d) ∧
      (∀ d e, d ∣ e → f d ∣ f e) := by
  have h₀ := positive (p-1) (by omega)
  choose f hf using (fun d : ℕ => term_dvd (dvd_mul_left (p-1) d))
  have hu := A211384GapDescent.equality hp hp3 he
  have hx := OMA.A211384.prime_increment p hp3 hp
  refine ⟨f,?_,?_,?_,hf,?_⟩
  · intro d e h
    exact Nat.lt_of_mul_lt_mul_left (show a (p-1)*f d < a (p-1)*f e by
      rw [← hf,← hf]
      exact increasing (Nat.mul_lt_mul_of_pos_right h (by omega)))
  · apply Nat.eq_of_mul_eq_mul_left h₀
    rw [← hf,one_mul,mul_one]
  · apply Nat.eq_of_mul_eq_mul_left h₀
    rw [← hf,← show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    have hh : a (p^2-1) = (a p)^2-1 := by rw [← he,hu,Nat.add_sub_cancel]
    rw [hh,show (a p)^2-1=(a p+1)*(a p-1) by simpa using Nat.pow_two_sub_pow_two (a p) 1,
      hx,Nat.add_sub_cancel,mul_comm]
  · intro d e h
    apply Nat.dvd_of_mul_dvd_mul_left h₀
    rw [← hf,← hf]
    exact term_dvd (mul_dvd_mul h dvd_rfl)

private theorem middle {r t : ℕ} (hr : r.Prime) (ht : t ∣ 2*r) (hl : 1 < t)
    (hu : t < 2*r) : t=2 ∨ t=r := by
  by_cases h : r ∣ t
  · obtain ⟨k,rfl⟩ := h
    rw [mul_comm 2 r] at hu
    have h0 := Nat.pos_of_mul_pos_left (by omega : 0 < r*k)
    have h1 := Nat.lt_of_mul_lt_mul_left hu
    right; rw [show k=1 by omega,mul_one]
  have h2 := (hr.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right ht
  exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hl.ne')

theorem upper_prime {p q r : ℕ} (hp : p.Prime) (hq : 5 ≤ q)
    (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hr : r.Prime) (hs : a p+1 = 2*r) : q.Prime := by
  by_contra hq'
  obtain ⟨b,hb,hb1,hbq⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 1 < q) hq'
  have hd : ∃ d, 2 < d ∧ d < q ∧ d ∣ q := by
    by_cases hh : 2 < b
    · exact ⟨b,hh,hbq,hb⟩
    have h2 : 2 ∣ q := by simpa [show b=2 by omega] using hb
    obtain ⟨d,hd⟩ := h2
    exact ⟨d,by omega,by omega,by rw [hd]; exact dvd_mul_left ..⟩
  obtain ⟨d,h2d,hdq,hd⟩ := hd
  obtain ⟨f,hf,hf1,hfp,_,hf'⟩ := inject hp (by omega) he
  rw [hs,h] at hfp
  have hs' (x : ℕ) (h1 : 1 < x) (h2 : x < 2*q) (h3 : x ∣ 2*q) : f x=2 ∨ f x=r := by
    have hh := hf' _ _ h3
    rw [hfp] at hh
    exact middle hr hh (hf1 ▸ hf h1) (hfp ▸ hf h2)
  have h1 := hs' 2 (by omega) (by omega) (dvd_mul_right ..)
  have h2 := hs' d (by omega) (by omega) (hd.trans (dvd_mul_left ..))
  have h3 := hs' q (by omega) (by omega) (dvd_mul_left ..)
  have h4 := hf h2d
  have h5 := hf hdq
  omega

private theorem no_factor {E X L r : ℕ} (hE : 32 ≤ E) (hX : 1 < X)
    (hd : E-1 ∣ X-1) (hs : X+1=2*r)
    (hlt : X < L*E) (hle : L*E ≤ X+3*E) (hpow : L*E ∣ X^2-1)
    (hn : ¬ r ∣ E) (hr : r.Prime) (hsmall : E+1 ≤ r) : False := by
  have hv : L*E ∣ 2*(X-1)*r := by
    rw [show 2*(X-1)*r=(2*r)*(X-1) by ring,← hs,
      ← show X^2-1=(X+1)*(X-1) by simpa using Nat.pow_two_sub_pow_two X 1]
    exact hpow
  by_cases h : r ∣ L
  · have hL := Nat.le_of_dvd
      (Nat.pos_of_mul_pos_right (by omega : 0 < L*E)) h
    have := Nat.mul_le_mul_right E hL
    nlinarith only [this,hle,hE,hsmall,hs]
  have h' := (hr.coprime_iff_not_dvd.mpr (show ¬ r ∣ L*E by
    rw [hr.dvd_mul]; tauto)).symm.dvd_of_dvd_mul_right hv
  have hle' : L*E = 2*(X-1) := by
    obtain ⟨k,hk⟩ := h'
    have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left
      (show L*E*k < L*E*2 by omega)
    have hk1 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; omega
    rw [show k=1 by omega,mul_one] at hk
    exact hk.symm
  have hcop : E.Coprime (E-1) := by
    rw [Nat.coprime_self_sub_right (by omega : 1 ≤ E)]
    exact Nat.coprime_one_right _
  have he := dvd_mul_left E L
  rw [hle'] at he
  have hh := hcop.mul_dvd_of_dvd_of_dvd he (dvd_mul_of_dvd_right hd 2)
  have hgt := Nat.le_of_dvd (by omega : 0 < 2*(X-1)) hh
  have := Nat.mul_le_mul_left E (by omega : 10 ≤ E-1)
  omega

theorem not_twice_prime {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (he : a (p^2) = (a p)^2) (hr : r.Prime) : a p+1 ≠ 2*r := by
  intro hs
  have h₀ := A211384GapDescent.equality hp (by omega) he
  have hbig : 500 < p := by
    by_contra! hh
    have hc : ¬ (p^2).Prime := Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
    have h₁ := Nat.pow_le_pow_left hh 2
    have h₂ := Nat.pow_le_pow_left hp7 2
    have := (A211384Stream.bounded (by omega : 1 < p^2) hc (by omega)).mp h₀
    omega
  obtain ⟨q,h⟩ : 2 ∣ p+1 := by obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega); omega
  have hq := upper_prime hp (by omega) h he hr hs
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  have hd : a q-1 ∣ a p-1 := by
    rw [hq',hp',Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  have hE : q ≤ a q := increasing.id_le q
  obtain ⟨k,hk⟩ := term_dvd (dvd_mul_left (q-1) 2)
  obtain ⟨L,hL⟩ := term_dvd (dvd_mul_left q 2)
  rw [mul_comm _ L] at hL
  rw [mul_comm _ k] at hk
  have hk' := A211384Jump.window hq (by omega) hL hk
  have hX : 1 < a p := hp.one_lt.trans_le (increasing.id_le p)
  have hlt : a p < L*a q := by rw [← hL,← h]; exact increasing (by omega)
  have hle : L*a q ≤ a p+3*a q := by
    obtain ⟨_,_,_,hjump,_⟩ := hk'
    have ht := increasing (show 2*(q-1) < p by omega)
    unfold A211384Jump.jump at hjump
    rw [show 2*q-1 = p by omega,hk,hq',mul_add k,mul_one] at hjump
    rw [hk] at ht
    rw [hq']
    omega
  have hf : L*a q ∣ (a p)^2-1 := by
    rw [← he,h₀,Nat.add_sub_cancel,← hL,← h]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  have hsmall : a q ≤ r := by
    have h₁ := Nat.mul_le_mul_right (a (q-1)) hk'.1
    rw [← hk,show 2*(q-1)=p-1 by omega] at h₁
    omega
  rcases eq_or_lt_of_le hsmall with hEq|hsmall
  · have he' : (a q).Prime := hEq.symm ▸ hr
    have hq0 : 32 ≤ q := by omega
    have hj := A211384OrderPair.jump hp hq hq0 h he' he
    rw [show 2*(q-1)=p-1 by omega] at hj
    have hl := Nat.mul_le_mul_right (a (q-1)) (show 3 ≤ a (q-1) by omega)
    rw [← sq] at hl
    omega
  exact no_factor (by omega) hX hd hs hlt hle hf
    (Nat.not_dvd_of_pos_of_lt (by omega) hsmall) hr hsmall

end A211384PlusOne
