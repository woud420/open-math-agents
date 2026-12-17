import A211384Reflect19Tight

/-!
# Incomparability of exponents of aligned prime factors

In a least tight counterexample the previous values a(p−1), a(q−1)
at any proper subproduct pq are incomparable under divisibility.
When both prime terms are powers of the same base, this also
applies to their exponents.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {r e f E : ℕ}

theorem pair_earlier (h : Tight n) (hp : p.Prime) (hq : q.Prime)
    (hd : q*p∣n) (hl : q*p<n) (ha : a (q-1)∣a (p-1)) : Earlier n := by
  obtain ⟨hp₀,_,hp₁⟩ := h.prime hp ((dvd_mul_left ..).trans hd)
  obtain ⟨hq₀,_,hq₁⟩ := h.prime hq ((dvd_mul_right ..).trans hd)
  have h₂ : q≤p := by
    have := Nat.le_of_dvd (pos _ (show 0<p-1 by omega)) ha
    exact le_of_not_gt (fun hh => this.not_gt (increasing (by omega)))
  have h₃ : q<q*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hq.pos
  have hr : q*p≠10 ∧ q*p≠25 := by
    have h₄ : q*p≠10 := by
      intro hh
      have h₂' := (h.prime Nat.prime_two ((show 2∣q*p by rw [hh];decide).trans hd)).1
      omega
    refine ⟨h₄,?_⟩
    intro hh
    have hq' : q∣5 := hq.dvd_of_dvd_pow (n:=2)
      (by rw [show 5^2=25 by decide,←hh];exact dvd_mul_right ..)
    have : q=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hq').resolve_left hq.ne_one
    subst q
    have : p=5 := by omega
    subst p
    exact (by decide +kernel : a (5*5)≠a 5*a 5) (h.mul hd)
  have h₅ := h.mul hd
  have hc : ¬(q*p).Prime := Nat.not_prime_of_dvd_of_ne (dvd_mul_right ..) hq.ne_one h₃.ne
  refine ⟨q*p,hl,by omega,hc,hr.1,hr.2,?_⟩
  rcases h₂.eq_or_lt with he | he
  · subst q
    rw [←sq]
    exact square_exact_unit hp hp₀ (by rw [sq,sq];exact h₅)
  let k := q*p%(q-1)
  have hk : k<q-1 := Nat.mod_lt _ (by omega)
  have hk₀ : 0<k := by
    by_contra! hh
    have ht : q-1∣q*p := Nat.dvd_of_mod_eq_zero (show k=0 by omega)
    have hx := Nat.dvd_sub ht (dvd_mul_right (q-1) p)
    have := Nat.le_mul_of_pos_left p hq.pos
    rw [Nat.sub_mul,one_mul,show q*p-(q*p-p)=p by omega] at hx
    rcases (Nat.dvd_prime hp).mp hx with h'|h' <;> omega
  have hk₁ : q-1∣q*p-k := by
    refine ⟨q*p/(q-1),?_⟩
    have hv := Nat.mod_add_div (q*p) (q-1)
    unfold k
    omega
  have hv := increasing (show q*(p-1)<q*p-k by rw [Nat.mul_sub,mul_one];omega)
  rw [mul_comm q (p-1),h.last hp (by rwa [mul_comm] : p*q∣n)] at hv
  have h₆ := Nat.le_of_dvd (Nat.sub_pos_of_lt hv)
    (Nat.dvd_sub (term_dvd hk₁) (dvd_mul_of_dvd_left ha (a q)))
  have h₇ := increasing.monotone (show q*p-k≤q*p-1 by omega)
  have h₈ := increasing (show q*p-1<q*p by omega)
  rw [hp₁,mul_add,mul_one,mul_comm (a q) (a (p-1))] at h₅
  omega

theorem exponent_factor (h : Tight n) (hp : p.Prime) (hd : p∣n)
    (hr : 1<r) (hs : a n=r^E) (ha : a p=r^e) : e∣E := by
  obtain ⟨_,hv,hw⟩ := h.prime hp hd
  have ht : r^e-1 ∣ r^E-1 := by
    rw [←ha,←hs,hw,h.bad.2.2.2.2,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact term_dvd hv
  have hh := Nat.gcd_eq_left_iff_dvd.mpr ht
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hh
  have h₁ := pow_pos (by omega : 0 < r) e
  have h₂ := pow_pos (by omega : 0 < r) (Nat.gcd e E)
  exact Nat.gcd_eq_left_iff_dvd.mp ((Nat.pow_right_inj hr).mp (by omega))

theorem incomparable (h : Tight n) (he : ¬Earlier n) (hp : p.Prime) (hq : q.Prime)
    (hd : q*p∣n) (hl : q*p<n) (ha : a p=r^e) (hb : a q=r^f) : ¬f∣e := by
  intro ht
  apply he (pair_earlier h hp hq hd hl ?_)
  have hh := Nat.pow_sub_one_dvd_pow_sub_one r ht
  rw [←ha,←hb,(h.prime hp ((dvd_mul_left ..).trans hd)).2.2,
    (h.prime hq ((dvd_mul_right ..).trans hd)).2.2,Nat.add_sub_cancel,Nat.add_sub_cancel] at hh
  exact hh

end A211384Reflect19
#print axioms A211384Reflect19.pair_earlier
#print axioms A211384Reflect19.exponent_factor
#print axioms A211384Reflect19.incomparable
