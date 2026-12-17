import A211384Reflect19Pair

/-!
# An obstruction to prime-power relative exponents

Suppose a(n)=r^E with prime r and n=pb is a least tight counterexample
with p prime and b composite. For a(p)=r^e, the relative exponent E/e
cannot be a prime power s^j. Otherwise each prime factor q of b has
a(q)=r^f with f dividing E but not e, so s divides f more often than e.
The same would hold for the exponent of a(b), contradicting E=e s^j.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {r s e f E j w u : ℕ}

private theorem extra (hs : s.Prime)
    (h₀ : e = s^w*u)
    (h₂ : f∣e*s^j) (h₃ : ¬f∣e) : s^(w+1) ∣ f := by
  rw [h₀,mul_right_comm,←pow_add] at h₂
  obtain ⟨a,b,ha,hb,hf⟩ := Nat.dvd_mul.mp h₂
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hs).mp ha
  have hh : w<k := by
    by_contra! h
    exact h₃ (by rw [←hf,hk,h₀];exact Nat.mul_dvd_mul (pow_dvd_pow s h) hb)
  rw [←hf,hk]
  exact dvd_mul_of_dvd_left (pow_dvd_pow s hh) _

private theorem exponent_sum (h : Tight n) (he : ¬Earlier n)
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (ht : a p=r^e)
    (hf : a n=r^(e*s^j)) (h₀ : e = s^w*u)
    (hb : ∀ q, q.Prime → q∣b → q*p<n) (hd : b*p∣n) :
    ∃ k, a b=r^k ∧ s^(w+1) ∣ k := by
  induction b using Nat.recOnMul with
  | zero =>
    have hh := h.bad.1
    simp at hd
    omega
  | one => exact ⟨0,by rw [pow_zero];rfl,dvd_zero _⟩
  | prime q hq =>
    have hq₁ := (dvd_mul_right q p).trans hd
    have hq₂ := term_dvd hq₁
    rw [hf] at hq₂
    obtain ⟨f,_,hh⟩ := (Nat.dvd_prime_pow hr).mp hq₂
    have h₂ := exponent_factor h hq hq₁ hr.one_lt hf hh
    have h₃ := incomparable h he hp hq hd (hb _ hq dvd_rfl) ht hh
    exact ⟨f,hh,extra hs h₀ h₂ h₃⟩
  | mul a' b' ih ih' =>
    obtain ⟨i,hi,hi'⟩ := ih (fun q hq hq' => hb q hq (dvd_mul_of_dvd_left hq' _))
      ((Nat.mul_dvd_mul (dvd_mul_right ..) dvd_rfl).trans hd)
    obtain ⟨j,hj,hj'⟩ := ih' (fun q hq hq' => hb q hq (dvd_mul_of_dvd_right hq' _))
      ((Nat.mul_dvd_mul (dvd_mul_left ..) dvd_rfl).trans hd)
    refine ⟨i+j,?_,dvd_add hi' hj'⟩
    rw [h.mul ((dvd_mul_right ..).trans hd),hi,hj,pow_add]

theorem power_descent (h : Tight (p*b)) (hp : p.Prime)
    (hb : ¬b.Prime) (hr : r.Prime) (hs : s.Prime)
    (ht : a p=r^e) (hf : a (p*b)=a p^(s^j)) : Earlier (p*b) := by
  by_contra he
  have h₀ : 0<e := by
    have hh := hp.one_lt.trans_le (increasing.id_le p)
    by_contra! hh'
    rw [show e=0 by omega,pow_zero] at ht
    omega
  have h₁ : 1<b := by
    have hh := h.bad.1
    have hh' := h.bad.2.1
    by_contra! hh₁
    interval_cases b <;> simp_all
  have hl : ∀ q : ℕ, q.Prime → q∣b → q*p<p*b := by
    intro q hq hd
    rw [mul_comm p]
    apply Nat.mul_lt_mul_of_pos_right _ hp.pos
    apply (Nat.le_of_dvd (by omega : 0<b) hd).lt_of_ne
    exact fun h' => hb (h' ▸ hq)
  have hj : 0<j := by
    have hh : p<p*b := by simpa using Nat.mul_lt_mul_of_pos_left h₁ hp.pos
    have hh' := increasing hh
    by_contra! hh''
    rw [show j=0 by omega,pow_zero,pow_one] at hf
    omega
  obtain ⟨w,u,hu,hw⟩ := Nat.exists_eq_pow_mul_and_not_dvd h₀.ne' s hs.ne_one
  rw [ht,←pow_mul] at hf
  obtain ⟨k,hk,hk'⟩ := exponent_sum h he hp hr hs ht hf hw hl (by rw [mul_comm])
  have hh : e+k=e*s^j := by
    rw [h.mul (dvd_refl _),ht,hk,←pow_add] at hf
    exact (Nat.pow_right_inj hr.one_lt).mp hf
  have hm : s^(w+1) ∣ e*s^j := by
    rw [hw,mul_right_comm,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow s (by omega)) _
  rw [←hh,Nat.dvd_add_left hk',hw,pow_succ] at hm
  exact hu (Nat.dvd_of_mul_dvd_mul_left (pow_pos hs.pos _) hm)

end A211384Reflect19
#print axioms A211384Reflect19.power_descent
