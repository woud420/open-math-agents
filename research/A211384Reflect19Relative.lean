import A211384Reflect19Cover

/-!
# The relative exponents form a unit sum

If n is a least tight counterexample of length at least three, and
a(n)=r^E with r prime, each prime term a(p)=r^e has e dividing E.
The numbers E/e are non-prime-powers with pairwise incomparable
divisibility and reciprocal sum one.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {r E e f d : ℕ}

def expAt (r p : ℕ) := Nat.log r (a p)

def relative (r E p : ℕ) := E/(expAt r p)

theorem exp_value (hr : r.Prime) (hs : a n=r^E) (hd : p∣n) :
    a p = r^(expAt r p) := by
  have h₀ := term_dvd hd
  rw [hs] at h₀
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hr).mp h₀
  rw [expAt,hk,Nat.log_pow hr.one_lt]

theorem exp_total (h : Tight n) (hr : r.Prime) (hs : a n=r^E)
    {L : List ℕ} (hl : L.prod ∣ n) :
    a L.prod=r^(L.map (expAt r)).sum := by
  induction L with
  | nil => rw [List.prod_nil,List.map_nil,List.sum_nil,pow_zero];rfl
  | cons p L ih =>
    rw [List.prod_cons] at hl ⊢
    rw [h.mul hl,exp_value hr hs ((dvd_mul_right ..).trans hl),
      ih ((dvd_mul_left ..).trans hl),List.map_cons,List.sum_cons,pow_add]

theorem relative_exact (h : Tight n) (hr : r.Prime) (hs : a n=r^E)
    (hp : p.Prime) (hd : p∣n) :
    1 < relative r E p ∧ E=relative r E p*expAt r p ∧ E/relative r E p=expAt r p := by
  have h₀ := exp_value hr hs hd
  have h₁ := exponent_factor h hp hd hr.one_lt hs h₀
  have h₂ : p<n := by
    have := h.bad.1
    exact (Nat.le_of_dvd (by omega : 0<n) hd).lt_of_ne (fun hh => h.bad.2.1 (hh ▸ hp))
  have h₃ := increasing h₂
  rw [h₀,hs] at h₃
  have h₄ := (Nat.pow_lt_pow_iff_right hr.one_lt).mp h₃
  have h₅ : E=relative r E p*expAt r p := (Nat.div_mul_cancel h₁).symm
  have h₆ : 1<relative r E p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=expAt r p)
    rw [one_mul,←h₅]
    exact h₄
  refine ⟨h₆,h₅,?_⟩
  exact Nat.div_div_self h₁ (by omega)

theorem exponent_allowed (h : Tight n) (he : ¬Earlier n)
    (hl : 3≤n.primeFactorsList.length)
    (hr : r.Prime) (hs : a n=r^E) (hp : p.Prime) (hd : p∣n) :
    Allow (relative r E p) ∧ E%(relative r E p)=0 := by
  obtain ⟨h₀,h₁,_⟩ := relative_exact h hr hs hp hd
  refine ⟨⟨h₀,?_⟩,Nat.mod_eq_zero_of_dvd ⟨_,h₁⟩⟩
  intro s j hsp hj
  have h₂ : a n = a p^(s^j) := by
    rw [exp_value hr hs hd,←pow_mul,mul_comm,←hj,←h₁,hs]
  obtain ⟨b,rfl⟩ := hd
  have hb : ¬b.Prime := by
    intro hh
    have hm := primeLinks_pair (Nat.mul_pos hp.pos hh.pos).ne' hh hp (dvd_refl (p*b))
    have hn := hm.length_eq
    rw [Nat.div_self (Nat.mul_pos hp.pos hh.pos)] at hn
    simp [primeLinks,pack] at hn
    omega
  exact he (power_descent h hp hb hr hsp (exp_value hr hs (dvd_mul_right ..)) h₂)

private theorem reversed (hE : 0<E) {u v : ℕ}
    (hu : E=u*e) (hv : E=v*f) (h : u∣v) : f∣e := by
  obtain ⟨w,rfl⟩ := h
  have h₀ := Nat.pos_of_mul_pos_right (show 0<u*e by omega)
  rw [mul_assoc] at hv
  have hh := hu.symm.trans hv
  exact ⟨w,by rw [mul_comm];exact Nat.eq_of_mul_eq_mul_left h₀ hh⟩

theorem relative_pair (h : Tight n) (he : ¬Earlier n)
    (hl : 3≤n.primeFactorsList.length)
    (hr : r.Prime) (hs : a n=r^E) (hp : p.Prime) (hq : q.Prime) (hd : q*p∣n) :
    Incomparable (relative r E p) (relative r E q) := by
  have hm := h.bad.1
  have hn : n≠0 := by omega
  have hE : 0<E := by
    have : n ≤ a n := increasing.id_le n
    by_contra! hh
    rw [show E=0 by omega,pow_zero] at hs
    omega
  have h₀ : q*p<n := by
    apply (Nat.le_of_dvd (show 0<n by omega) hd).lt_of_ne
    intro hh
    subst n
    have hx := (primeLinks_pair hn hp hq hd).length_eq
    rw [Nat.div_self (Nat.mul_pos hq.pos hp.pos)] at hx
    simp [primeLinks,pack] at hx
    omega
  have hp' := (dvd_mul_left ..).trans hd
  have hq' := (dvd_mul_right ..).trans hd
  have ep := (relative_exact h hr hs hp hp').2.1
  have eq := (relative_exact h hr hs hq hq').2.1
  have ap := exp_value hr hs hp'
  have aq := exp_value hr hs hq'
  refine ⟨fun ht => incomparable h he hp hq hd h₀ ap aq (reversed hE ep eq ht),?_⟩
  rw [mul_comm] at hd h₀
  exact fun ht => incomparable h he hq hp hd h₀ aq ap (reversed hE eq ep ht)

end A211384Reflect19
#print axioms A211384Reflect19.relative_pair
#print axioms A211384Reflect19.exponent_allowed
#print axioms A211384Reflect19.exp_total
