import A211384ABCPellGapChain

/-!
# Controlling the gap parameters by earlier divisors

For every prime r of q take a(q/r) if r=2 and a(2q/r)
otherwise. Their least common multiple W controls both the
gap at q and the change of doubling quotient at q.
-/

namespace A211384ABC
open SuperGrowth A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1600000

def gapDivisor (q r : ℕ) := if r=2 then q/r else 2*(q/r)

def gapModulus (q : ℕ) := q.primeFactors.lcm (fun r => a (gapDivisor q r))

private theorem gap_divisors {q W : ℕ} (hq : 0<q)
    (hw : ∀ r ∈ q.primeFactors, a (gapDivisor q r) ∣ W) :
    q.properDivisors.lcm a ∣ (a q).gcd W ∧
    (2*q).properDivisors.lcm a ∣ (a q).lcm W := by
  constructor
  · refine lcm_dvd_of_cofactors ?_ hq
    intro r hr
    obtain ⟨_,hd,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.dvd_gcd (term_dvd (Nat.div_dvd_of_dvd hd)) ((term_dvd ?_).trans (hw r hr))
    unfold gapDivisor
    split
    · exact dvd_rfl
    exact dvd_mul_left ..
  apply lcm_dvd_of_cofactors _ (by positivity)
  intro r hr
  by_cases h : r=2
  · rw [h,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    exact Nat.dvd_lcm_left ..
  rw [Nat.primeFactors_mul (by decide) hq.ne',Nat.prime_two.primeFactors,
    Finset.mem_union,Finset.mem_singleton] at hr
  have hr₁ := hr.resolve_left h
  obtain ⟨hpr,⟨t,ht⟩,_⟩ := Nat.mem_primeFactors.mp hr₁
  have he : 2*q/r=gapDivisor q r := by
    rw [gapDivisor,ite_eq_right h,ht,mul_left_comm,Nat.mul_div_cancel_left _ hpr.pos,
      Nat.mul_div_cancel_left _ hpr.pos]
  rw [he]
  exact (hw r hr₁).trans (Nat.dvd_lcm_right ..)

theorem gap_modulus_bound {p q K L W : ℕ} (hp : p.Prime) (hq : 3≤q) (hpq : p+1=2*q)
    (hK : a (p-1)=K*a (q-1)) (hL : a (p+1)=L*a q)
    (hw₀ : 0<W) (hw : ∀ r ∈ q.primeFactors, a (gapDivisor q r) ∣ W) :
    (a q-a (q-1))*(L-K+1) ≤ q.properDivisors.lcm a*(L-K+1) ∧
    q.properDivisors.lcm a*(L-K+1) ≤ W := by
  obtain ⟨h₀,h₁⟩ := gap_divisors (by omega : 0<q) hw
  have he := pos q (by omega)
  have hg : a q-a (q-1) ≤ q.properDivisors.lcm a := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [recurrence q hq,add_mul,one_mul,add_comm _ (a (q-1))]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have hu : a (p+1) ≤ a p + (2*q).properDivisors.lcm a := by
    rw [←hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have hk : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  have hv : a p<K*a q := by
    rw [OMA.A211384.prime_increment p (by omega) hp,hK]
    have ht := Nat.mul_le_mul_left K (show a (q-1)+1≤a q from increasing (by omega))
    rw [mul_add,mul_one] at ht
    omega
  have ht : L*a q < K*a q+(a q).lcm W := by
    rw [←hL]
    exact hu.trans_lt (Nat.add_lt_add_of_lt_of_le hv
      (Nat.le_of_dvd (Nat.lcm_pos he hw₀) h₁))
  have ht' : a q ∣ (a q).lcm W := Nat.dvd_lcm_left ..
  obtain ⟨I,hI⟩ := ht'
  have hi : 0<I := Nat.pos_of_mul_pos_left
    (show 0<a q*I by rw [←hI]; exact Nat.lcm_pos he hw₀)
  have hi' : L-K+1≤I := by
    have hl : L<K+I := by
      apply Nat.lt_of_mul_lt_mul_right (a:=a q)
      rw [add_mul,mul_comm I,←hI]
      exact ht
    omega
  have hprod : (a q).gcd W*I=W := by
    apply Nat.eq_of_mul_eq_mul_left he
    rw [mul_left_comm,←hI,Nat.gcd_mul_lcm]
  exact ⟨Nat.mul_le_mul_right _ hg,
    (Nat.mul_le_mul (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ he) h₀) hi').trans hprod.le⟩

theorem gap_modulus {p q : ℕ} (hp : p.Prime) (hq : 3≤q) (hpq : p+1=2*q) :
    let K := a (p-1)/a (q-1)
    let L := a (p+1)/a q
    (a q-a (q-1))*(L-K+1) ≤ gapModulus q := by
  intro K L
  have hk : a (p-1)=K*a (q-1) := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hl : a (p+1)=L*a q := by
    have h₀ := term_dvd (show q ∣ p+1 by rw [hpq]; exact dvd_mul_left ..)
    rw [mul_comm L,Nat.mul_div_cancel' h₀]
  have hw : 0<gapModulus q := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro r hr
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpr.pos
    exact (pos _ (show 0<gapDivisor q r by unfold gapDivisor; split <;> omega)).ne'
  have h := gap_modulus_bound hp hq hpq hk hl hw
    (fun _ hr => Finset.dvd_lcm (f:=fun r => a (gapDivisor q r)) hr)
  exact h.1.trans h.2

theorem prime_power_modulus {r e : ℕ} (hr : r.Prime) :
    gapModulus (r^(e+1)) = if r=2 then a (r^e) else a (2*r^e) := by
  rw [gapModulus,Nat.primeFactors_pow _ (by omega),hr.primeFactors,Finset.lcm_singleton]
  dsimp [gapDivisor]
  rw [pow_succ,Nat.mul_div_cancel _ hr.pos]
  split <;> simp

theorem no_rise_two {p q K L e : ℕ} (hp : p.Prime) (hq : 3≤q) (hpq : p+1=2*q)
    (hK : a (p-1)=K*a (q-1)) (hL : a (p+1)=L*a q) (he : q=2^(e+1)) :
    L≤K := by
  have ht : gapModulus q=a (2^e) := by
    rw [he,prime_power_modulus Nat.prime_two]
    simp
  have hf := pos (2^e) (by positivity)
  have hw₀ : 0<gapModulus q := ht.symm ▸ hf
  have hh := (gap_modulus_bound hp hq hpq hK hL hw₀
    (fun _ hr => Finset.dvd_lcm (f:=fun r => a (gapDivisor q r)) hr)).2
  rw [ht] at hh
  have hd : 2^e ∈ q.properDivisors := by
    rw [he,pow_succ]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by
      have : 0<2^e := by positivity
      omega⟩
  have h₀ := Nat.le_of_dvd mpos (Finset.dvd_lcm (f:=a) hd)
  have h₁ := (Nat.mul_le_mul_right _ h₀).trans hh
  have h₂ := Nat.le_of_mul_le_mul_left (show a (2^e)*(L-K+1)≤a (2^e)*1 by omega) hf
  omega

private theorem gap_cancel {E F G H K T : ℕ} (he : E=F+G) (hg : 0<G) (hk : 2≤K)
    (hh : 2≤H) (ht : E ∣ T*((K*F+1)*H+1)) :
    E < H*(K*G)*E.gcd T := by
  let D := H*(K*G)-(H+1)
  have h₀ : 2≤K*G := hk.trans (Nat.le_mul_of_pos_right _ hg)
  have hd : H+1<H*(K*G) := by nlinarith
  have he' : (K*F+1)*H+1+D=E*(K*H) := by
    have h : (K*F+1)*H+1+H*(K*G) = E*(K*H)+(H+1) := by rw [he]; ring
    unfold D
    omega
  have h₁ : E ∣ T*D := by
    apply (Nat.dvd_add_right ht).mp
    rw [←mul_add,he']
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have h₂ : E ∣ D*E.gcd T := by
    rw [←Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left ..) (by rw [mul_comm]; exact h₁)
  have hp := Nat.gcd_pos_of_pos_left T (show 0<E by omega)
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hd) hp) h₂).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega) hp)

theorem gap_gcd {E F G H K L : ℕ} (he : E=F+G) (hg : 0<G) (hk : 2≤K)
    (hh : 2≤H) (hl : K*F+1<L*E) (ht : L*E ∣ K*F*((K*F+1)*H+1)) :
    E < H*(K*G)*E.gcd (K*F) ∧
    (L≤K → E < H*(K*G)*E.gcd F) := by
  refine ⟨gap_cancel he hg hk hh ((dvd_mul_left E L).trans ht),?_⟩
  intro h
  rcases lt_or_eq_of_le h with h | rfl
  · have h₀ := Nat.mul_le_mul_right E (show L+1≤K by omega)
    rw [add_mul,one_mul,he,mul_add K] at h₀
    rw [he] at hl
    have h₁ := Nat.le_mul_of_pos_left (K*G) (show 0<H by omega)
    exact (show E<H*(K*G) by omega).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (by omega)))
  rw [mul_assoc L F] at ht
  exact gap_cancel he hg hk hh (Nat.dvd_of_mul_dvd_mul_left (by omega) ht)

theorem half_gcd {p q H : ℕ} (hp : p.Prime) (hq : 3≤q) (hpq : p+1=2*q)
    (hh : 2≤H) (hb : a (p^2-1)=a (p-1)*(a p*H+1)) :
    let E := a q
    let F := a (q-1)
    let K := a (p-1)/F
    let L := a (p+1)/E
    E < H*(K*(E-F))*E.gcd (a (p-1)) ∧
    (L≤K ∨ (∃ e : ℕ, q=2^(e+1)) → E < H*(K*(E-F))*E.gcd F) := by
  intro E F K L
  have hk : a (p-1)=K*F := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hl : a (p+1)=L*E := by
    have h₀ := term_dvd (show q ∣ p+1 by rw [hpq]; exact dvd_mul_left ..)
    rw [mul_comm L,Nat.mul_div_cancel' h₀]
  have hx := OMA.A211384.prime_increment p (by omega) hp
  rw [hk] at hx
  have ho := increasing (show p<p+1 by omega)
  rw [hl,hx] at ho
  have hd : L*E ∣ K*F*((K*F+1)*H+1) := by
    rw [← hl,←hx,← hk,←hb]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  have hK : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*F<K*F by unfold F at *; omega)
  have hg : F<E := increasing (by omega)
  obtain ⟨h₀,h₁⟩ := gap_gcd (show E=F+(E-F) by omega) (by omega) hK hh ho hd
  refine ⟨by rw [hk]; exact h₀,?_⟩
  rintro (h|⟨e,he⟩)
  · exact h₁ h
  exact h₁ (no_rise_two hp hq hpq hk hl he)

end A211384ABC

#print axioms A211384ABC.gap_modulus
#print axioms A211384ABC.prime_power_modulus
#print axioms A211384ABC.half_gcd
