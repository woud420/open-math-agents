import A211384Reflect19Stride

/-!
# Deleting one prime from a least tight counterexample

Write n=pqx, b=qx and q<p with 1<x. If a(b) ≤ a(p)^2,
then a(b−1) shares at least a(q) with a(p). Except when
a(b) = a(p)^2 and the jump at b equals a(p), this gcd is
a proper divisor of a(p).
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

theorem deletion_jump (h : Tight (p*(q*x))) (he : ¬Earlier (p*(q*x)))
    (hp : p.Prime) (hq : q.Prime) (hx : 1<x) :
    a p ≤ a (q*x)-a (q*x-1) := by
  have hn : 0<q*x := Nat.mul_pos hq.pos (by omega)
  have h₀ := increasing (show q*x-1<q*x by omega)
  have h₁ := h.gap hp
  have h₂ := (h.prime hp (dvd_mul_right ..)).2.2
  by_contra! hu
  have hv : a (q*x)=a (q*x-1)+1 := by
    by_contra! hh
    have := Nat.le_of_dvd (show 0<a (q*x)-a (q*x-1)-1 by omega) h₁
    omega
  have hd : q*x∣p*(q*x) := dvd_mul_left ..
  have h₃ : q<q*x := by simpa using Nat.mul_lt_mul_of_pos_left hx hq.pos
  have h₄ : ¬(q*x).Prime := Nat.not_prime_of_dvd_of_ne (dvd_mul_right ..) hq.ne_one h₃.ne
  have h₅ : q*x≠10 := by
    intro hh
    have hd' : 2∣p*(q*x) := by rw [hh];exact dvd_mul_of_dvd_right (by decide) _
    have := (h.prime Nat.prime_two hd').1
    omega
  have h₆ : q*x≠25 := by
    intro hh
    have hq' : q∣5 := hq.dvd_of_dvd_pow (n:=2)
      (by rw [show 5^2=25 by decide,←hh];exact dvd_mul_right ..)
    have : q=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hq').resolve_left hq.ne_one
    subst q
    have : x=5 := by omega
    subst x
    exact (by decide +kernel : a (5*5)≠a 5*a 5) (h.mul hd)
  exact he ⟨q*x,by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hn,
    hq.one_lt.trans h₃,h₄,h₅,h₆,hv⟩

theorem alignment (hp : 1<p) (ha : p-1∣p*b-1) (hb : 1<b) : p-1∣b-1 ∧ p≤b := by
  have h₀ := Nat.dvd_sub ha (dvd_mul_right (p-1) b)
  have := Nat.le_mul_of_pos_left b (by omega : 0<p)
  rw [Nat.sub_mul,one_mul,show p*b-1-(p*b-b)=b-1 by omega] at h₀
  have := Nat.le_of_dvd (show 0<b-1 by omega) h₀
  exact ⟨h₀,by omega⟩

theorem overlap (h : Tight (p*(q*x))) (he : ¬Earlier (p*(q*x)))
    (hp : p.Prime) (hq : q.Prime) (hx : 1<x) (hu : a (q*x) ≤ a p^2) :
    a q ≤ Nat.gcd (a p) (a (q*x-1)) := by
  have h₀ := deletion_jump h he hp hq hx
  have hd : q*x∣p*(q*x) := dvd_mul_left ..
  have h₁ := h.jump hq hd hx
  obtain ⟨hp',ha,_⟩ := h.prime hp (dvd_mul_right ..)
  have h₂ : q < q*x := by simpa using Nat.mul_lt_mul_of_pos_left hx hq.pos
  have h₃ := (alignment hp.one_lt ha (hq.one_lt.trans h₂)).2
  have h₄ : p < q*x := h₃.lt_of_ne (by
    intro hh
    exact Nat.not_prime_of_dvd_of_ne (dvd_mul_right ..) hq.ne_one h₂.ne (hh ▸ hp))
  obtain hw | hw := stride_overlap h.bad hp hp' h₄ ha
  · exact (hw.2.not_ge (hu.trans (by rw [sq];exact Nat.mul_le_mul_left _ h₀))).elim
  have hm : mult (q*x) p=a (q*x) := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hp.pos)
    rw [←mult_eq,mul_comm (q*x),h.mul (dvd_refl _),mul_comm]
  rw [hm] at hw
  have hh := hw.2
  by_contra! hh'
  have hh₀ := Nat.mul_le_mul_right (a (q*x)-a (q*x-1)) hh'
  rw [Nat.succ_mul] at hh₀
  have hh₁ := Nat.mul_le_mul_left (a q) h₁.le
  rw [←h.mul hd] at hh₁
  have hh₂ := increasing (show q*x-1<q*x by omega)
  omega

theorem overlap_full (h : Tight (p*(q*x))) (he : ¬Earlier (p*(q*x)))
    (hp : p.Prime) (hq : q.Prime) (hx : 1<x) (hu : a (q*x) ≤ a p^2)
    (hf : a p∣a (q*x-1)) :
    a (q*x) = a p^2 ∧ a (q*x)-a (q*x-1)=a p := by
  have h₀ := deletion_jump h he hp hq hx
  obtain ⟨hp',ha,hr⟩ := h.prime hp (dvd_mul_right ..)
  have h₂ : q < q*x := by simpa using Nat.mul_lt_mul_of_pos_left hx hq.pos
  have h₃ := (alignment hp.one_lt ha (hq.one_lt.trans h₂)).1
  have hc : (a p).Coprime (a (p-1)) := by rw [hr];simp
  have h₄ := Nat.le_of_dvd (pos _ (show 0<q*x-1 by have := hq.one_lt;omega))
    (hc.mul_dvd_of_dvd_of_dvd hf (term_dvd h₃))
  rw [sq,hr] at hu ⊢
  rw [hr] at h₄ h₀
  rw [mul_add,mul_one] at hu ⊢
  omega

theorem least_divisor (h : Tight (p*(q*x))) (he : ¬Earlier (p*(q*x)))
    (hp : p.Prime) (hq : q.Prime) (hx : 1<x) (hu : a (q*x) < a p^2) :
    ∃ g, g∣a p ∧ g∣a (q*x-1) ∧ a q ≤ g ∧ g<a p := by
  have hg := Nat.gcd_dvd_left (a p) (a (q*x-1))
  refine ⟨_,hg,Nat.gcd_dvd_right ..,overlap h he hp hq hx hu.le,?_⟩
  apply (Nat.le_of_dvd (pos _ hp.pos) hg).lt_of_ne
  intro h'
  have h₀ := Nat.gcd_dvd_right (a p) (a (q*x-1))
  rw [h'] at h₀
  exact hu.ne (overlap_full h he hp hq hx hu.le h₀).1

theorem prime_descent (h : Tight (p*(q*x))) (hp : p.Prime) (hq : q.Prime)
    (ho : q<p) (hx : 1<x) (ht : (a p).Prime) (hu : a (q*x) ≤ a p^2) :
    Earlier (p*(q*x)) := by
  by_contra he
  have h₀ := hq.one_lt.trans_le (increasing.id_le q)
  have h₁ := increasing ho
  rcases hu.eq_or_lt with hh | hh
  · have hd : a q∣a p^2 := by rw [←hh,h.mul (dvd_mul_left ..)];exact dvd_mul_right ..
    obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow ht).mp hd
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h] at hk'
      omega
    exact h₁.not_ge ((Nat.le_self_pow h.ne' _).trans_eq hk'.symm)
  obtain ⟨g,hg,_,hl,hr⟩ := least_divisor h he hp hq hx hh
  exact Nat.not_prime_of_dvd_of_ne hg (by omega) hr.ne ht

end A211384Reflect19
#print axioms A211384Reflect19.overlap
#print axioms A211384Reflect19.least_divisor
#print axioms A211384Reflect19.prime_descent
