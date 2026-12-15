import A211384ProngAlign

/-!
# Scaled crossings in an interval of constant quotient

At a prime square of final width X, suppose t>p is prime and
p(p−1) ≤ kt < (k+1)(t−1) < p². For even k, let m,l be the halves
of the two endpoints. If both doubling quotients agree at d,
then d a(m)=d²C+w and d a(l)=d²C+q with w² < a(p²) ≤ q².
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem nested {p t k m l d : ℕ} (hp : 3≤p) (ht : t.Prime)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hs : a (p^2)≤a (t-1)^2) (hpt : p<t)
    (hl : p*(p-1)≤k*t) (hm : k*t<(k+1)*(t-1))
    (hr : (k+1)*(t-1)<p^2)
    (he : 2∣k) (hm' : k*t=2*m) (hℓ : (k+1)*(t-1)=2*l)
    (hd : mult 2 m=d) (hd' : mult 2 l=d) :
    ∃ C w q, a (k*t)=d^2*C+w ∧ a ((k+1)*(t-1))=d^2*C+q ∧
      w^2<a (p^2) ∧ a (p^2)≤q^2 := by
  have h₀ := increasing (show t-1<t by omega)
  have hs' := hs.trans (Nat.pow_le_pow_left h₀.le 2)
  obtain ⟨u,h,h'⟩ := consecutive ht hp hw hs' hpt hl hm hr
  obtain ⟨r,hr'⟩ := he
  have h₁ : m=r*t := by rw [hr',mul_assoc] at hm';omega
  obtain ⟨w,h₂⟩ := term_dvd (show t∣m by rw [h₁];exact dvd_mul_left ..)
  have h₃ : u=d*w := by
    rw [hm',mult_eq 2,hd,h₂,mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (pos _ ht.pos) h.symm
  have h₄ : d∣a (t-1) := by
    rw [hℓ,mult_eq 2,hd',h₃,mul_add,mul_one] at h'
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right d w) _)).mp
      (by rw [←h'];exact dvd_mul_right ..)
  obtain ⟨q,hq⟩ := h₄
  have h₅ := OMA.A211384.prime_increment t (by omega) ht
  have h₆ := increasing (hm.trans hr)
  have h₇ : u<a t := Nat.lt_of_mul_lt_mul_left (show a t*u<a t*a t by
    rw [←h,←sq];omega)
  refine ⟨q*w,u,a (t-1),?_,?_,?_,hs⟩
  · rw [h,h₅,hq,h₃];ring
  · rw [h',hq,h₃];ring
  rw [sq]
  exact (Nat.mul_le_mul_right u h₇.le).trans_lt (h ▸ h₆)

theorem nested_arith {a b c d C D T w q v z A : ℕ}
    (ha : a=T*C+w) (hb : b=T*C+q) (hc : c=T*D+v) (hd : d=T*D+z)
    (h : b≤c) (hw : w^2<A) (hq : A≤q^2) (hv : v^2<A) (hz : A≤z^2) :
    a+T<d := by
  have h₀ : v<q := by
    by_contra! hh
    exact hv.not_ge (hq.trans (Nat.pow_le_pow_left hh 2))
  have h₁ : w<z := by
    by_contra! hh
    exact hw.not_ge (hz.trans (Nat.pow_le_pow_left hh 2))
  have h₂ : C<D := Nat.lt_of_mul_lt_mul_left (show T*C<T*D by omega)
  have h₃ := Nat.mul_le_mul_left T (show C+1≤D by omega)
  rw [mul_add,mul_one] at h₃
  omega

#print axioms nested
#print axioms nested_arith
end A211384Prong
