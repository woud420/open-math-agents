import A211384ABCCommonPower
import Mathlib.Algebra.BigOperators.ModEq

/-!
# The consecutive quotient forces a cube at p

If a(n) is a prime power then k is odd. Hence p ≡ 1 modulo 4
and a(p) is odd. Both a(q−p) and a(k−1) are divisible by 3.
The former divides the geometric sum in U and the latter divides U−1.
-/

namespace A211384Bridge.TwoPrimes
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

open Finset

theorem three_of_even {t : ℕ} (ht : 2∣t) : 3∣a t :=
  (show 3∣a 2 by decide).trans (term_dvd ht)

theorem geom {U G m b : ℕ} (hu : 1<U) (he : U^m-1=G*(U-1))
    (hd : b∣G) (hv : b∣U-1) : b∣m := by
  have hg : G=∑ i ∈ range m, U^i := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0<U-1)
    rw [←he,geom_sum_mul_of_one_le hu.le]
  have h : 1 ≡ U [MOD b] := (Nat.modEq_iff_dvd' hu.le).mpr hv
  have hsum : ∑ i ∈ range m, (1:ℕ)^i ≡ ∑ i ∈ range m, U^i [MOD b] :=
    Nat.ModEq.sum (fun i _ => h.pow i)
  simp only [one_pow,sum_const,card_range,smul_eq_mul,mul_one,←hg] at hsum
  exact (hsum.dvd_iff dvd_rfl).mpr hd

theorem prime_restrictions {p q k n r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₃ : 3≤p) (hq₃ : 3≤q) (hk : 2≤k) (hn : n=k*p) (hn' : n-1=(k-1)*q)
    (hr : r.Prime) (has : a n=r^s) :
    ¬2∣k ∧ 4∣p-1 ∧ ¬3∣k ∧ 5≤r ∧ 2∣q-p := by
  obtain ⟨hpq,hpt,_⟩ := aligned hp₃ hk hn hn'
  have ho : 2∣p-1 := by obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega);omega
  have ho' : 2∣q-p := by
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega)
    omega
  have hdiv : a p ∣ r^s := by rw [←has,hn]; exact term_dvd (dvd_mul_left ..)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp hdiv
  have hj₀ : 0<j := by
    have : p≤a p := increasing.id_le p
    by_contra! h
    rw [show j=0 by omega,pow_zero] at hj
    omega
  have hz : r∣a p := by rw [hj];exact dvd_pow_self _ hj₀.ne'
  have hx := OMA.A211384.prime_increment _ hp₃ hp
  have hy := three_of_even ho
  have hr₃ : r≠3 := by intro h;rw [h] at hz;omega
  have hk₂ : ¬2∣k := by
    intro h
    have h₀ := three_of_even (show 2∣n by rw [hn];exact dvd_mul_of_dvd_left h _)
    rw [has] at h₀
    exact hr₃ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
      (Nat.prime_three.dvd_of_dvd_pow h₀)).symm
  have hp₄ : 4∣p-1 := by
    rw [hpt];exact Nat.mul_dvd_mul (show 2∣k-1 by omega) ho'
  have hr₂ : r≠2 := by
    have := (show 2∣a 4 by decide).trans (term_dvd hp₄)
    intro h;rw [h] at hz;omega
  have hk₃ : ¬3∣k := by
    intro h
    have h₀ := (show 2∣a 3 by decide).trans (term_dvd
      (show 3∣n by rw [hn];exact dvd_mul_of_dvd_left h _))
    rw [has] at h₀
    exact hr₂ ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp
      (Nat.prime_two.dvd_of_dvd_pow h₀)).symm
  have hr₄ : r≠4 := by intro h;subst r;exact (by decide : ¬Nat.Prime 4) hr
  have := hr.two_le
  exact ⟨hk₂,hp₄,hk₃,by omega,ho'⟩

theorem cube {p q k n U V r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₃ : 3≤p) (hq₃ : 3≤q) (hk : 2≤k)
    (hn : n=k*p) (hn' : n-1=(k-1)*q)
    (hu : a n=a (n-1)+1) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (he : U=V+1) (hr : r.Prime) (has : a n=r^s) :
    ∃ m, 0<m ∧ a p=U^m ∧ a n=U^(m+1) ∧
      a q=∑ i ∈ range (m+1), U^i ∧ 3∣m ∧ (a (q-p)).gcd (a (k-1))∣m := by
  obtain ⟨h,j,G,hh,hj,hdj,_,hU,hp',hY,hR,hq',hG,_,hdV⟩ :=
    exact_factor hp hq hp₃ hq₃ hk hn hn' hu ha hb he hr has
  obtain ⟨hk₂,_,_,_,ht⟩ := prime_restrictions hp hq hp₃ hq₃ hk hn hn' hr has
  obtain ⟨hpq,hpt,hqt⟩ := aligned hp₃ hk hn hn'
  obtain ⟨m,hm⟩ := hdj
  have hm₀ := Nat.pos_of_mul_pos_left (show 0<h*m by omega)
  have hu₀ : 1<U := by rw [hU]; exact one_lt_pow₀ hr.one_lt hh.ne'
  have hpm : a p=U^m := by rw [hp',hm,pow_mul,hU]
  have hnm : a n=U^(m+1) := by rw [ha,hpm,pow_succ]
  have hge : U^m-1=G*(U-1) := by
    rw [←hpm,OMA.A211384.prime_increment _ hp₃ hp,Nat.add_sub_cancel,hY]
  have hdt : a (q-p)∣G := by
    have h₁ := term_dvd (show q-p∣p-1 by rw [hpt];exact dvd_mul_left ..)
    have h₂ := term_dvd (show q-p∣q-1 by rw [hqt];exact dvd_mul_left ..)
    have h₃ := Nat.dvd_sub h₂ h₁
    rw [hR,hY,Nat.mul_sub,mul_one,show G*U-(G*U-G)=G from
      Nat.sub_sub_self (Nat.le_mul_of_pos_right _ (by omega))] at h₃
    exact h₃
  refine ⟨m,hm₀,hpm,hnm,?_,geom hu₀ hge ((three_of_even ht).trans hdt)
    ((three_of_even (show 2∣k-1 by omega)).trans hdV),
    geom hu₀ hge ((Nat.gcd_dvd_left ..).trans hdt) ((Nat.gcd_dvd_right ..).trans hdV)⟩
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0<U-1)
  rw [geom_sum_mul_of_one_le hu₀.le,←hnm,hu,Nat.add_sub_cancel,hb,he,Nat.add_sub_cancel]

#print axioms prime_restrictions
#print axioms cube
end A211384Bridge.TwoPrimes
