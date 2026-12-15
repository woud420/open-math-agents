import A211384AdjacentPlateau

/-!
# Exclusion by one prime in the interval

Suppose a(li)=V a(i) from p through q. At any prime j in (p,q]
with j≥3, the open interval between l(j−1) and lj contains no
index whose term is divisible by V. In particular each d with
V dividing a(d) excludes residues 1 through l−1 of lj modulo d.
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem interior {n p q l V j x : ℕ} (hu : Bad n) (hn : n-1=l*q)
    (ha : a n=a p*(V+1)) (hb : a (n-1)=a q*V)
    (h : a (l*p)=a p*V) (hj : j.Prime) (hj₀ : 3≤j) (hi : p<j) (hj' : j≤q)
    (hx : l*(j-1)<x) (hx' : x<l * j) : ¬V∣a x := by
  intro he
  have h₀ := prime_width hu hn ha hb h hj hj₀ hi hj'
  have h₁ := increasing hx
  have h₂ := increasing hx'
  have h₃ : V∣a (l*(j-1)) := by
    rw [plateau hu hn ha hb le_rfl (show p≤ j-1 by omega) (by omega) h]
    exact dvd_mul_left ..
  exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt h₁) (by omega : a x-a (l*(j-1))<V)
    (Nat.dvd_sub he h₃)

theorem residue {n p q l V j d r : ℕ} (hu : Bad n) (hn : n-1=l*q)
    (ha : a n=a p*(V+1)) (hb : a (n-1)=a q*V)
    (h : a (l*p)=a p*V) (hj : j.Prime) (hj₀ : 3≤j) (hi : p<j) (hj' : j≤q)
    (hd : V∣a d) (hr : 0<r) (hr' : r<l) : ¬l * j≡r [MOD d] := by
  intro he
  have h₀ := Nat.le_mul_of_pos_right l hj.pos
  have h₁ : d∣l * j-r := (Nat.modEq_iff_dvd' (by omega : r≤l * j)).mp he.symm
  exact interior hu hn ha hb h hj hj₀ hi hj'
    (by rw [Nat.mul_sub,mul_one];omega : l*(j-1)<l * j-r)
    (by omega) (hd.trans (term_dvd h₁))

theorem avoid {n p q l j d r : ℕ} (hu : Bad n) (hn : n-1=l*q)
    (ha : a n=a p*(a l+1)) (hb : a (n-1)=a q*a l)
    (hp : 0<p) (hp' : p∣n) (hj : j.Prime) (hj₀ : 3≤j) (hi : p<j) (hj' : j≤q)
    (hd : a l∣a d) (hr : 0<r) (hr' : r<l) : ¬l * j≡r [MOD d] :=
  residue hu hn ha hb (saturated hu hn ha hb hp' hp le_rfl (hi.le.trans hj') rfl)
    hj hj₀ hi hj' hd hr hr'

theorem avoid21 {n p q j : ℕ} (hu : Bad n) (hn : n-1=2*q)
    (ha : a n=a p*(a 2+1)) (hb : a (n-1)=a q*a 2)
    (hp : 0<p) (hp' : p∣n) (hj : j.Prime) (hj₀ : 3≤j) (hi : p<j) (hj' : j≤q) :
    ¬j≡11 [MOD 21] := by
  intro he
  exact avoid hu hn ha hb hp hp' hj hj₀ hi hj' (by decide +kernel : a 2∣a 21)
    (by decide : 0<1) (by decide) ((he.mul_left 2).trans (by decide))

#print axioms interior
#print axioms residue
#print axioms avoid
#print axioms avoid21
end A211384Adjacent
