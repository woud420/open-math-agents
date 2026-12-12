import OMAReductions.R_oeis_a211384_R1_H1_R1
import Mathlib

/-!
# Unbounded doubling ratios for OEIS A211384

Uses the sequence and divisibility lemma from the Left to Solve A211384 reductions.
A bounded doubling ratio would force long intervals with a constant ratio for each
fixed dilation. Matching two such intervals produces a gap larger than the ratio
allows at a prime increment.
-/

namespace Doubling
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open ArithmeticFunction vonMangoldt Filter

private theorem many_ap {q r : ℕ} (hq : q ≠ 0) (hr : r.Coprime q)
    (B C : ℕ) (label : ℕ → Fin (C+1)) :
    ∃ m, ∃ u v : ℕ, B < u ∧ u < v ∧ v ≤ 2^(m+1) ∧ 2^m ≤ u ∧
      u.Prime ∧ v.Prime ∧ u ≡ r [MOD q] ∧ v ≡ r [MOD q] ∧
      label u = label v := by
  have : NeZero q := ⟨hq⟩
  let S := {n : ℕ | B < n ∧ n.Prime ∧ n ≡ r [MOD q]}
  have hdiv : ¬ Summable (fun x : S => Real.log x.val / x.val) := by
    intro hh
    apply not_summable_residueClass_prime_div ((ZMod.isUnit_iff_coprime r q).mpr hr)
    have hh' : Summable (S.indicator fun n : ℕ => Real.log n / n) :=
      summable_subtype_iff_indicator.mp hh
    refine hh'.congr_atTop ?_
    filter_upwards [eventually_gt_atTop B] with n hn
    by_cases hp : n.Prime
    · by_cases h : n ≡ r [MOD q]
      · have he := (ZMod.natCast_eq_natCast_iff n r q).mpr h
        rw [Set.indicator_of_mem (show n ∈ S from ⟨hn,hp,h⟩)]
        simp [hp,residueClass,he,vonMangoldt_apply_prime hp]
      · have he := mt (ZMod.natCast_eq_natCast_iff n r q).mp h
        rw [Set.indicator_of_notMem (show n ∉ S from fun h' => h h'.2.2)]
        simp [hp,residueClass,he]
    · rw [Set.indicator_of_notMem (show n ∉ S from fun h' => hp h'.2.1)]
      simp [hp]
  let f (m : ℕ) := ((m:ℝ)+1) * Real.log 2 * (1/2:ℝ)^m
  have hf : Summable f := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1/2:ℝ)‖ < 1)
    have h₂ := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)
    apply ((h₁.add h₂).mul_left (Real.log 2)).congr
    intro i
    simp only [f]
    ring
  let J (x : S) : ℕ := Nat.log 2 x.val
  have hb (x : S) : Real.log x.val / x.val ≤ f (J x) := by
    have hx : 0 < x.val := x.property.2.1.pos
    have hl : (2:ℝ)^(J x) ≤ x.val := by
      exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
    have hu : (x.val:ℝ) ≤ 2^(J x+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.val).le
    have hx' : (0:ℝ) < x.val := by exact_mod_cast hx
    have hlog := Real.log_le_log hx' hu
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
    unfold f
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) hlog (by positivity) hl
  by_contra! h
  have hinj : Function.Injective (fun x : S => (J x, label x.val)) := by
    suffices ∀ x y : S, J x = J y → label x.val = label y.val → x.val < y.val → False by
      intro x y he
      obtain ⟨hJ,hE⟩ := Prod.mk.inj he
      apply Subtype.ext
      exact le_antisymm (le_of_not_gt (this y x hJ.symm hE.symm)) (le_of_not_gt (this x y hJ hE))
    intro x y he hL hxy
    have h₁ : 2^(J x) ≤ x.val := Nat.pow_log_le_self 2 x.property.2.1.ne_zero
    have h₂ : y.val ≤ 2^(J x + 1) := by
      rw [he]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) y.val).le
    exact h (J x) x.val y.val x.property.1 hxy h₂ h₁ x.property.2.1 y.property.2.1
      x.property.2.2 y.property.2.2 hL
  have hf' : Summable (fun x : ℕ × Fin (C+1) => f x.1) := by
    simpa using hf.mul_of_nonneg (show Summable (fun _ : Fin (C+1) => (1:ℝ)) from summable_of_hasFiniteSupport (Set.toFinite _))
      (by intro i; unfold f; positivity) (by intro i; norm_num)
  exact hdiv ((hf'.comp_injective hinj).of_nonneg_of_le
    (fun x => div_nonneg (Real.log_nonneg (by exact_mod_cast x.property.2.1.one_lt.le))
      (by positivity)) hb)

private theorem pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : 3 ≤ n
    · rw [recurrence n ht]
      apply Nat.mul_pos (Nat.succ_pos _)
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      intro d hd
      exact (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)).ne'
    · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      all_goals decide

theorem increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : 3 ≤ n+1
  · have hm : 0 < (n+1).properDivisors.lcm a := by
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      exact fun d hd => (pos d (Nat.pos_of_mem_properDivisors hd)).ne'
    rw [recurrence _ hn,Nat.add_sub_cancel, Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ hm
  · have h : n ≤ 1 := by omega
    interval_cases n <;> decide

def Bounded (C : ℕ) : Prop := ∀ n, a (2*n) ≤ C * a n

theorem expand {C : ℕ} (hc : Bounded C) (n j : ℕ) :
    a (2^j*n) ≤ C^j * a n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (hc _).trans (Nat.mul_le_mul_left _ ih)

def Q (k n : ℕ) := a (k*n) / a n

theorem mul_Q (k n : ℕ) : Q k n * a n = a (k*n) :=
  Nat.div_mul_cancel (term_dvd (dvd_mul_left ..))

theorem Q_bound {C : ℕ} (hc : Bounded C) (k n : ℕ) (hn : 0 < n) :
    Q k n ≤ C^k := by
  apply (Nat.div_le_iff_le_mul (pos n hn)).mpr
  have hh := increasing.monotone (Nat.mul_le_mul_right n (Nat.lt_two_pow_self (n:=k)).le)
  have := hh.trans (expand hc n k)
  have := pos n hn
  omega

/-- In one dyadic interval, a label bounds the values of both a(n) and a(kn)
to within a small relative error. Their integer ratio must then agree. -/
private theorem close_ratio {D U V X Y i j : ℕ}
    (hxy : X ≤ Y)
    (hu : U = i*X) (hv : V = j*Y)
    (hj : j ≤ D)
    (hm : U ≤ V) (h₁ : D * (Y-X) < X) (h₂ : V-U < X) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh := Nat.mul_le_mul (show i+1 ≤ j by omega) hxy
    rw [Nat.add_mul,one_mul] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_right X (show j+1 ≤ i by omega)
    rw [Nat.add_mul,one_mul] at hh
    have hw := (Nat.mul_le_mul_right (Y-X) hj).trans_lt h₁
    rw [Nat.mul_sub] at hw
    omega

def score (D k n : ℕ) := D*a n + a (k*n)

private theorem score_mono {D k x y : ℕ} (h : x ≤ y) : score D k x ≤ score D k y :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (increasing.monotone h))
    (increasing.monotone (Nat.mul_le_mul_left _ h))

private theorem equal_ratio {C k x y : ℕ} (hc : Bounded C) (h : x ≤ y)
    (hsmall : score (C^k) k y < score (C^k) k x + a x) :
    Q k x = Q k y := by
  have hx : 0 < x := by
    by_contra! hz
    have hz' : a x = 0 := by rw [show x=0 by omega]; decide
    have := score_mono (D:=C^k) (k:=k) h
    omega
  have h₁ := increasing.monotone h
  have h₂ := increasing.monotone (Nat.mul_le_mul_left k h)
  have h₃ := Nat.mul_le_mul_left (C^k) h₁
  unfold score at hsmall
  exact close_ratio h₁ (mul_Q k x).symm (mul_Q k y).symm (Q_bound hc k y (by omega))
    h₂ (by rw [Nat.mul_sub]; omega) (by omega)

private theorem band_bound {C : ℕ} (hc : Bounded C) (k n : ℕ) (hn : 0 < n) :
    score (C^k) k n / a (2^(Nat.log 2 n)) ≤ (C^k+C^k)*C := by
  let b := 2^(Nat.log 2 n)
  have hnb : n ≤ 2*b := by
    unfold b
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have ha := (increasing.monotone hnb).trans (hc b)
  have hb := Nat.mul_le_mul_right (a n) (Q_bound hc k n hn)
  rw [mul_Q] at hb
  have hle : score (C^k) k n ≤ (C^k+C^k)*C * a b := by
    rw [mul_assoc, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) (hb.trans (Nat.mul_le_mul_left _ ha))
  exact Nat.div_le_of_le_mul (by rw [mul_comm _ ((C^k+C^k)*C)]; exact hle)

/-- Bounded doubling would give intervals of length q ending at arbitrarily large primes
in any prescribed invertible residue class on which the multiplier is constant. -/
theorem plateau {C q r : ℕ} (hc : Bounded C) (hq : q ≠ 0) (hr : r.Coprime q)
    (k B : ℕ) :
    ∃ p, B < p ∧ p.Prime ∧ p ≡ r [MOD q] ∧
      ∀ x, p-q ≤ x → x ≤ p → Q k x = Q k p := by
  let D := (C^k+C^k)*C
  let label (n : ℕ) : Fin (D+1) :=
    ⟨if 0 < n then score (C^k) k n / a (2^(Nat.log 2 n)) else 0, by
      split
      · exact Nat.lt_succ_of_le (band_bound hc k _ (by assumption))
      · omega⟩
  obtain ⟨m,u,v,hu,huv,hv,hm,hpu,hpv,hru,hrv,hl⟩ := many_ap hq hr (B+2) D label
  have hqv : q ≤ v-u := Nat.le_of_dvd (by omega)
    ((Nat.modEq_iff_dvd' huv.le).mp (hru.trans hrv.symm))
  have hvl : v < 2^(m+1) := by
    apply lt_of_le_of_ne hv
    intro he
    have hd : 2 ∣ v := he.symm ▸ dvd_pow_self 2 (by omega : m+1 ≠ 0)
    rcases (Nat.dvd_prime hpv).mp hd with h|h <;> omega
  have hum : Nat.log 2 u = m := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hm
    have := Nat.log_lt_of_lt_pow hpu.ne_zero (huv.trans hvl)
    omega
  have hvm : Nat.log 2 v = m := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (hm.trans huv.le)
    have := Nat.log_lt_of_lt_pow hpv.ne_zero hvl
    omega
  have heq := congrArg Fin.val hl
  simp only [label, if_pos hpu.pos, if_pos hpv.pos, hum, hvm] at heq
  have hs := Nat.lt_div_mul_add (a:=score (C^k) k v) (pos (2^m) (by positivity))
  rw [← heq] at hs
  have hw := Nat.div_mul_le_self (score (C^k) k u) (a (2^m))
  refine ⟨v,by omega,hpv,hrv,?_⟩
  intro x hx hx'
  apply equal_ratio hc hx'
  have hux : u ≤ x := by omega
  have := score_mono (D:=C^k) (k:=k) hux
  have := increasing.monotone (hm.trans hux)
  omega

private theorem div3_Q {p k : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hk : 3 ∣ a k) :
    3 ∣ Q k p := by
  have hp2 := hp.odd_of_ne_two (by omega)
  have he : 2 ∣ p-1 := by obtain ⟨t,ht⟩ := hp2; omega
  have hprev := (show 3 ∣ a 2 by decide).trans (term_dvd he)
  have hunit := OMA.A211384.prime_increment p h3 hp
  have hx : 3 ∣ Q k p * a p := by
    rw [mul_Q]
    exact hk.trans (term_dvd (dvd_mul_right ..))
  exact (Nat.prime_three.dvd_mul.mp hx).resolve_right (by omega)

private theorem raise_power {p k m x j : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hk : 3 ∣ a k) (he : Q k x = Q k p)
    (hm : 3^j ∣ a m) (hx : m ∣ x) : 3^(j+1) ∣ a (k*x) := by
  rw [← mul_Q,he,pow_succ']
  exact Nat.mul_dvd_mul (div3_Q hp hp3 hk) (hm.trans (term_dvd hx))

set_option maxRecDepth 24000 in
private theorem twenty_seven : 3 ∣ a 27 := by decide +kernel

/-- The odd multiplier 27 lets us keep the indices odd. -/
theorem odd_power {C : ℕ} (hc : Bounded C) (j : ℕ) :
    ∃ m, 0 < m ∧ Odd m ∧ 3^j ∣ a m := by
  induction j with
  | zero => exact ⟨1,by decide,by decide,by simp⟩
  | succ j ih =>
    obtain ⟨m,hm,ho,hd⟩ := ih
    have hr : (m+2).Coprime (2*m) := by
      apply Nat.Coprime.mul_right
      · exact Nat.coprime_two_right.mpr (by obtain ⟨t,ht⟩ := ho; exact ⟨t+1,by omega⟩)
      · rw [Nat.add_comm,Nat.coprime_add_self_left]
        exact Nat.coprime_two_left.mpr ho
    obtain ⟨p,hp,hpr,hrp,hs⟩ := plateau hc (by omega : 2*m ≠ 0) hr 27 2
    have hx : m ∣ p-2 := by
      have ht := hrp.of_dvd (dvd_mul_left m 2)
      have hr2 : m+2 ≡ 2 [MOD m] := by rw [Nat.add_comm]; exact Nat.add_mod_right _ _
      exact (Nat.modEq_iff_dvd' (by omega : 2 ≤ p)).mp (hr2.symm.trans ht.symm)
    have hodd : Odd (27*(p-2)) := by
      obtain ⟨t,ht⟩ := hpr.odd_of_ne_two (by omega)
      exact ⟨27*t-14,by omega⟩
    exact ⟨27*(p-2),by omega,hodd,raise_power hpr hp twenty_seven
      (hs (p-2) (by omega) (by omega)) hd hx⟩

/-- Grow the same power at a second index coprime to a specified odd modulus. -/
theorem avoiding_power {C : ℕ} (hc : Bounded C) {d : ℕ} (hod : Odd d)
    (j : ℕ) : ∃ m, 0 < m ∧ m.Coprime d ∧ 3^j ∣ a m := by
  have hd : 0 < d := by obtain ⟨t,ht⟩ := hod; omega
  have h2 := Nat.coprime_two_left.mpr hod
  induction j with
  | zero => exact ⟨1,by decide,Nat.coprime_one_left _,by simp⟩
  | succ j ih =>
    obtain ⟨m,hm,hcop,ha⟩ := ih
    obtain ⟨r,hrm,hrd⟩ := Nat.chineseRemainder hcop 1 2
    have hr : r.Coprime (m*d) := Nat.Coprime.mul_right
      (by rw [Nat.coprime_iff_gcd_eq_one,hrm.gcd_eq]; simp)
      (by rw [Nat.coprime_iff_gcd_eq_one,hrd.gcd_eq]; exact h2)
    obtain ⟨p,hp,hpr,hrp,hs⟩ := plateau hc (by positivity : m*d ≠ 0) hr 2 2
    have hx : m ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
      ((hrp.of_dvd (dvd_mul_right m d)).trans hrm).symm
    have hz : (p-1).Coprime d := by
      have ht := ((hrp.of_dvd (dvd_mul_left d m)).trans hrd).sub_right
        (by omega : 1 ≤ p) (by decide : 1 ≤ 2)
      rw [Nat.coprime_iff_gcd_eq_one,ht.gcd_eq]
      simp
    have hmd : 0 < m*d := Nat.mul_pos hm hd
    exact ⟨2*(p-1),by omega,h2.mul_left hz,raise_power hpr hp (by decide : 3 ∣ a 2)
      (hs (p-1) (by omega) (by omega)) ha hx⟩

/-- The ratio on doubled indices has no uniform upper bound. -/
theorem unbounded_doubling (C : ℕ) : ∃ n, C * a n < a (2*n) := by
  by_contra! hc
  obtain ⟨d,hd,hod,hda⟩ := odd_power hc C
  obtain ⟨m,hm,hcop,hma⟩ := avoiding_power hc hod C
  obtain ⟨s,hs⟩ := hod
  have hi : 2*(s+1) ≡ 1 [MOD d] := by
    rw [show 2*(s+1) = 1+d by omega]
    exact Nat.add_mod_right _ _
  obtain ⟨r,hrm,hrd⟩ := Nat.chineseRemainder hcop 1 (s+1)
  have hr : r.Coprime (m*d) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one,hrm.gcd_eq]
      simp
    · rw [Nat.coprime_iff_gcd_eq_one,hrd.gcd_eq]
      have h : (2*(s+1)).Coprime d := by rw [Nat.coprime_iff_gcd_eq_one,hi.gcd_eq]; simp
      exact h.of_dvd_left (dvd_mul_left ..)
  have hmd := Nat.mul_pos hm hd
  obtain ⟨p,hp,hpr,hrp,hEq⟩ := plateau hc hmd.ne' hr 2 2
  have hx : m ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
    ((hrp.of_dvd (dvd_mul_right m d)).trans hrm).symm
  have hy : d ∣ 2*p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*p)).mp
    ((((hrp.of_dvd (dvd_mul_left d m)).trans hrd).mul_left 2).trans hi).symm
  have hu : 3^C ∣ a (2*(p-1)) := hma.trans (term_dvd (hx.trans (dvd_mul_left ..)))
  have hv : 3^C ∣ a (2*p-1) := hda.trans (term_dvd hy)
  have hl := increasing (show 2*(p-1) < 2*p-1 by omega)
  have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hv hu)
  have htop := increasing (show 2*p-1 < 2*p by omega)
  have heq := mul_Q 2 (p-1)
  rw [hEq (p-1) (by omega) (by omega)] at heq
  have hpow := (Nat.lt_two_pow_self (n:=C)).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) C)
  have hrq : Q 2 p ≤ C := Nat.div_le_of_le_mul (by rw [mul_comm (a p) C]; exact hc p)
  have hsum := mul_Q 2 p
  rw [OMA.A211384.prime_increment p hp hpr,Nat.mul_add,Nat.mul_one,heq] at hsum
  omega

theorem frequently_large (C N : ℕ) : ∃ n > N, C * a n < a (2*n) := by
  obtain ⟨n,hn⟩ := unbounded_doubling (C+a (2*N))
  have hn0 : 0 < n := by
    by_contra! h
    rw [show n=0 by omega,show 2*0=0 by decide,show a 0=0 by decide] at hn
    omega
  refine ⟨n,?_,(Nat.mul_le_mul_right (a n) (Nat.le_add_right C _)).trans_lt hn⟩
  by_contra! hl
  have := increasing.monotone (Nat.mul_le_mul_left 2 hl)
  have := Nat.le_mul_of_pos_right (C+a (2*N)) (pos n hn0)
  omega

end Doubling
