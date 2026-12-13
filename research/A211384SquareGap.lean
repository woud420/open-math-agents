import A211384Descent
import A211384Quarter
import A211384Powers

/-!
# Removing the unit hypothesis at a prime square

At p² the gap g is at most X = a(p). If the value is a prime power,
the gap and the value are powers of the same base and g divides X.
Then a(p²)=g X^m and a(p²−1)=g(X^m−1). Every earlier modulus that
admits an order for X is coprime to g. Its order therefore divides m
regardless of whether the gap was one.
-/

namespace A211384SquareGap
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Quarter

set_option maxHeartbeats 1200000

theorem shape {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : IsPrimePow (a (p^2))) :
    ∃ g m : ℕ, g ∣ a p ∧ 0 < m ∧ a (p^2) = g * (a p)^m ∧
      a (p^2) = a (p^2-1)+g := by
  obtain ⟨r,s,hr,hs,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp (show a p ∣ r^s by
    rw [he]; exact term_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have ht0 : 0 < t := by
    have : p ≤ a p := increasing.id_le p
    by_contra! h
    rw [show t=0 by omega,pow_zero] at ht
    omega
  have hlt := increasing (show p < p^2 by nlinarith)
  rw [ht,← he] at hlt
  have hts := (Nat.pow_lt_pow_iff_right hr.one_lt).mp hlt
  let g := a (p^2)-a (p^2-1)
  have h₀ : 3 ≤ p^2 := by nlinarith
  have hl := increasing (show p^2-1 < p^2 by omega)
  have hg : 0 < g := by unfold g; omega
  have hg' : g ≤ r^t := by
    have h := step_bound _ h₀
    rw [show modulus (p^2) = a p by simpa [modulus] using prime_power_lcm (k:=1) hp,ht] at h
    unfold g
    omega
  have hd : r^t-1 ∣ a (p^2-1) := by
    rw [← ht,OMA.A211384.prime_increment p hp3 hp,Nat.add_sub_cancel]
    exact term_dvd (by simpa using Nat.sub_dvd_pow_sub_pow p 1 2)
  have hgap : a (p^2) = a (p^2-1)+g := by unfold g; omega
  have hgpow : ∃ k, k ≤ t ∧ g = r^k := by
    by_cases h : g = r^t
    · exact ⟨t,le_rfl,h⟩
    have hx : g < r^t := by omega
    let k := s%t
    have hk : k < t := Nat.mod_lt _ ht0
    have h₃ : r^k < r^t := Nat.pow_lt_pow_right hr.one_lt hk
    have h₄ : 1 ≤ r^k := Nat.one_le_pow _ _ hr.pos
    have h₅ : r^k ≤ r^s := Nat.pow_le_pow_right hr.pos (Nat.mod_le ..)
    have hm : r^t-1 ∣ r^s-r^k := by
      have h := Nat.pow_sub_one_dvd_pow_sub_one r (dvd_mul_right t (s/t))
      have hpow : r^s = r^(t*(s/t))*r^k := by rw [← pow_add,Nat.div_add_mod]
      rw [hpow]
      simpa [Nat.sub_mul] using dvd_mul_of_dvd_left h (r^k)
    have hn : g ≡ r^k [MOD r^t-1] :=
      ((Nat.modEq_iff_dvd' (show g ≤ r^s by omega)).mpr
        (by rwa [show r^s-g = a (p^2-1) by omega] : r^t-1 ∣ r^s-g)).trans
        ((Nat.modEq_iff_dvd' h₅).mpr hm).symm
    refine ⟨k,hk.le,?_⟩
    rcases le_total g (r^k) with h|h
    · by_contra heq
      have := Nat.le_of_dvd (by omega : 0 < r^k-g) ((Nat.modEq_iff_dvd' h).mp hn)
      omega
    · by_contra heq
      have := Nat.le_of_dvd (by omega : 0 < g-r^k) ((Nat.modEq_iff_dvd' h).mp hn.symm)
      omega
  obtain ⟨k,hk,hgk⟩ := hgpow
  have hcop : Nat.Coprime (r^t-1) g := by
    rw [hgk]
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have hh := Nat.dvd_sub (dvd_pow_self r ht0.ne') h
    rw [show r^t-(r^t-1)=1 by have := Nat.one_le_pow t r hr.pos; omega] at hh
    exact hr.not_dvd_one hh
  have hmul : a (p^2) = g * r^(s-k) := by rw [hgk,← pow_add,Nat.add_sub_of_le (by omega),he]
  have hmod : r^t-1 ∣ r^(s-k)-1 := by
    apply hcop.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,← hmul,show a (p^2)-g=a (p^2-1) by omega]
    exact hd
  have h := Nat.gcd_eq_left_iff_dvd.mpr hmod
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
  have h₁ := Nat.one_le_pow t r hr.pos
  have h₂ := Nat.one_le_pow (t.gcd (s-k)) r hr.pos
  obtain ⟨m,hm⟩ := Nat.gcd_eq_left_iff_dvd.mp
    ((Nat.pow_right_injective hr.two_le) (show r^(t.gcd (s-k))=r^t by omega))
  refine ⟨g,m,by rw [ht,hgk]; exact pow_dvd_pow _ hk,?_,?_,hgap⟩
  · by_contra! h0
    rw [show m=0 by omega,mul_zero] at hm
    omega
  · rw [ht,← pow_mul,← hm,← hmul]

theorem order {x g m n b d : ℕ} (hd : d ∣ n-1) (hb : b ∣ a d)
    (hg : g ∣ x) (he : a n = g*x^m) (hu : a n = a (n-1)+g)
    (hunit : IsUnit (x:ZMod b)) : orderOf (x:ZMod b) ∣ m := by
  have h : (a (n-1):ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (hb.trans (term_dvd hd))
  have hgu : IsUnit (g:ZMod b) := isUnit_of_dvd_unit (map_dvd (Nat.castRingHom (ZMod b)) hg) hunit
  rw [orderOf_dvd_iff_pow_eq_one]
  apply hgu.mul_left_cancel
  rw [mul_one,← Nat.cast_pow,← Nat.cast_mul,← he,hu,Nat.cast_add,h,zero_add]

theorem growth_bound {x m n : ℕ} (hx : 1 < x) (he : x^m ≤ a n) :
    (396*m*Nat.log2 x-14000)^4 ≤ n^5 := by
  have hu := (A211384Quarter.growth n).2
  have hx' := Real.log_le_log (by positivity : (0:ℝ) < (x:ℝ)^m)
    (by exact_mod_cast he : (x:ℝ)^m ≤ a n)
  rw [Real.log_pow] at hx'
  have hu := hx'.trans hu
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log2 x))
    (by exact_mod_cast Nat.log2_self_le (by omega : x ≠ 0) :
      (2:ℝ)^(Nat.log2 x) ≤ (x:ℝ))
  rw [Real.log_pow] at hlog
  have hh := (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (Nat.log2 x))).trans hlog
  by_cases h : 14000 ≤ 396*m*Nat.log2 x
  · have h' : (14000:ℝ) ≤ 396*(m:ℝ)*(Nat.log2 x:ℝ) := by exact_mod_cast h
    suffices (396*(m:ℝ)*(Nat.log2 x:ℝ)-14000)^4 ≤ (n:ℝ)^5 by
      have hz : ((396*m*Nat.log2 x-14000:ℕ):ℝ) = 396*(m:ℝ)*(Nat.log2 x:ℝ)-14000 := by
        rw [Nat.cast_sub h]; push_cast; rfl
      rw [← hz] at this
      exact_mod_cast this
    rw [← w4]
    apply pow_le_pow_left₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) (Nat.log2 x))]
  · rw [Nat.sub_eq_zero_of_le (by omega : 396*m*Nat.log2 x ≤ 14000)]
    simp

end A211384SquareGap
