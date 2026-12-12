import A211384Powers

/-!
# Prime divisors of exact order in A211384

The cyclotomic estimate here is elementary for bases at least three.
We keep the proof of the divisibility part independent of this lower
bound to make the case of base two accessible separately.
-/

namespace A211384Primitive
open Polynomial Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

noncomputable def Φ (r s : ℕ) : ℕ :=
  ((cyclotomic s ℤ).eval (r:ℤ)).natAbs

private theorem sub {r : ℕ} (hr : 1 < r) (d : ℕ) :
    ((r:ℤ)^d - 1).natAbs = r^d-1 := by
  have h : ((r:ℤ)^d - 1) = ((r^d - 1 : ℕ):ℤ) := by
    rw [Int.natCast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_pow,Nat.cast_one]
  rw [h,Int.natAbs_natCast]

theorem cyclotomic_dvd {r s d : ℕ} (hr : 1 < r) (hd : d ∣ s) (hd' : d < s) :
    (r^d - 1) * Φ r s ∣ r^s - 1 := by
  have h := eval_dvd (x:=(r:ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hd,hd'⟩))
  rw [← Int.natAbs_dvd_natAbs,eval_mul,eval_sub,eval_pow,eval_X,eval_one,
    eval_sub,eval_pow,eval_X,eval_one,Int.natAbs_mul,sub hr,sub hr] at h
  exact h

theorem divides {r s : ℕ} (hr : 1 < r) (hs : 1 < s) : Φ r s ∣ r^s-1 :=
  (dvd_mul_left ..).trans (cyclotomic_dvd hr (one_dvd _) hs)

private theorem geom {x m l : ℕ} (hx : 1 < x) (hl : l ∣ x-1)
    (hd : (x-1)*l ∣ x^m - 1) : l ∣ m := by
  have h : l ∣ ∑ i ∈ range m, x^i := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < x-1 by omega)
    rwa [mul_comm (x-1) (∑ i ∈ range m, x^i),geom_sum_mul_of_one_le hx.le]
  have he : 1 ≡ x [MOD l] := (Nat.modEq_iff_dvd' hx.le).mpr hl
  have hsum : ∑ i ∈ range m, (1:ℕ)^i ≡ ∑ i ∈ range m, x^i [MOD l] :=
    Nat.ModEq.sum (fun i _ => he.pow i)
  simp only [one_pow,sum_const,card_range,smul_eq_mul,mul_one] at hsum
  exact (hsum.dvd_iff dvd_rfl).mpr h

private theorem order {r s l : ℕ} (hr : 1 < r) (hs : 1 < s)
    (hl : l.Prime) (hd : l ∣ Φ r s) :
    0 < orderOf (r : ZMod l) ∧ orderOf (r : ZMod l) ∣ s ∧ orderOf (r : ZMod l) ∣ l-1 := by
  have h1 := one_lt_pow₀ hr (show s ≠ 0 by omega)
  have hm : 1 ≡ r^s [MOD l] := (Nat.modEq_iff_dvd' h1.le).mpr (hd.trans (divides hr hs))
  have h : (r : ZMod l)^s = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm
  have ho := orderOf_dvd_iff_pow_eq_one.mpr h
  have h0 : (r:ZMod l) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : s ≠ 0)] at h
    have : Fact l.Prime := ⟨hl⟩
    exact zero_ne_one h
  have : Fact l.Prime := ⟨hl⟩
  exact ⟨Nat.pos_of_dvd_of_pos ho (by omega),ho,ZMod.orderOf_dvd_card_sub_one h0⟩

private theorem multiplier {r s l m d : ℕ} (hr : 1 < r) (hs : 1 < s)
    (hl : l.Prime) (hd : l ∣ Φ r s) (hm : m.Prime)
    (he : d*m=s) (ho : orderOf (r:ZMod l) ∣ d) :
    m=l ∧ l ∣ r^d-1 := by
  have d0 := Nat.pos_of_mul_pos_right (show 0 < d*m by omega)
  have hdm : d < s := he ▸ (show d < d*m by simpa using Nat.mul_lt_mul_of_pos_left hm.one_lt d0)
  have h1 := one_lt_pow₀ hr d0.ne'
  have hl' : l ∣ r^d-1 := by
    apply (Nat.modEq_iff_dvd' h1.le).mp
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,orderOf_dvd_iff_pow_eq_one.mp ho]
  have h := (Nat.mul_dvd_mul_left _ hd).trans (cyclotomic_dvd hr ⟨m, he.symm⟩ hdm)
  rw [← he,pow_mul] at h
  exact ⟨((Nat.prime_dvd_prime_iff_eq hl hm).mp (geom h1 hl' h)).symm,hl'⟩

private theorem exceptional {r s l : ℕ} (hr : 1 < r) (hs : 1 < s)
    (hl : l.Prime) (hd : l ∣ Φ r s) (ho : orderOf (r:ZMod l) ≠ s) :
    l ∣ s ∧ (∀ p : ℕ, p.Prime → p ∣ s → p ≤ l) ∧ l ∣ r^(s/l)-1 := by
  let d := orderOf (r:ZMod l)
  obtain ⟨h0,hds,hdl⟩ := order hr hs hl hd
  obtain ⟨k,hk⟩ := hds
  have hkp (p : ℕ) (hp : p.Prime) (hpk : p ∣ k) :
      p = l ∧ l ∣ r^(d*(k/p))-1 := by
    apply multiplier hr hs hl hd hp _ (dvd_mul_right ..)
    rw [mul_assoc,Nat.div_mul_cancel hpk]
    exact hk.symm
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by
    rintro rfl; simp at hk; exact ho hk.symm)
  have hlk := (hkp p hp hpk).1 ▸ hpk
  have hld : l ∣ s := hk.symm ▸ (hlk.trans (dvd_mul_left ..))
  refine ⟨hld,?_,?_⟩
  · intro t ht hts
    rw [hk] at hts
    rcases ht.dvd_mul.mp hts with h|h
    · have := hl.two_le
      have := Nat.le_of_dvd (show 0 < l-1 by omega) (h.trans hdl)
      omega
    exact (hkp t ht h).1.le
  · have he : (d*(k/l))*l=s := by rw [mul_assoc,Nat.div_mul_cancel hlk]; exact hk.symm
    have hdiv : s/l=d*(k/l) := by rw [← he,Nat.mul_div_cancel _ hl.pos]
    rw [hdiv]
    exact (hkp l hl hlk).2

private theorem simple_odd {r s l : ℕ} (hr : 1 < r) (hs : 1 < s)
    (hl : l.Prime) (ho : Odd l) (hd : l ∣ s) (he : l ∣ r^(s/l)-1) : ¬ l^2 ∣ Φ r s := by
  intro h
  let d := s/l
  have h1 : d < s := Nat.div_lt_self (by omega) hl.one_lt
  have h2 : d*l=s := Nat.div_mul_cancel hd
  have h0 : 0 < d := Nat.pos_of_mul_pos_right (show 0 < d*l by omega)
  have h3 := one_lt_pow₀ hr h0.ne'
  have h4 := one_lt_pow₀ hr (show s ≠ 0 by omega)
  have h5 : ¬l ∣ r^d := by
    intro h6
    have hh := Nat.dvd_sub h6 he
    change l ∣ r^d-(r^d-1) at hh
    rw [show r^d-(r^d-1)=1 by omega] at hh
    exact hl.not_dvd_one hh
  have : Fact l.Prime := ⟨hl⟩
  have hv := padicValNat.pow_sub_pow ho h3 he h5 hl.ne_zero
  rw [one_pow,← pow_mul,h2,padicValNat.self hl.one_lt] at hv
  have h7 := (Nat.mul_dvd_mul_left _ h).trans (cyclotomic_dvd hr ⟨l,h2.symm⟩ h1)
  let j := padicValNat l (r^d-1)
  have h8 : l^j ∣ r^d-1 := (padicValNat_dvd_iff_le (by omega : r^d-1 ≠ 0)).mpr le_rfl
  have h9 := (mul_dvd_mul h8 dvd_rfl).trans h7
  rw [← pow_add,padicValNat_dvd_iff_le (by omega : r^s-1 ≠ 0),hv] at h9
  unfold j at h9
  omega

private theorem simple_two {r s : ℕ} (hr : 1 < r) (hs : 2 < s)
    (hd : 2 ∣ s) (he : 2 ∣ r^(s/2)-1) : ¬ 2^2 ∣ Φ r s := by
  intro h
  have h1 : 1 < s/2 := by omega
  have h2 := (Nat.mul_dvd_mul_left _ h).trans
    (cyclotomic_dvd hr (Nat.div_dvd_of_dvd hd) (by omega : s/2<s))
  rw [show s = s/2*2 by omega] at h2
  rw [show s/2*2/2=s/2 by omega, pow_mul,show (r^(s/2))^2-1 =
    ((r^(s/2))+1)*((r^(s/2))-1) by simpa using Nat.pow_two_sub_pow_two (r^(s/2)) 1] at h2
  have h3 := one_lt_pow₀ hr (show s/2 ≠ 0 by omega)
  rw [mul_comm (r^(s/2)+1)] at h2
  have h4 := Nat.dvd_of_mul_dvd_mul_left (show 0 < r^(s/2)-1 by omega) h2
  have heven : 2 ∣ s/2 := by
    by_contra hodd
    have h5 : 2 ∣ r^2-1 := by
      have h6 : ¬ 2 ∣ r := by
        intro hd'
        have := hd'.trans (dvd_pow_self r (show s/2 ≠ 0 by omega))
        omega
      exact (by decide : 2 ∣ 8).trans
        (Nat.eight_dvd_sq_sub_one_of_odd (Nat.odd_iff.mpr (by omega)))
    have h7 := (Nat.mul_dvd_mul_left _ h).trans (cyclotomic_dvd hr hd hs)
    rw [show s=2*(s/2) by omega,pow_mul] at h7
    exact hodd (geom (one_lt_pow₀ hr (by decide)) h5
      ((Nat.mul_dvd_mul_left _ (show 2 ∣ 2^2 by decide)).trans h7))
  have hodd : Odd (r^(s/2/2)) := Nat.odd_iff.mpr (by
    have hh : ¬ 2 ∣ r := fun h => by
      have := h.trans (dvd_pow_self r (show s/2 ≠ 0 by omega))
      omega
    exact Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega : r%2=1)).pow))
  have h5 := Nat.eight_dvd_sq_sub_one_of_odd hodd
  rw [← pow_mul,show s/2/2*2 = s/2 by omega] at h5
  norm_num at h4
  omega

theorem primitive_of_bound {r s : ℕ} (hr : 1 < r) (hs : 2 < s)
    (hb : ∀ l : ℕ, l.Prime → l ∣ s → l < Φ r s) :
    ∃ l : ℕ, l.Prime ∧ l ∣ Φ r s ∧ orderOf (r:ZMod l) = s ∧ s ∣ l-1 := by
  by_contra! h
  have hex (l : ℕ) (hl : l.Prime) (hd : l ∣ Φ r s) :=
    exceptional hr (by omega : 1 < s) hl hd (by
      intro he
      have hle := (order hr (by omega : 1 < s) hl hd).2.2
      rw [he] at hle
      exact h l hl hd he hle)
  obtain ⟨t,ht,hts⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  have ht' := hb t ht hts
  have ht2 := ht.two_le
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd (show Φ r s ≠ 1 by omega)
  obtain ⟨hls,hle,he⟩ := hex l hl hld
  have hnl : ¬ l^2 ∣ Φ r s := by
    by_cases h2 : l = 2
    · subst l; exact simple_two hr hs hls he
    exact simple_odd hr (by omega) hl (hl.odd_of_ne_two h2) hls he
  obtain ⟨w,hw⟩ := hld
  have hw1 : w ≠ 1 := by
    intro h1
    rw [h1,mul_one] at hw
    exact (hb l hl hls).ne hw.symm
  obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd hw1
  have hp' : p ∣ Φ r s := by rw [hw]; exact hpw.trans (dvd_mul_left ..)
  obtain ⟨hps,hpe,_⟩ := hex p hp hp'
  have hpl := le_antisymm (hle p hp hps) (hpe l hl hls)
  subst p
  apply hnl
  rw [hw,sq]
  exact Nat.mul_dvd_mul_left _ hpw

theorem primitive {r s : ℕ} (hr : 3 ≤ r) (hs : 2 < s) :
    ∃ l : ℕ, l.Prime ∧ l ∣ r^s-1 ∧ orderOf (r:ZMod l) = s ∧ s ∣ l-1 := by
  have hr1 : 1 < r := by omega
  have hs1 : 1 < s := by omega
  obtain ⟨l,hl,hd,ho,he⟩ := primitive_of_bound hr1 hs (by
    intro p hp hps
    have ht := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < s))
      (Nat.totient_dvd_of_dvd hps)
    rw [Nat.totient_prime hp] at ht
    have h2 : p-1 < 2^(p-1) := Nat.lt_two_pow_self
    calc
      p ≤ 2^(p-1) := by omega
      _ ≤ 2^s.totient := Nat.pow_le_pow_right (by decide) ht
      _ ≤ (r-1)^s.totient := Nat.pow_le_pow_left (by omega) _
      _ < Φ r s := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hs1 hr1.ne')
  exact ⟨l,hl,hd.trans (divides hr1 hs1),ho,he⟩

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private noncomputable def f (r n : ℕ) : ℚ := (Φ r n : ℚ) / r^n.totient
private def g (r n : ℕ) : ℚ := ((r:ℚ)^n-1) / r^n

private theorem Φ_prod {r n : ℕ} (hr : 1 < r) (hn : 0 < n) :
    (∏ i ∈ n.divisors, Φ r i) = r^n-1 := by
  have he (i : ℕ) : (Φ r i:ℤ) = eval (r:ℤ) (cyclotomic i ℤ) := by
    unfold Φ
    rw [Int.natAbs_of_nonneg (cyclotomic_nonneg i
      (by exact_mod_cast hr.le : (1:ℤ) ≤ (r:ℤ)))]
  rw [← Nat.cast_inj (R:=ℤ),Nat.cast_prod,Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
    Nat.cast_pow,Nat.cast_one]
  simp_rw [he]
  rw [← eval_prod,prod_cyclotomic_eq_X_pow_sub_one hn,eval_sub,eval_pow,eval_X,eval_one]

private theorem g_bounds {r n : ℕ} (hr : 1 < r) (hn : 0 < n) :
    0 < g r n ∧ g r n ≤ 1 := by
  have hr' : (1:ℚ) < r := by exact_mod_cast hr
  have he := one_lt_pow₀ hr' hn.ne'
  unfold g
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith

private theorem f_prod {r n : ℕ} (hr : 1 < r) (hn : 0 < n) :
    (∏ i ∈ n.divisors, g r i ^ μ (n/i)) = f r n := by
  have hf (i : ℕ) (_hi : 0 < i) : f r i ≠ 0 := by
    have he : 0 < (Φ r i:ℤ) := by
      unfold Φ
      have hp := cyclotomic_pos' i (by exact_mod_cast hr : (1:ℤ) < r)
      rw [Int.natAbs_of_nonneg hp.le]
      exact hp
    have hp : 0 < Φ r i := by exact_mod_cast he
    unfold f
    positivity
  rw [← Nat.prod_divisorsAntidiagonal' (fun i j => g r j ^ μ i)]
  apply (prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf
    (fun i hi => (g_bounds hr hi).1.ne')).mp _ n hn
  intro i hi
  unfold f g
  rw [prod_div_distrib,← Nat.cast_prod,Φ_prod hr hi,
    Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),Nat.cast_pow,Nat.cast_one,
    prod_pow_eq_pow_sum,Nat.sum_totient]

private theorem prod_lower (n : ℕ) (hn : 0 < n) :
    (1:ℚ)/4 + 1/(2*2^n) ≤ ∏ i ∈ Icc 1 n, g 2 i := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [g]
  | succ n hn ih =>
    have h2 : (2:ℚ) ≤ 2^n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hn
    rw [prod_Icc_succ_top (by omega : 1 ≤ n+1)]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih
      (g_bounds (by decide : 1 < 2) (by omega : 0 < n+1)).1.le)
    unfold g
    rw [Nat.cast_ofNat,pow_succ]
    field_simp
    nlinarith

theorem lower {r s : ℕ} (hr : 1 < r) (hs : 0 < s) :
    r^s.totient < 4 * Φ r s := by
  have hsub : s.divisors ⊆ Icc 1 s := fun i hi =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,Nat.divisor_le hi⟩
  have h (i : ℕ) (hi : i ∈ Icc 1 s) : 0 < g r i ∧ g r i ≤ 1 :=
    g_bounds hr (mem_Icc.mp hi).1
  have h1 : (1:ℚ)/4 < f r s := by
    calc
      _ < 1/4 + 1/(2*2^s) := by exact lt_add_of_pos_right _ (by positivity)
      _ ≤ ∏ i ∈ Icc 1 s, g 2 i := prod_lower s hs
      _ ≤ ∏ i ∈ Icc 1 s, g r i := by
        apply prod_le_prod (fun i hi => (g_bounds (by decide : 1 < 2) (mem_Icc.mp hi).1).1.le)
        intro i _
        unfold g
        have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
        rw [Nat.cast_ofNat,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) hr' i]
      _ ≤ ∏ i ∈ s.divisors, g r i := prod_le_prod_of_subset_of_le_one hsub
        (fun i hi => (h i hi).1.le) (fun i hi _ => (h i hi).2)
      _ ≤ ∏ i ∈ s.divisors, g r i ^ μ (s/i) := by
        apply prod_le_prod (fun i hi => (h i (hsub hi)).1.le)
        intro i hi
        obtain ⟨hp,hle⟩ := h i (hsub hi)
        rcases moebius_eq_or (s/i) with he | he | he
        · rw [he,zpow_zero]; exact hle
        · rw [he,zpow_one]
        · rw [he,zpow_neg_one]; exact hle.trans ((one_le_inv₀ hp).mpr hle)
      _ = f r s := f_prod hr hs
  unfold f at h1
  rw [div_lt_div_iff₀ (by norm_num) (by positivity), one_mul,mul_comm (Φ r s : ℚ)] at h1
  exact_mod_cast h1

theorem two_lower {n : ℕ} (hn : 0 < n) : 2^n.totient < 4 * Φ 2 n :=
  lower (by decide) hn

theorem totient_bound (n : ℕ) :
    n ≤ 2*n.totient^2 ∧ (¬ 2 ∣ n → n ≤ n.totient^2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_pow]
      have h0 := Nat.one_le_pow k p hp.pos
      have h1 : p^k ≤ (p^k)^2 := by nlinarith
      by_cases he : p = 2
      · subst p
        norm_num
        omega
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      have h2 : p ≤ (p-1)^2 := by
        have h4 : p-1+1=p := by omega
        nlinarith [show 2 ≤ p-1 by omega]
      have hmul := Nat.mul_le_mul h1 h2
      exact ⟨by omega, fun _ => hmul⟩
  | coprime a b _ _ h ha hb =>
    rw [Nat.totient_mul h,mul_pow]
    have h1 : ¬ 2 ∣ a ∨ ¬ 2 ∣ b := by
      by_contra! hh
      have h2 := Nat.dvd_gcd hh.1 hh.2
      rw [h.gcd_eq_one] at h2
      contradiction
    constructor
    · rcases h1 with h1|h1
      · have hh := Nat.mul_le_mul (ha.2 h1) hb.1
        rwa [mul_left_comm] at hh
      · have hh := Nat.mul_le_mul ha.1 (hb.2 h1)
        rwa [mul_assoc] at hh
    · intro hj
      exact Nat.mul_le_mul (ha.2 (fun h => hj (dvd_mul_of_dvd_left h _)))
        (hb.2 (fun h => hj (dvd_mul_of_dvd_right h _)))

private theorem small_totient {n : ℕ} (hn : 2 < n) (he : n ≠ 6) (ht : n.totient ≤ 4) :
    n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  have hmax : n ≤ 32 := (totient_bound n).1.trans (by nlinarith)
  have h : ∀ i : Fin 33, 2 < i.val → i.val ≠ 6 → i.val.totient ≤ 4 →
      i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 8 ∨ i.val = 10 ∨ i.val = 12 := by
    decide +kernel
  exact h ⟨n,by omega⟩ hn he ht

private theorem pow_bound {t : ℕ} (ht : 5 ≤ t) : 4 * (t+1) ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

private theorem from_table {s l : ℕ} (hs : 0 < s) (hl : l.Prime) (hd : l ∣ 2^s-1)
    (he : s ∣ l-1) (h : ∀ d : Fin s, 0 < d.val → ¬ l ∣ 2^d.val-1) :
    ∃ l : ℕ, l.Prime ∧ l ∣ 2^s-1 ∧ orderOf ((2:ℕ):ZMod l) = s ∧ s ∣ l-1 := by
  refine ⟨l,hl,hd,(orderOf_eq_iff hs).mpr ⟨?_,?_⟩,he⟩
  · have hm := (Nat.modEq_iff_dvd' (Nat.one_le_pow s 2 (by decide))).mpr hd
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm
  intro m hm hm' hx
  apply h ⟨m,hm⟩ hm'
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow m 2 (by decide))).mp
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,hx]

theorem primitive_two {s : ℕ} (hs : 2 < s) (he : s ≠ 6) :
    ∃ l : ℕ, l.Prime ∧ l ∣ 2^s-1 ∧ orderOf ((2:ℕ):ZMod l) = s ∧ s ∣ l-1 := by
  by_cases h : s.totient ≤ 4
  · rcases small_totient hs he h with rfl|rfl|rfl|rfl|rfl|rfl
    · apply from_table (l:=7) <;> decide
    · apply from_table (l:=5) <;> decide
    · apply from_table (l:=31) <;> decide
    · apply from_table (l:=17) <;> decide
    · apply from_table (l:=11) <;> decide
    · apply from_table (l:=13) <;> decide
  obtain ⟨l,hl,hd,ho,hls⟩ := primitive_of_bound (show 1 < 2 by decide) hs (by
    intro p hp hps
    have ht := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < s))
      (Nat.totient_dvd_of_dvd hps)
    rw [Nat.totient_prime hp] at ht
    have h₁ := two_lower (by omega : 0 < s)
    have h₂ := pow_bound (by omega : 5 ≤ s.totient)
    omega)
  exact ⟨l,hl,hd.trans (divides (by decide) (by omega)),ho,hls⟩

theorem primitive_all {r s : ℕ} (hr : 1 < r) (hs : 2 < s) (he : r = 2 → s ≠ 6) :
    ∃ l : ℕ, l.Prime ∧ l ∣ r^s-1 ∧ orderOf (r:ZMod l) = s ∧ s ∣ l-1 := by
  rcases eq_or_ne r 2 with hr'|hr'
  · subst r; exact primitive_two hs (he rfl)
  exact primitive (by omega) hs

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

/-- A prime divisor supplied by each admissible divisor of the exponent. -/
theorem predecessor {n r s d : ℕ} (hr : 1 < r) (hn : a n = r^s)
    (hu : a n = a (n-1)+1) (hd : d ∣ s) (hd2 : 2 < d) (he : r = 2 → d ≠ 6) :
    ∃ l : ℕ, l.Prime ∧ l ∣ a (n-1) ∧ orderOf (r:ZMod l) = d ∧ d ∣ l-1 ∧
      ∀ t : ℕ, l ∣ r^t-1 ↔ d ∣ t := by
  obtain ⟨l,hl,hdl,ho,hdl'⟩ := primitive_all hr hd2 he
  have h₁ : a (n-1) = r^s-1 := by omega
  refine ⟨l,hl,h₁.symm ▸ hdl.trans (Nat.pow_sub_one_dvd_pow_sub_one r hd),ho,hdl',?_⟩
  intro t
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow t r (by omega)),← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one,Nat.cast_pow,eq_comm,← orderOf_dvd_iff_pow_eq_one,ho]

/-- The prime of full order is missing simultaneously from the
predecessors of every smaller unit step whose term divides a(n). -/
theorem fresh {n r s : ℕ} (hr : r.Prime) (hs : 2 < s) (he : r = 2 → s ≠ 6)
    (hn : a n = r^s) (hu : a n = a (n-1)+1) :
    ∃ l : ℕ, l.Prime ∧ l ∣ a (n-1) ∧ orderOf (r:ZMod l) = s ∧ s ∣ l-1 ∧
      ∀ i : ℕ, 1 < i → i < n → a i ∣ a n → a i = a (i-1)+1 → ¬ l ∣ a (i-1) := by
  obtain ⟨l,hl,hd,ho,hls,h⟩ := predecessor hr.one_lt hn hu dvd_rfl hs he
  refine ⟨l,hl,hd,ho,hls,?_⟩
  intro i hi hi' ha hu' hbad
  rw [hn] at ha
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp ha
  have hi₁ : i ≤ a i := A211384Prefix.increasing.id_le i
  have ht0 : 0 < t := by
    by_contra! h0
    rw [show t=0 by omega,pow_zero] at ht
    omega
  have hs' := (Nat.pow_lt_pow_iff_right hr.one_lt).mp
    (show r^t < r^s by rw [← ht,← hn]; exact A211384Prefix.increasing hi')
  rw [show a (i-1) = r^t-1 by omega] at hbad
  exact hs'.not_ge (Nat.le_of_dvd ht0 ((h t).mp hbad))

theorem all_prime_predecessors {n p q : ℕ} (hn : IsPrimePow (a n))
    (hu : a n = a (n-1)+1) (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqn : q < n) (hpd : p ∣ n) (hqd : q ∣ n) :
    ∃ r s l : ℕ, r.Prime ∧ a n = r^s ∧ 2 < s ∧ l.Prime ∧ l ∣ a (n-1) ∧
      orderOf (r:ZMod l) = s ∧ s ∣ l-1 ∧
      ∀ i : ℕ, i.Prime → 3 ≤ i → i < n → i ∣ n → ¬ l ∣ a (i-1) := by
  have hq' := A211384Powers.unique hn hp hq hp3 hpq hpd hqd
  obtain ⟨r,s,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp (show a p ∣ r^s by rw [he]; exact term_dvd hpd)
  obtain ⟨u,_,hu'⟩ := (Nat.dvd_prime_pow hr).mp (show a q ∣ r^s by rw [he]; exact term_dvd hqd)
  have ht0 : 0 < t := by
    have : p ≤ a p := A211384Prefix.increasing.id_le p
    by_contra! hl
    rw [show t=0 by omega,pow_zero] at ht
    omega
  have htu := (Nat.pow_lt_pow_iff_right hr.one_lt).mp
    (show r^t < r^u by rw [← ht,← hu']; exact A211384Prefix.increasing hpq)
  have hus := (Nat.pow_lt_pow_iff_right hr.one_lt).mp
    (show r^u < r^s by rw [← hu',he]; exact A211384Prefix.increasing hqn)
  have hne : r = 2 → s ≠ 6 := by
    intro h₁ h₂
    have : n ≤ a n := A211384Prefix.increasing.id_le n
    rw [h₁,h₂] at he
    norm_num at he
    omega
  obtain ⟨l,hl,hd,ho,hls,h⟩ := fresh hr (by omega) hne he.symm hu
  exact ⟨r,s,l,hr,he.symm,by omega,hl,hd,ho,hls,
    fun i hi hi3 hin hid => h i (by omega) hin (term_dvd hid) (OMA.A211384.prime_increment _ hi3 hi)⟩

private theorem count_factors {S T : Finset ℕ} {r : ℕ}
    (h : ∀ d ∈ S, ∃ l ∈ T, orderOf (r:ZMod l) = d) : #S ≤ #T := by
  classical
  have hsub : S ⊆ T.image (fun l => orderOf (r : ZMod l)) := by
    intro d hd
    exact mem_image.mpr (h d hd)
  exact (card_le_card hsub).trans card_image_le

theorem count {n r s : ℕ} (hr : 1 < r) (hn : a n = r^s)
    (hu : a n = a (n-1)+1) (hs : 0 < s) :
    #s.divisors ≤ #(a (n-1)).primeFactors + (if r=2 then 2 else 1) := by
  let E : Finset ℕ := if r=2 then {1,6} else {2}
  have hE : #E = (if r=2 then 2 else 1) := by
    unfold E
    split <;> decide
  have hmax : #(s.divisors \ E) ≤ #(a (n-1)).primeFactors := by
    apply count_factors (r:=r)
    intro d hd
    obtain ⟨hd,he⟩ := mem_sdiff.mp hd
    have h0 := Nat.pos_of_mem_divisors hd
    have hd' := (Nat.mem_divisors.mp hd).1
    have h1 : a (n-1) = r^s-1 := by omega
    have h2 : a (n-1) ≠ 0 := by
      rw [h1]; exact (Nat.sub_pos_of_lt (one_lt_pow₀ hr hs.ne')).ne'
    by_cases hs' : d ≤ 2
    · by_cases hr' : r = 2
      · simp [E,hr'] at he
        have hd2 : d=2 := by omega
        subst d r
        refine ⟨3,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,?_,h2⟩,?_⟩
        · rw [h1]
          exact (show 3 ∣ 2^2-1 by decide).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd')
        · rw [orderOf_eq_iff (by decide : 0 < 2)]
          constructor
          · decide
          intro m hm hm'
          rw [show m=1 by omega]
          decide
      · simp [E,hr'] at he
        have hd1 : d=1 := by omega
        subst d
        obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd (show r-1 ≠ 1 by omega)
        refine ⟨l,Nat.mem_primeFactors.mpr ⟨hl,?_,h2⟩,?_⟩
        · rw [h1]
          exact hld.trans (by simpa using Nat.pow_sub_one_dvd_pow_sub_one r (one_dvd s))
        · have hm := (Nat.modEq_iff_dvd' hr.le).mpr hld
          have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm
          rw [heq,Nat.cast_one,orderOf_one]
    obtain ⟨l,hl,hdl,ho,_⟩ := predecessor hr hn hu hd' (by omega) (by
      intro hr'
      simp [E,hr'] at he
      exact he.2)
    exact ⟨l,Nat.mem_primeFactors.mpr ⟨hl,hdl,h2⟩,ho⟩
  have h := card_le_card (subset_union_left (s₁:=s.divisors) (s₂:=E))
  rw [← card_sdiff_add_card] at h
  omega

def largest (s : ℕ) : ℕ :=
  if h : s.primeFactors.Nonempty then s.primeFactors.max' h else 1

theorem largest_spec {s : ℕ} (hs : 1 < s) :
    (largest s).Prime ∧ largest s ∣ s ∧
      ∀ l : ℕ, l.Prime → l ∣ s → l ≤ largest s := by
  obtain ⟨l,hl,hls⟩ := Nat.exists_prime_and_dvd hs.ne'
  have hn : s.primeFactors.Nonempty :=
    ⟨l,Nat.mem_primeFactors.mpr ⟨hl,hls,by omega⟩⟩
  rw [largest,dif_pos hn]
  have hd := Nat.mem_primeFactors.mp (s.primeFactors.max'_mem hn)
  exact ⟨hd.1,hd.2.1,fun p hp hps => s.primeFactors.le_max' p
    (Nat.mem_primeFactors.mpr ⟨hp,hps,by omega⟩)⟩

/-- The full component of order s, including all multiplicities. -/
noncomputable def part (r s : ℕ) : ℕ :=
  Φ r s / (Φ r s).gcd (largest s)

theorem part_lower {r s : ℕ} (hr : 1 < r) (hs : 2 < s) :
    r^s.totient < 4 * largest s * part r s := by
  have hpos := (largest_spec (by omega : 1 < s)).1.pos
  have hh : (Φ r s).gcd (largest s) * part r s = Φ r s :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hle := Nat.mul_le_mul_right (part r s) (Nat.gcd_le_right (Φ r s) hpos)
  rw [hh] at hle
  exact (lower hr (by omega : 0 < s)).trans_le (by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hle)

theorem part_dvd {r s : ℕ} (hr : 1 < r) (hs : 2 < s) : part r s ∣ r^s-1 :=
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (Φ r s) (largest s))).trans
    (divides hr (by omega))

theorem prime_part {r s l : ℕ} (hr : 1 < r) (hs : 2 < s) (hl : l.Prime)
    (hd : l ∣ part r s) : orderOf (r:ZMod l) = s ∧ s ∣ l-1 := by
  have hd' := (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left (Φ r s) (largest s))).mp hd
  have hlΦ : l ∣ Φ r s := (dvd_mul_left ..).trans hd'
  have hs1 : 1 < s := by omega
  have ho : orderOf (r:ZMod l) = s := by
    by_contra hh
    obtain ⟨hls,hle,he⟩ := exceptional hr hs1 hl hlΦ hh
    obtain ⟨hlp,hld,hmax⟩ := largest_spec hs1
    have heq := le_antisymm (hmax l hl hls) (hle _ hlp hld)
    have h₂ : l^2 ∣ Φ r s := by
      rw [← heq,Nat.gcd_eq_right hlΦ] at hd'
      rwa [sq]
    by_cases h2 : l = 2
    · rw [h2] at hls he h₂
      exact simple_two hr hs hls he h₂
    exact simple_odd hr hs1 hl (hl.odd_of_ne_two h2) hls he h₂
  exact ⟨ho,ho ▸ (order hr hs1 hl hlΦ).2.2⟩

theorem part_coprime {r s t : ℕ} (hr : 1 < r) (hs : 2 < s) (ht : 2 < t)
    (hne : s ≠ t) : (part r s).Coprime (part r t) := by
  apply Nat.coprime_of_dvd
  intro l hl hls hlt
  exact hne ((prime_part hr hs hl hls).1.symm.trans (prime_part hr ht hl hlt).1)

theorem part_of_divisor {r s d : ℕ} (hr : 1 < r) (hs : 2 < s)
    (hd : d ∣ r^s-1) :
    d < 4 * largest s * r^(s-s.totient) * d.gcd (part r s) := by
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd
    (Nat.sub_pos_of_lt (one_lt_pow₀ hr (by omega)))
  have h0 := Nat.gcd_pos_of_pos_left (part r s) hpos
  have h1 := Nat.lcm_dvd hd (part_dvd hr hs)
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ hr (by omega : s ≠ 0))) h1
  have hpow : 0 < r^s := pow_pos (by omega) _
  have h3 : d * part r s < r^s * d.gcd (part r s) := by
    rw [← Nat.lcm_mul_gcd]
    exact Nat.mul_lt_mul_of_pos_right (by omega) h0
  apply Nat.lt_of_mul_lt_mul_right (a:=r^s.totient)
  calc
    _ < d * (4 * largest s * part r s) :=
      Nat.mul_lt_mul_of_pos_left (part_lower hr hs) hpos
    _ = 4 * largest s * (d * part r s) := by ring
    _ ≤ 4 * largest s * (r^s * d.gcd (part r s)) := Nat.mul_le_mul_left _ h3.le
    _ = _ := by
      rw [show 4 * largest s * r^(s-s.totient) * d.gcd (part r s) * r^s.totient =
        4 * largest s * (r^(s-s.totient)*r^s.totient * d.gcd (part r s)) by ring,
        ← pow_add,Nat.sub_add_cancel (Nat.totient_le _)]

theorem part_large {r s d : ℕ} (hr : 1 < r) (hs : 2 < s)
    (hd : d ∣ r^s-1) (hsize : 4 * largest s * r^(s-s.totient) ≤ d) :
    ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ orderOf (r:ZMod l) = s ∧ s ∣ l-1 := by
  have h := part_of_divisor hr hs hd
  have hne : d.gcd (part r s) ≠ 1 := by
    intro he
    rw [he,mul_one] at h
    exact h.not_ge hsize
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨hld',hlp⟩ := Nat.dvd_gcd_iff.mp hld
  exact ⟨l,hl,hld',prime_part hr hs hl hlp⟩

theorem earlier {r s n d : ℕ} (hr : 1 < r) (hs : 2 < s)
    (hn : a n = r^s) (hu : a n = a (n-1)+1) (hd : d ∣ n-1) :
    a d < 4 * largest s * r^(s-s.totient) * (a d).gcd (part r s) := by
  exact part_of_divisor hr hs (by rw [← hn,hu,Nat.add_sub_cancel]; exact term_dvd hd)

end A211384Primitive
