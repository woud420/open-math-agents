import A211384BoxStrict
import A211384TightCheb
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Cancellation in the short Möbius divisor sum

An elementary uniform bound for the restricted reciprocal sums is enough
to save two logarithms. Expand the harmonic sum over common multiples with
a uniform error and use positive divisor sums for gcd and gcd times log gcd.
-/

noncomputable section
namespace A211384Tight.Moments
open A211384Box A211384Vaughan Finset Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1700000

variable {N K r d : ℕ}

private def cop (r : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≠0 ∧ r.Coprime n then 1 else 0,by simp⟩

private def F (r : ℕ) : ArithmeticFunction ℝ := ⟨fun m => (μ (r*m) : ℝ),by simp⟩

private theorem F_bound (r n : ℕ) : |F r n| ≤ 1 := by
  change |(μ (r*n):ℝ)| ≤ 1
  exact_mod_cast abs_moebius_le_one

private theorem restrict_eq (r : ℕ) {n : ℕ} (hn : 0<n) :
    (F r * ζ) n = (μ r:ℝ) * ∏ p ∈ n.primeFactors, (1-cop r p) := by
  have hm : (cop r).IsMultiplicative := by
    rw [IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [cop],?_⟩
    intro a b ha hb _
    by_cases ha' : r.Coprime a <;> by_cases hb' : r.Coprime b <;>
      simp [cop,ha,hb,ha',hb',Nat.coprime_mul_iff_right]
    split_ifs <;> grind
  ·
    rw [coe_mul_zeta_apply,hm.prodPrimeFactors_one_sub _ hn.ne',mul_sum]
    apply sum_congr rfl
    intro d hd
    change (μ (r*d):ℝ) = _
    have hd' := Nat.pos_of_mem_divisors hd
    by_cases hc : r.Coprime d
    · rw [isMultiplicative_moebius.map_mul_of_coprime hc]
      simp [cop,hd'.ne',hc]
    rw [moebius_eq_zero_of_not_squarefree (mt Nat.coprime_of_squarefree_mul hc)]
    simp [cop,hc]
private theorem restricted_add (r : ℕ) {n : ℕ} (hn : 0<n) :
    |(F r * ζ) n| ≤ 1 := by
  rw [restrict_eq r hn,abs_mul,Finset.abs_prod]
  apply (mul_le_of_le_one_left (by positivity) (by exact_mod_cast abs_moebius_le_one)).trans
  apply prod_le_one₀ (by intros; positivity)
  intro i _
  simp only [cop,coe_mk]
  split <;> norm_num

private theorem restricted (r N : ℕ) :
    |∑ n ∈ Ioc 0 N, F r n / n| ≤ 1 := by
  by_cases hN : N=0
  · simp [hN]
  have h₀ (n : ℕ) (hn : n∈Ioc 0 N) :
      |F r n / n * N - F r n * ↑(N/n) + (F r * ζ) n| ≤ 1 := by
    have hn' := (mem_Ioc.mp hn).1
    by_cases hn₁ : n=1
    · simp only [hn₁,Nat.div_one,Nat.cast_one,div_one,sub_self,zero_add]
      exact restricted_add _ (by decide)
    by_cases hz : F r n = 0
    · rw [hz,zero_div,zero_mul,zero_mul,sub_zero,zero_add]
      exact restricted_add _ hn'
    have hc : r.Coprime n := by
      apply Nat.coprime_of_squarefree_mul
      apply moebius_ne_zero_iff_squarefree.mp
      intro he
      exact hz (by simp [F,he])
    have hm : (F r * ζ) n = 0 := by
      obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (show 1<n by omega)
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hcp := hc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)
      rw [restrict_eq _ hn',Finset.prod_eq_zero hp (by change 1-(if p≠0 ∧ r.Coprime p then (1:ℝ) else 0)=0;rw [ite_eq_left ⟨hpr.ne_zero,hcp⟩,sub_self]),mul_zero]
    rw [hm,add_zero,div_mul_eq_mul_div, mul_div_assoc,←mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (F_bound ..)).trans
    rw [abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le),sub_le_iff_le_add',div_le_iff₀
      (by positivity)]
    exact_mod_cast (by simpa [add_mul,add_comm] using (Nat.lt_div_mul_add (a:=N) hn').le :
      N ≤ (N/n + 1)*n)
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<N by positivity)
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h₀)
  rw [sum_add_distrib,sum_sub_distrib,sum_Ioc_mul_zeta_eq_sum,sub_add_cancel,←sum_mul,
    abs_mul,Nat.abs_cast] at hh
  simpa using hh

private theorem restricted_log (r N : ℕ) (hN : 0<N) (hN' : (r:ℝ)*N ≤ K) :
    |∑ n ∈ Ioc 0 N, F r n / n * (log (r*n) - log K)| ≤ log K - log r := by
  by_cases hr : r = 0
  · subst r
    by_cases h : K=0
    · simp [F,h]
    simp [F,log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero h) : (1:ℝ)≤K)]
  let P (m : ℕ) := ∑ n ∈ Ioc 0 m, F r n / n
  let f (m : ℕ) := log ((r:ℝ)*m) - log K
  have hp (n : ℕ) : |P n| ≤ 1 := restricted r n
  have hdiff (n : ℕ) (hn : 0<n) : 0 ≤ f (n+1)-f n :=
    by unfold f; rw [sub_sub_sub_cancel_right];exact sub_nonneg.mpr (log_le_log (by positivity) (by gcongr;omega))
  have hf : f N ≤ 0 := sub_nonpos.mpr (log_le_log (by positivity) hN')
  have eq (m : ℕ) : Ico 1 (m+1) = Ioc 0 m := by ext i;simp only [mem_Ico,mem_Ioc];omega
  have he : (∑ n ∈ Ioc 0 N, F r n / n * f n) =
      P N * f (N+1) - ∑ n ∈ Ioc 0 N, P n * (f (n+1)-f n) := by
    rw [eq_sub_iff_add_eq,←sum_add_distrib]
    have hv := sum_Ico_sub (fun i => P (i-1) * f i) (show 1≤N+1 by omega)
    rw [eq, Nat.add_sub_cancel, show P (1-1) = 0 by simp [P],
      zero_mul,sub_zero] at hv
    rw [←hv]
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_Ioc.mp hi).1
    have hP : P i = P (i-1) + F r i / i := by
      unfold P
      simpa [Nat.sub_add_cancel hi'] using sum_Ioc_succ_top (f:=fun n => F r n / n)
        (Nat.zero_le (i-1))
    rw [Nat.add_sub_cancel,hP]
    ring
  have hδ : |∑ n ∈ Ioc 0 (N-1), P n * (f (n+1)-f n)| ≤ 1*(f N-f 1) := by
    rw [←eq, Nat.sub_add_cancel hN, ←sum_Ico_sub f hN,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    have hi' := (mem_Ico.mp hi).1
    rw [abs_mul,abs_of_nonneg (hdiff _ hi')]
    exact mul_le_mul_of_nonneg_right (hp _) (hdiff _ hi')
  change |∑ n ∈ Ioc 0 N, F r n / n * f n| ≤ log K - log r
  have hs := sum_Ioc_succ_top (f:=fun n => P n * (f (n+1)-f n)) (Nat.zero_le (N-1))
  rw [Nat.sub_add_cancel hN] at hs
  rw [he,hs,show P N * f (N+1) -
      ((∑ n ∈ Ioc 0 (N-1), P n * (f (n+1)-f n)) + P N * (f (N+1)-f N)) =
      P N * f N - ∑ n ∈ Ioc 0 (N-1), P n * (f (n+1)-f n) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonpos hf]
  have h₁ : f 1 = log r - log K := by simp [f]
  linarith only [hδ,mul_le_mul_of_nonneg_right (hp N) (neg_nonneg.mpr hf),h₁]

private theorem multiples (f : ℕ → ℝ) (hr : 0<r) (N : ℕ) :
    (∑ d ∈ Ioc 0 N, if r∣d then f d else 0) =
      ∑ m ∈ Ioc 0 (N/r), f (r*m) := by
  rw [←sum_filter]
  symm
  apply sum_bij' (fun m _ => r*m) (fun d _ => d/r)
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hr hl,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hr).mp hu⟩,dvd_mul_right ..⟩
  · intro d hd
    obtain ⟨hd,hrd⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hrd) hr, Nat.div_le_div_right hu⟩
  · intro m _
    exact Nat.mul_div_cancel_left _ hr
  · intro d hd
    exact Nat.mul_div_cancel' (mem_filter.mp hd).2
  · intros
    rfl

private def cells (K r : ℕ) (f : ℕ → ℝ) :=
  ∑ d ∈ Ioc 0 K, if r∣d then (μ d:ℝ)/d * f d else 0

private theorem cell_bounds (hr : 0<r) (hr' : r≤K) :
    |cells K r (fun _ => 1)| ≤ 1/r ∧
      |cells K r (fun d => log d - log K)| ≤ (log K-log r)/r := by
  have he (f : ℕ → ℝ) : cells K r f = (∑ m ∈ Ioc 0 (K/r), F r m / m * f (r*m))/r := by
    rw [cells,multiples (fun d => (μ d:ℝ)/d * f d) hr, Finset.sum_div]
    apply sum_congr rfl
    intro m hm
    simp only [F,coe_mk,Nat.cast_mul]
    ring
  rw [he,he,abs_div,abs_div,Nat.abs_cast]
  simp only [mul_one,Nat.cast_mul]
  have hN := Nat.div_pos hr' hr
  refine ⟨div_le_div_of_nonneg_right (restricted r _) (by positivity),
    div_le_div_of_nonneg_right (restricted_log _ _ hN
      (by exact_mod_cast Nat.mul_div_le K r)) (by positivity)⟩

private def coeff (K r : ℕ) :=
  ∑ i ∈ Ioc 0 K, ∑ j ∈ Ioc 0 K, if i.lcm j = r then Λ i * j.totient else 0

private theorem coeff_pos (K r : ℕ) : 0≤coeff K r := by
  unfold coeff
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split
  · exact mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  exact le_rfl

private theorem filtered {x : ℕ} (hx : 0<x) (hx' : x≤K) (f : ℕ → ℝ) :
    (∑ r ∈ Ioc 0 K, if r∣x then f r else 0) = ∑ r ∈ x.divisors, f r := by
  rw [←sum_filter]
  congr 1
  ext r
  simp only [mem_filter,mem_Ioc,Nat.mem_divisors,and_iff_left hx.ne']
  exact ⟨And.right,fun hr => ⟨⟨Nat.pos_of_dvd_of_pos hr hx,
    (Nat.le_of_dvd hx hr).trans hx'⟩,hr⟩⟩

private theorem coeff_sum {x : ℕ} (hx : 0<x) (hx' : x≤K) :
    (∑ r ∈ Ioc 0 K, if r∣x then coeff K r else 0) = x * log x := by
  have ht : (∑ r ∈ Ioc 0 K, if r∣x then (r.totient:ℝ) else 0) = (x:ℝ) := by
    rw [filtered hx hx']
    exact_mod_cast Nat.sum_totient x
  have hm : (∑ i ∈ Ioc 0 K, if i∣x then Λ i else 0) = log x := by
    rw [filtered hx hx',vonMangoldt_sum]
  conv => rhs; rw [mul_comm,← hm,← ht]
  rw [←sum_filter]
  unfold coeff
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [sum_ite_eq,mem_filter,mem_Ioc,Nat.lcm_dvd_iff]
  have hi' := (mem_Ioc.mp hi).1
  have hj' := (mem_Ioc.mp hj).1
  by_cases h : i∣x ∧ j∣x
  · have hl := Nat.lcm_pos hi' hj'
    have hu := (Nat.le_of_dvd hx (Nat.lcm_dvd h.1 h.2)).trans hx'
    simp [hl,hu,h.1,h.2]
  rcases not_and_or.mp h with hn|hn <;> simp [hn]

private theorem coeff_le (hr : 0<r) (hr' : r≤K) : coeff K r ≤ r * log r := by
  rw [←coeff_sum hr hr',←sum_filter]
  exact single_le_sum (fun i _ => coeff_pos K i) (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr,hr'⟩,dvd_refl _⟩)

private def term (K r : ℕ) (T : ℝ) :=
  ((r.totient:ℝ)*T + coeff K r) * cells K r (fun _ => 1)^2 -
    2*r.totient*cells K r (fun _ => 1)*cells K r (fun d => log d - log K)

private theorem term_le {T : ℝ} (hT : 0≤T) (hr : 0<r) (hr' : r≤K) :
    term K r T ≤ (T+2*log K)/r := by
  obtain ⟨h₁,h₂⟩ := cell_bounds hr hr'
  have hφ : (r.totient:ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
  have hlog : log r ≤ log K := log_le_log (by positivity) (by exact_mod_cast hr')
  have hpos := coeff_pos K r
  let a := cells K r (fun _ => 1)
  let b := cells K r (fun d => log d - log K)
  have h₃ : ((r.totient:ℝ)*T + coeff K r) * a^2 ≤
      ((r:ℝ)*T + r*log r)*(1/r)^2 := by
    rw [←sq_abs]
    apply mul_le_mul _ (pow_le_pow_left₀ (abs_nonneg _) h₁ _) (sq_nonneg _)
    · exact add_nonneg (by positivity) (hpos.trans
        (coeff_le hr hr'))
    exact add_le_add (mul_le_mul_of_nonneg_right hφ hT)
      (coeff_le hr hr')
  have h₄ : -(2*(r.totient:ℝ)*a*b) ≤ 2*(r:ℝ)*(1/r)*((log K-log r)/r) := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤2*(r.totient:ℝ))]
    exact mul_le_mul (mul_le_mul (by gcongr) h₁ (abs_nonneg _) (by positivity)) h₂
      (abs_nonneg _) (by positivity)
  apply (add_le_add h₃ h₄).trans
  field_simp
  linarith [log_nonneg (by exact_mod_cast hr : (1:ℝ)≤r)]

private def entry (K r : ℕ) (T : ℝ) (d e : ℕ) :=
  if r∣d.gcd e then
    (μ d:ℝ)/d * ((μ e:ℝ)/e) *
      ((r.totient:ℝ) * (T-(log d-log K)-(log e-log K)) + coeff K r)
  else 0

private theorem term_eq (K r : ℕ) (T : ℝ) :
    term K r T = ∑ d ∈ Ioc 0 K, ∑ e ∈ Ioc 0 K, entry K r T d e := by
  let a := fun d => if r∣d then (μ d:ℝ)/d * 1 else 0
  let b := fun d => if r∣d then (μ d:ℝ)/d * (log d - log K) else 0
  let C := (r.totient:ℝ)*T + coeff K r
  have he : term K r T =
      C * (∑ d ∈ Ioc 0 K, a d) * (∑ e ∈ Ioc 0 K, a e) -
      (r.totient:ℝ) * (∑ d ∈ Ioc 0 K, a d) * (∑ e ∈ Ioc 0 K, b e) -
      (r.totient:ℝ) * (∑ d ∈ Ioc 0 K, b d) * (∑ e ∈ Ioc 0 K, a e) := by
    unfold term cells C a b
    ring
  rw [he]
  simp only [mul_sum (s:=Ioc 0 K),sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  simp only [entry,Nat.dvd_gcd_iff,a,b,C]
  by_cases h : r∣d <;> by_cases h' : r∣e <;> simp [h,h']
  ring

private theorem entry_sum (hd : d∈Ioc 0 K) {e : ℕ} (he : e∈Ioc 0 K) (T : ℝ) :
    (∑ r ∈ Ioc 0 K, entry K r T d e) =
      (μ d:ℝ)*μ e * ((T+2*log K-log (d.lcm e))/(d.lcm e)) := by
  obtain ⟨hd,hd'⟩ := mem_Ioc.mp hd
  obtain ⟨he,he'⟩ := mem_Ioc.mp he
  have hg := Nat.gcd_pos_of_pos_left e hd
  have hg' := (Nat.gcd_le_left e hd).trans hd'
  have hl := Nat.lcm_pos hd he
  have ht : (∑ r ∈ Ioc 0 K, if r∣d.gcd e then (r.totient:ℝ) else 0) = (d.gcd e:ℝ) := by
    rw [filtered hg hg']
    exact_mod_cast Nat.sum_totient (d.gcd e)
  have hp : (d.gcd e:ℝ) * d.lcm e = d * (e:ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hc := congrArg log hp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hc
  have hv (r : ℕ) : entry K r T d e =
      (μ d:ℝ)/d * ((μ e:ℝ)/e) *
        ((if r∣d.gcd e then (r.totient:ℝ) else 0) * (T-(log d-log K)-(log e-log K)) +
          (if r∣d.gcd e then coeff K r else 0)) := by
    by_cases h : r∣d.gcd e <;> simp [entry,h]
  simp_rw [hv]
  rw [←mul_sum,sum_add_distrib,←sum_mul,ht,coeff_sum hg hg']
  rw [show T + 2*log K - log (d.lcm e) = T-(log d-log K)-(log e-log K) + log (d.gcd e) by linarith only [hc]]
  field_simp
  linear_combination (μ d:ℝ)*μ e*(T-(log d-log K)-(log e-log K) + log (d.gcd e)) * hp

private theorem harmonic_error (hd : 0<d) (hd' : d≤N) :
    |(∑ i ∈ Ioc 0 (N/d), (i:ℝ)⁻¹) / d -
      ((log N + eulerMascheroniConstant)-log d)/(d:ℝ)| ≤ 2/N := by
  have he (m : ℕ) : (∑ i ∈ Ioc 0 m, (i:ℝ)⁻¹) = (harmonic m:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _),harmonic_succ,ih]
      push_cast
      rfl
  let y := (N:ℝ)/d
  let m := N/d
  have hN := hd.trans_le hd'
  have hm : 0<m := Nat.div_pos hd' hd
  have h₁ : (m:ℝ)≤ y := Nat.cast_div_le
  have h₂ : y < (m:ℝ)+1 := (div_lt_iff₀ (by positivity)).mpr
    (by exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ N hd : N < (N/d+1)*d))
  have h₃ : (m:ℝ)+1 ≤ 2*m := by exact_mod_cast (show m+1 ≤ 2*m by omega)
  have h₄ : log ((m:ℝ)+1)-log m ≤ 2/y := by
    rw [←log_div (by positivity) (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have hy : 0<y := by unfold y;positivity
    field_simp
    linarith
  have h₅ := log_le_log (by positivity) h₁
  have h₆ := log_le_log (by positivity : 0<y) h₂.le
  have h₇ := eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have h₈ := eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  rw [eulerMascheroniSeq] at h₇
  rw [eulerMascheroniSeq',ite_eq_right hm.ne'] at h₈
  rw [he,← sub_div,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity),
    show (2:ℝ)/N*d=2/y by unfold y;field_simp,
    show log N + eulerMascheroniConstant-log d = log y + eulerMascheroniConstant by
      rw [show y=(N:ℝ)/d by rfl,log_div (by positivity) (by positivity)];ring]
  change |(harmonic m : ℝ) - (log y + eulerMascheroniConstant)| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def S (K n : ℕ) := ∑ d ∈ Ioc 0 K, if d∣n then (μ d:ℝ) else 0

private theorem longMu_S (hK : 0<K) (hd : 0<d) : |longMu K d|^2 ≤ (S K d)^2 := by
  by_cases h : d≤K
  · rw [longMu_zero h,abs_zero,zero_pow (by decide : 2≠0)]
    exact sq_nonneg _
  have hs : (smallMu K * ζ) d = S K d := by
    rw [coe_mul_zeta_apply, S,←sum_filter,←sum_subset
      (s₁:=(Ioc 0 K).filter (·∣d))]
    · apply sum_congr rfl
      intro i hi
      exact ite_eq_left (mem_Ioc.mp (mem_filter.mp hi).1).2
    · intro i hi
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hd.ne'⟩
    intro i hi hn
    apply low_zero
    exact lt_of_not_ge fun hi' => hn (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨Nat.pos_of_mem_divisors hi,hi'⟩,(Nat.mem_divisors.mp hi).1⟩)
  have hd' : d≠1 := by omega
  rw [longMu, high,sub_mul,coe_moebius_mul_coe_zeta,sub_apply,
    one_apply_ne hd',←smallMu,hs,zero_sub,abs_neg,sq_abs]

private theorem square_sum (N K : ℕ) :
    (∑ n ∈ Ioc 0 N, (S K n)^2/n) =
      ∑ d ∈ Ioc 0 K, ∑ e ∈ Ioc 0 K, (μ d:ℝ)*μ e *
        ((∑ i ∈ Ioc 0 (N/d.lcm e), (i:ℝ)⁻¹)/d.lcm e) := by
  have he (n : ℕ) : S K n ^ 2 / n =
      ∑ d ∈ Ioc 0 K, ∑ e ∈ Ioc 0 K,
        (μ d:ℝ)*μ e*(if d.lcm e ∣ n then (n:ℝ)⁻¹ else 0) := by
    rw [S,sq,sum_mul,Finset.sum_div]
    apply sum_congr rfl
    intro d _
    rw [mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro e _
    by_cases hd : d∣n <;> by_cases hh : e∣n <;> simp [hd,hh,Nat.lcm_dvd_iff,div_eq_mul_inv]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hl := Nat.lcm_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1
  rw [←mul_sum,multiples (fun n => (n:ℝ)⁻¹) hl,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul,mul_inv,div_eq_mul_inv,mul_comm]

private theorem approximation (hK : 0<K) (hN : K^2≤N) :
    |(∑ n ∈ Ioc 0 N, (S K n)^2/n) -
      (∑ r ∈ Ioc 0 K, term K r (log N + eulerMascheroniConstant - 2*log K))| ≤ 2 := by
  let T := log N + eulerMascheroniConstant - 2*log K
  have hN₀ := (pow_pos hK 2).trans_le hN
  have h₁ : |(∑ n ∈ Ioc 0 N, (S K n)^2/n) -
      ∑ d ∈ Ioc 0 K, ∑ e ∈ Ioc 0 K, ∑ r ∈ Ioc 0 K, entry K r T d e| ≤
      ∑ _d ∈ Ioc 0 K, ∑ _e ∈ Ioc 0 K, 2/(N:ℝ) := by
    rw [square_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro d hd
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro e he
    rw [entry_sum hd he,←mul_sub,
      show T+2*log K = log N + eulerMascheroniConstant by unfold T;ring]
    obtain ⟨hd,hd'⟩ := mem_Ioc.mp hd
    obtain ⟨he,he'⟩ := mem_Ioc.mp he
    have hl := (Nat.lcm_le_mul hd he).trans ((Nat.mul_le_mul hd' he').trans
      (show K*K≤N by rwa [←sq]))
    rw [abs_mul,abs_mul]
    have ha (m : ℕ) : |(μ m:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (ha d)).trans (ha e))).trans
        (harmonic_error (Nat.lcm_pos hd he) hl)
  have hh : (∑ r ∈ Ioc 0 K, term K r T) =
      ∑ d ∈ Ioc 0 K, ∑ e ∈ Ioc 0 K, ∑ r ∈ Ioc 0 K, entry K r T d e := by
    conv => rhs; arg 2; ext; rw [sum_comm]
    rw [sum_comm (s:=Ioc 0 K) (t:= Ioc 0 K)]
    simp_rw [←term_eq]
  rw [hh]
  apply h₁.trans
  simp only [sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
  have hs : (K:ℝ)^2 ≤ N := by exact_mod_cast hN
  field_simp
  linarith

theorem interval_mu {M : ℕ} (hK : 0<K) (hM : K^2≤M) (hN : M≤N) :
    (∑ n ∈ Ioc M N, |longMu K n|^2/n) ≤
      (log N-log M)*(1+log K)+4 := by
  have hM₀ := (pow_pos hK _).trans_le hM
  have hN₀ := hM₀.trans_le hN
  have he : (∑ n ∈ Ioc M N, |longMu K n|^2/n) ≤
      ∑ n ∈ Ioc M N, (S K n)^2/n :=
    sum_le_sum fun i hi => div_le_div_of_nonneg_right
      (longMu_S hK (hM₀.trans (mem_Ioc.mp hi).1)) (by positivity)
  have ht : 0≤log N-log M := sub_nonneg.mpr (log_le_log (by positivity)
    (by exact_mod_cast hN))
  let f (n : ℕ) := log n + eulerMascheroniConstant - 2*log K
  have hs : ((∑ r ∈ Ioc 0 K, term K r (f N)) - ∑ r ∈ Ioc 0 K, term K r (f M)) ≤
      (log N-log M)*(1+log K) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_bound hK) ht)
    rw [mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro r hr
    obtain ⟨hr,hr'⟩ := mem_Ioc.mp hr
    have h₁ : (r.totient:ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    have h₂ := (cell_bounds hr hr').1
    have h₃ : term K r (f N) - term K r (f M) =
        (log N-log M)*((r.totient:ℝ)*cells K r (fun _ => 1)^2) := by
      unfold term f
      ring
    rw [h₃]
    apply mul_le_mul_of_nonneg_left _ ht
    rw [←sq_abs]
    apply le_trans (mul_le_mul h₁ (pow_le_pow_left₀ (abs_nonneg _) h₂ _) (sq_nonneg _) (by positivity))
    apply le_of_eq
    field_simp
  have ha := (abs_le.mp (approximation hK hM)).1
  have hb := (abs_le.mp (approximation hK (hM.trans hN))).2
  have hc := sum_Ioc_consecutive (f:=fun n => (S K n)^2/n) (Nat.zero_le M) hN
  unfold f at hs
  linarith only [ha,hb,hc,hs,he]

private theorem mu_main (hK : 0<K) (hN : K^2≤N) :
    moment N (longMu K) ≤
      (1+log N)*(1+log K)+2 := by
  let T := log N + eulerMascheroniConstant - 2*log K
  have hN₀ := (pow_pos hK 2).trans_le hN
  have hT : 0≤T := by
    have := log_nonneg (by exact_mod_cast hN₀ : (1:ℝ)≤N)
    have hh := log_le_log (by positivity : 0<(K:ℝ)^2)
      (by exact_mod_cast hN : (K:ℝ)^2≤N)
    rw [log_pow] at hh
    push_cast at hh
    unfold T
    linarith [one_half_lt_eulerMascheroniConstant]
  have he : moment N (longMu K) ≤ ∑ n ∈ Ioc 0 N, (S K n)^2/n := by
    apply sum_le_sum
    intro i hi
    exact div_le_div_of_nonneg_right (longMu_S hK (mem_Ioc.mp hi).1) (by positivity)
  have h₁ := (abs_le.mp (approximation hK hN)).2
  apply he.trans
  apply le_trans ((sub_le_iff_le_add'.mp h₁))
  apply add_le_add_left
  have hlog := log_nonneg (by exact_mod_cast hK : (1:ℝ) ≤ K)
  have hl := log_nonneg (by exact_mod_cast hN₀ : (1:ℝ) ≤ N)
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_bound hK) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨hr,hr'⟩ := mem_Ioc.mp hr
  apply (term_le hT hr hr').trans
  rw [←div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold T
  linarith [eulerMascheroniConstant_lt_two_thirds]

theorem mu {p : ℕ} {c : ℝ} (hK : 0<K) (hN : K^5≤⌊c*p⌋₊)
    (hb : 150 ≤ budget c p) :
    moment ⌊c*p⌋₊ (longMu K) ≤ 21/100 * budget c p ^ 2 := by
  have hN₀ := (pow_pos hK _).trans_le hN
  have hl : 5 * log K ≤ log ⌊c*p⌋₊ := by
    have hh := log_le_log (by positivity : 0<(K:ℝ)^5)
      (by exact_mod_cast hN : (K:ℝ)^5 ≤ ⌊c*p⌋₊)
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  have hl' : 1+log ⌊c*p⌋₊ ≤ budget c p := by
    unfold budget
    exact add_le_add_right (log_le_log (by positivity) (by linarith)) _
  have hu : 1+log K ≤ 206/1000 * budget c p := by linarith
  apply (mu_main hK ((Nat.pow_le_pow_right hK (by decide : 2≤5)).trans hN)).trans
  have hk₀ := log_nonneg (by exact_mod_cast hK : (1:ℝ)≤K)
  nlinarith only [mul_le_mul hl' hu (by positivity) (by positivity),hb]

private theorem upper_mass (hN : 0<N) (hN' : 10^12 ≤ N) :
    (∑ n ∈ Ioc 0 N, Λ n / n) ≤ log N + 2 := by
  have he : (∑ n ∈ Ioc 0 N, Λ n * ↑(N/n)) ≤ (N:ℝ)*log N := by
    rw [←sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
    apply le_trans (b := ∑ _ ∈ Ioc 0 N, log N) _ (by simp)
    apply sum_le_sum
    intro n hn
    exact log_le_log (by have := (mem_Ioc.mp hn).1;positivity)
      (by exact_mod_cast (mem_Ioc.mp hn).2)
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<N by positivity)
  have hψ : (∑ n ∈ Ioc 0 N, Λ n) ≤ 2*(N:ℝ) := by
    have hx : (10:ℝ)^12 ≤ N := by exact_mod_cast hN'
    have h := Chebyshev.psi_le (by linarith : (1:ℝ) ≤ N)
    rw [Chebyshev.psi,Nat.floor_natCast] at h
    have h₄ : Real.log 4 ≤ 3/2 := by
      rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hs : 10^6 ≤ Real.sqrt N := (le_sqrt (by norm_num) (by positivity)).mpr
      (by rw [←pow_mul];exact hx)
    have ht : log (√N/10^6) ≤ √N/10^6 -1 := log_le_sub_one_of_pos (by positivity)
    rw [log_div (by positivity) (by positivity),log_pow,log_sqrt (by positivity)] at ht
    push_cast at ht
    rw [log_ten_eq] at ht
    have hu : log N ≤ √N/4 := by linarith [log_two_lt_d9,log_five_lt_d9]
    have hu' : 2*√N*log N ≤ N/2 := by
      linarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),
        mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg N)]
    linarith only [h,mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) N),hu']
  rw [add_mul,mul_comm (log N),sum_mul]
  apply le_trans _ (add_le_add he hψ)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hn' := (mem_Ioc.mp hn).1
  have h₂ : (N:ℝ)/n ≤ ↑(N/n)+1 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa [mul_comm] using (Nat.lt_mul_div_succ N hn').le : N≤(N/n+1)*n)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Λ n from vonMangoldt_nonneg)]

private theorem lower_mass (hN : 0<N) :
    log N - 1 ≤ ∑ n ∈ Ioc 0 N, Λ n / n := by
  have hf := (Cheb.fac_error hN).1
  rw [Cheb.main,Cheb.fac_sum N N le_rfl] at hf
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by positivity)
  rw [mul_sub,mul_one,mul_sum]
  apply hf.trans
  apply sum_le_sum
  intro n hn
  rw [←mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc,mul_comm _ (Λ n)]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg

theorem interval_log {M : ℕ} (K : ℕ) (hM : 0<M) (hN : M≤N) (hN' : 10^12 ≤ N) :
    (∑ n ∈ Ioc M N, |high K Λ n|^2/n) ≤
      log N*(log N-log M+3) := by
  have hN₀ := hM.trans_le hN
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hN₀)
  have ht : (∑ n ∈ Ioc M N, Λ n/n) ≤ log N-log M+3 := by
    linarith only [sum_Ioc_consecutive (fun n => Λ n/n) (Nat.zero_le M) hN,
      upper_mass hN₀ hN',lower_mass hM]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hl)
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  have hn₀ := hM.trans (mem_Ioc.mp hn).1
  by_cases hs : n≤K
  · rw [high_zero _ hs,abs_zero,zero_pow (by decide : 2≠0),zero_div]
    positivity
  change |Λ n - low K Λ n|^2 / n ≤ _
  rw [low_zero _ (not_le.mp hs),sub_zero,abs_of_nonneg hΛ,sq,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans
    (log_le_log (by positivity) (by exact_mod_cast (mem_Ioc.mp hn).2))) hΛ

theorem high_log (K : ℕ) {p : ℕ} {c : ℝ} (hN : 10^12≤⌊c*p⌋₊) (hb : 150 ≤ budget c p) :
    moment ⌊c*p⌋₊ (high K Λ) ≤ 21/20 * budget c p ^ 2 := by
  have hN₀ : 0<⌊c*p⌋₊ := by omega
  have he := interval_log K (by decide : 0<1) hN₀ hN
  rw [Nat.cast_one,log_one,sub_zero] at he
  have h₁ : high K Λ 1 = 0 := by
    rw [high,sub_apply,vonMangoldt_apply_one]
    by_cases h : 1≤K
    · rw [show low K Λ 1=Λ 1 from ite_eq_left h,vonMangoldt_apply_one,sub_zero]
    rw [low_zero _ (by omega),sub_zero]
  rw [moment,←sum_Ioc_consecutive _ (show 0≤1 by decide) hN₀]
  simp [h₁]
  simp only [sq_abs] at he
  apply he.trans
  have hl : log ⌊c*p⌋₊ ≤ budget c p := log_le_budget (by omega) hN₀
  rw [sq,←mul_assoc,mul_comm (log _)]
  exact mul_le_mul (by linarith) hl (log_nonneg (by exact_mod_cast hN₀)) (by positivity)

end A211384Tight.Moments
