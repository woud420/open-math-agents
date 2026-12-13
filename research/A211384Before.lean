import A211384SquareSieve

/-!
# Counting the prime square predecessors with few distinct prime factors

Label a prime p≥3 by the least prime factor of a(p). For each prime q all
labels of primes dividing q²−1 divide a(q²−1). Randomly exclude each
label from the sieve with probability x. A prime with ≤ k labels survives
with probability at least x^k. The two-residue sieve bounds the number
of surviving primes for each choice of excluded labels. The expected
loss is controlled by the uniform exponential estimate for a single
label in A211384Strong.
-/

namespace A211384Before
open Finset Filter PrimeSieve A211384Strong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

def before (q : ℕ) := (a (q^2-1)).primeFactors

def few (k N : ℕ) := (Pr N).filter (fun q => #(before q) ≤ k)

private noncomputable def mass (x : ℝ) (J T : Finset ℕ) :=
  (∏ _ ∈ T, x) * ∏ _ ∈ J \ T, (1-x)

private theorem nn {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (J T : Finset ℕ) :
    0 ≤ mass x J T :=
  mul_nonneg (prod_nonneg fun _ _ => hx) (prod_nonneg fun _ _ => sub_nonneg.mpr hu)

private theorem expected (x : ℝ) (J : Finset ℕ) (f : ℕ → ℝ) :
    ∑ T ∈ J.powerset, mass x J T * Real.exp (∑ r ∈ T, f r) =
      ∏ r ∈ J, (1 + x*(Real.exp (f r)-1)) := by
  have he (r : ℕ) : 1 + x*(Real.exp (f r)-1) = x*Real.exp (f r)+(1-x) := by ring
  simp only [he]
  rw [prod_add]
  apply sum_congr rfl
  intro T _
  rw [prod_mul_distrib,← Real.exp_sum]
  unfold mass
  ring

private theorem survives (x : ℝ) (J A : Finset ℕ) :
    ∑ T ∈ J.powerset, (if ∀ r ∈ J \ T, r ∉ A then mass x J T else 0) =
      x ^ #(J ∩ A) := by
  have he : ∏ r ∈ J, (x + if r ∉ A then 1-x else 0) = x ^ #(J ∩ A) := by
    rw [← prod_const,← prod_ite_mem J A (fun _ => x)]
    apply prod_congr rfl
    intro r _
    by_cases hr : r ∈ A <;> simp [hr]
  rw [← he,prod_add]
  apply sum_congr rfl
  intro T _
  rw [prod_ite_zero,mul_ite,mul_zero]
  rfl

private theorem bound_exp {x : ℝ} (hx : 0 ≤ x) (J : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ r ∈ J, 0 ≤ f r) {M : ℝ} (hm : ∀ r ∈ J, Real.exp (f r) ≤ M) :
    (∑ T ∈ J.powerset, mass x J T * Real.exp (∑ r ∈ T, f r)) ≤
      Real.exp (x * M * ∑ r ∈ J, f r) := by
  rw [expected,mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · intro r hr
    exact add_nonneg zero_le_one (mul_nonneg hx (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (hf r hr))))
  intro r hr
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-f r)) (Real.exp_pos (f r)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  have he : Real.exp (f r)-1 ≤ M*f r := by linarith [mul_le_mul_of_nonneg_right (hm r hr) (hf r hr)]
  rw [mul_assoc,add_comm]
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left he hx) _)
    (Real.add_one_le_exp _)

private def label (p : ℕ) := (a p).minFac

private def pool (N : ℕ) := (Pr N).filter (fun p => 3 ≤ p)

private def labels (N : ℕ) := (pool N).image label

private noncomputable def cost (N r : ℕ) :=
  2*PrimeSieve.harmonic ((pool N).filter (fun p => label p = r))

private theorem cost_sum (N : ℕ) :
    ∑ r ∈ labels N, cost N r = 2*PrimeSieve.harmonic (pool N) := by
  unfold cost PrimeSieve.harmonic
  rw [← mul_sum]
  exact congrArg ((2:ℝ) * ·) (sum_fiberwise_of_maps_to
    (fun p hp => mem_image_of_mem label hp) (fun p => 1/(p:ℝ)))

private theorem prime_label {p : ℕ} (hp : p.Prime) : (label p).Prime :=
  Nat.minFac_prime (ne_of_gt (hp.one_lt.trans_le (increasing.id_le _)))

private theorem cost_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ r ∈ labels N,
      Real.exp (cost N r) ≤ (1+C*PrimeSieve.harmonic (Pr N))^2 := by
  obtain ⟨C,hC,h⟩ := uniform_exp
  refine ⟨C,hC,?_⟩
  intro N r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  have hl := prime_label (mem_filter.mp (mem_filter.mp hp).1).2
  have hs : (pool N).filter (fun q => label q = label p) ⊆ E (HasFactor (label p)) N := by
    intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    obtain ⟨hq,hq3⟩ := mem_filter.mp hq
    obtain ⟨hqn,hqp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hqn,hqp,hq3,by rw [← he]; exact Nat.minFac_dvd _⟩
  unfold cost
  rw [two_mul,Real.exp_add,← sq]
  apply pow_le_pow_left₀ (Real.exp_pos _).le _ 2
  refine le_trans ?_ (h _ (independent_factor hl.one_lt) N)
  exact Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity))

private def src (J T : Finset ℕ) (p : ℕ) :=
  p.Prime ∧ 3 ≤ p ∧ label p ∈ J \ T

private def dst (J T : Finset ℕ) (q : ℕ) :=
  q.Prime ∧ ∀ r ∈ J \ T, r ∉ before q

private instance (J T : Finset ℕ) (p : ℕ) : Decidable (src J T p) := by
  unfold src; infer_instance

private instance (J T : Finset ℕ) (q : ℕ) : Decidable (dst J T q) := by
  unfold dst; infer_instance

private theorem cross (J T : Finset ℕ) : Cross true (src J T) (dst J T) := by
  refine ⟨fun h => h.1,fun h _ => h.2.1,fun h => h.1,?_⟩
  rintro p q ⟨hp,_,hl⟩ ⟨hq,hq'⟩ he
  have hd : p ∣ q^2-1 := by
    simpa using A211384SquareSieve.divides_before hp hq (he.imp_right And.right) 1
  have hpos : 0 < q^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq.one_lt (by decide))
  exact hq' _ hl (Nat.mem_primeFactors.mpr ⟨prime_label hp,
    (Nat.minFac_dvd _).trans (term_dvd hd),(hpos.trans_le (increasing.id_le _)).ne'⟩)

private theorem src_cost {N : ℕ} {T : Finset ℕ} (ht : T ⊆ labels N) :
    2*PrimeSieve.harmonic (E (src (labels N) T) N) + ∑ r ∈ T, cost N r =
      2*PrimeSieve.harmonic (pool N) := by
  have he : E (src (labels N) T) N = (pool N).filter (fun p => label p ∈ labels N \ T) := by
    ext p
    simp only [E,src,pool,Pr,mem_filter]
    tauto
  rw [he,← cost_sum,← sum_sdiff ht]
  apply congrArg (· + ∑ r ∈ T, cost N r)
  unfold cost PrimeSieve.harmonic
  rw [← mul_sum]
  congr 1
  let S := (pool N).filter (fun p => label p ∈ labels N \ T)
  have hm (p : ℕ) (hp : p ∈ S) : label p ∈ labels N \ T := (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro r hr
  have : S.filter (fun p => label p = r) = (pool N).filter (fun p => label p = r) := by
    ext p
    simp only [S,mem_filter]
    grind
  rw [this]

private theorem dst_prob (x : ℝ) (N : ℕ) (J : Finset ℕ) :
    (∑ T ∈ J.powerset, mass x J T * (#(E (dst J T) N):ℝ)) =
      ∑ q ∈ Pr N, x ^ #(J ∩ before q) := by
  have he (T : Finset ℕ) :
      mass x J T*(#(E (dst J T) N):ℝ) =
        ∑ q ∈ Pr N, if ∀ r ∈ J \ T, r ∉ before q then mass x J T else 0 := by
    have h : E (dst J T) N = (Pr N).filter (fun q => ∀ r ∈ J \ T, r ∉ before q) := by
      ext p
      simp only [E,dst,Pr,mem_filter]
      tauto
    rw [← sum_filter,sum_const,nsmul_eq_mul,h,mul_comm]
  simp only [he]
  rw [sum_comm]
  exact sum_congr rfl (fun q _ => survives x J (before q))

private theorem cost_total (N : ℕ) :
    ∑ r ∈ labels N, cost N r ≤ 2*PrimeSieve.harmonic (Pr N) := by
  rw [cost_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)) (by norm_num)

private theorem random_bound :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ N k : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (#(few k N):ℝ)*x^k*Real.exp (2*PrimeSieve.harmonic (pool N)) ≤
        A*#(Pr N)*Real.exp (x * (1+B*PrimeSieve.harmonic (Pr N))^2 *
          (2*PrimeSieve.harmonic (Pr N))) := by
  obtain ⟨A,hA,ha⟩ := cross_count
  obtain ⟨B,hB,hb⟩ := cost_bound
  refine ⟨1+A,1+B,by positivity,by positivity,?_⟩
  intro N k x hx hx'
  let J := labels N
  let H := PrimeSieve.harmonic (Pr N)
  let U := Real.exp (2*PrimeSieve.harmonic (pool N))
  have hH : 0 ≤ H := sum_nonneg (by intros; positivity)
  have hlo : (#(few k N):ℝ)*x^k ≤
      ∑ T ∈ J.powerset, mass x J T * (#(E (dst J T) N):ℝ) := by
    rw [dst_prob,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show few k N ⊆ Pr N from filter_subset ..) (by intros; positivity))
    apply sum_le_sum
    intro q hq
    exact pow_le_pow_of_le_one hx hx' ((card_le_card inter_subset_right).trans (mem_filter.mp hq).2)
  have hcount (T : Finset ℕ) (ht : T ∈ J.powerset) :
      (#(E (dst J T) N):ℝ)*U ≤
        (1+A)*#(Pr N)*Real.exp (∑ r ∈ T, cost N r) := by
    have h := ha _ _ _ (cross J T) N
    have hu : A * (#(Pr N):ℝ) ≤ (1+A)*#(Pr N) := by
      gcongr; linarith
    unfold U
    rw [← src_cost (mem_powerset.mp ht),Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.trans hu) (Real.exp_pos _).le
  have hsum : (∑ T ∈ J.powerset, mass x J T * (#(E (dst J T) N):ℝ)) * U ≤
      (1+A)*#(Pr N)*(∑ T ∈ J.powerset, mass x J T*Real.exp (∑ r ∈ T, cost N r)) := by
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro T ht
    rw [mul_assoc,mul_left_comm ((1+A)*_)]
    exact mul_le_mul_of_nonneg_left (hcount T ht) (nn hx hx' J T)
  refine (mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le).trans (hsum.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcost (r : ℕ) (_ : r ∈ J) : 0 ≤ cost N r := by
    unfold cost PrimeSieve.harmonic; positivity
  have hmax (r : ℕ) (hr : r ∈ J) : Real.exp (cost N r) ≤ (1+(1+B)*H)^2 := by
    refine (hb N r hr).trans ?_
    change (1+B*H)^2 ≤ _
    gcongr; linarith
  exact (bound_exp hx J (cost N) hcost hmax).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (cost_total N) (by positivity)))

private theorem harm_floor (Y : ℕ) : Real.log (Y+1:ℕ) ≤ PrimeSieve.harmonic (Ioc 0 Y) := by
  induction Y with
  | zero => simp [PrimeSieve.harmonic]
  | succ Y ih =>
    have he : Ioc 0 (Y+1) = insert (Y+1) (Ioc 0 Y) := by ext p; simp; omega
    rw [he,PrimeSieve.harmonic,sum_insert (by simp)]
    have hp : (0:ℝ) < (Y+1:ℕ) := by positivity
    have hpp : (0:ℝ) < (Y+1+1:ℕ) := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hpp hp)
    rw [Real.log_div hpp.ne' hp.ne',Nat.cast_add (Y+1) 1,Nat.cast_one,add_div,div_self hp.ne'] at h
    unfold PrimeSieve.harmonic at ih
    rw [Nat.cast_add (Y+1) 1,Nat.cast_one]
    linarith

private theorem pool_floor (N : ℕ) :
    Real.log N ≤ Real.exp (1+2*K)*Real.exp (PrimeSieve.harmonic (pool N)) := by
  have h : Real.log N ≤ Real.log (N+1:ℕ) := by
    rcases Nat.eq_zero_or_pos N with rfl|hN
    · simp
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N)
  have hh := product_harm (S:=Pr N) (T:=Ioc 0 N) (fun p h => (mem_filter.mp h).2)
    (fun n hn => ⟨(mem_Ioc.mp hn).1,fun p hp hd => mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp.pos,(Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2⟩,hp⟩⟩)
  have hs : Pr N ⊆ insert 2 (pool N) := by
    intro p hp
    have := (mem_filter.mp hp).2.two_le
    rcases eq_or_ne p 2 with rfl|h
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_filter.mpr ⟨hp,by omega⟩)
  have hm : PrimeSieve.harmonic (Pr N) ≤ 1+PrimeSieve.harmonic (pool N) := by
    have h₂ : 2 ∉ pool N := by simp [pool]
    refine (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans ?_
    rw [sum_insert h₂]
    unfold PrimeSieve.harmonic
    norm_num
  rw [← Real.exp_add]
  exact h.trans ((harm_floor N).trans (hh.trans (Real.exp_le_exp.mpr (by linarith))))

private theorem log_tends : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- A simultaneous estimate for every cutoff k and every real Y ≥ 1.
With fixed k, choosing Y=(log log N)^3 costs only (log log N)^(3k). -/
theorem count :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ∀ Y : ℝ, 1 ≤ Y →
      (#(few k N):ℝ)*(Real.log N)^2 ≤
        A*#(Pr N)*Y^k*Real.exp (B*(Real.log (Real.log N))^3/Y) := by
  obtain ⟨A,B,hA,hB,h⟩ := random_bound
  let D := Real.exp (1+2*K)
  let U := 12*(1+6*B)^2
  have hD : 0 < D := Real.exp_pos _
  have hU : 0 < U := by unfold U; positivity
  refine ⟨D^2*A,U,by positivity,hU,?_⟩
  filter_upwards [A211384LogCount.mertens,
    (Real.tendsto_log_atTop.comp log_tends).eventually (eventually_ge_atTop 1)] with N hm hl
  intro k Y hY
  let H := PrimeSieve.harmonic (Pr N)
  let L := Real.log (Real.log N)
  change 1 ≤ L at hl
  change H ≤ 6*L at hm
  have hH : 0 ≤ H := sum_nonneg (by intros; positivity)
  have hL : 0 < L := by linarith
  have hY' : 0 < Y := by linarith
  have h₁ : Y⁻¹*(1+B*H)^2*(2*H) ≤ U*L^3/Y := by
    have h₁ : 1+B*H ≤ (1+6*B)*L := by linarith [mul_le_mul_of_nonneg_left hm hB.le]
    have h₂ : 2*H ≤ 12*L := by linarith
    calc
      _ ≤ Y⁻¹*((1+6*B)*L)^2*(12*L) := by gcongr
      _ = _ := by unfold U; ring
  have hh := (h N k Y⁻¹ (by positivity) (inv_le_one_of_one_le₀ hY)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) (by positivity))
  rw [inv_pow, mul_comm (_:ℝ) (Y^k)⁻¹,inv_mul_eq_div,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < Y^k)] at hh
  have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg _) (pool_floor N) 2
  rw [mul_pow,sq (Real.exp (PrimeSieve.harmonic (pool N))),← Real.exp_add,← two_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) #(few k N))).trans ?_
  change _ * (D^2 * _) ≤ _
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg D)).trans (le_of_eq (by ring))

noncomputable def cutoff (c : ℝ) (N : ℕ) :=
  ⌊c*Real.log (Real.log N)/Real.log (Real.log (Real.log N))⌋₊

private theorem growing_bound {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      (#(few (cutoff c N) N):ℝ)/ #(Pr N) ≤ A*(Real.log N)^(-(1-c)/2) := by
  obtain ⟨A,B,hA,hB,h⟩ := count
  let d := (1-c)/2
  let U := (1+B/d)
  have hd : 0 < d := by unfold d; linarith
  have hu : 1 ≤ U := by unfold U; exact le_add_of_nonneg_right (by positivity)
  have hu' : 0 < U := by linarith
  have ht := Real.tendsto_log_atTop.comp log_tends
  have ht' := Real.tendsto_log_atTop.comp ht
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_ge_atTop 2,log_tends.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop 1),ht'.eventually (eventually_gt_atTop 0),
    ht'.eventually (eventually_ge_atTop (c*Real.log U/d))] with N hN h₀ h₁ h₂ h₃ h₄
  let L := Real.log (Real.log N)
  let M := Real.log L
  let k := cutoff c N
  change 1 ≤ L at h₂
  have hL : 0 < L := by linarith
  change 0 < M at h₃
  change c*Real.log U/d ≤ M at h₄
  have h₅ : (k:ℝ)*M ≤ c*L :=
    (le_div_iff₀ h₃).mp (Nat.floor_le (by positivity : 0 ≤ c*L/M))
  have h₆ : (k:ℝ)*Real.log U ≤ d*L := by
    apply le_of_mul_le_mul_left _ hc
    have hx := (div_le_iff₀ hd).mp h₄
    linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left h₅ hd.le]
  have hz : B*L^3/(U*L^2) ≤ d*L := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : B ≤ d*U := by unfold U; field_simp; nlinarith
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ L^3)).trans (le_of_eq (by ring))
  have hx : (U*L^2)^k * Real.exp (B*L^3/(U*L^2)) ≤ (Real.log N)^(-d+2) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,
      Real.log_mul hu'.ne' (by positivity),Real.log_pow,Nat.cast_ofNat,Real.log_rpow h₁]
    change (k:ℝ)*(Real.log U+2*M)+_ ≤ (-d+2)*L
    have he : 4*d = 2-2*c := by unfold d; ring
    linarith [congrArg (fun x : ℝ => x*L) he,mul_nonneg hd.le hL.le]
  have hcount : (#(few k N):ℝ)*(Real.log N)^2 ≤ A* #(Pr N)*(Real.log N)^(-d+2) := by
    refine (hN k (U*L^2) (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ h₂))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hp : 0 < #(Pr N) := card_pos.mpr ⟨2,mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by decide,h₀⟩,Nat.prime_two⟩⟩
  apply (div_le_iff₀ (by exact_mod_cast hp : 0 < (#(Pr N):ℝ))).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Real.log N)^2)
  refine hcount.trans (le_of_eq ?_)
  rw [Real.rpow_add h₁,Real.rpow_two]
  rw [neg_div]
  unfold d
  ring

/-- Almost every prime q≤N has more than c log log N / log log log N
distinct prime factors in a(q²−1), for every 0 < c < 1. -/
theorem growing {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto (fun N : ℕ => (#(few (cutoff c N) N):ℝ)/ #(Pr N)) atTop (𝓝 0) := by
  obtain ⟨A,_,h⟩ := growing_bound hc hc'
  have hlim : Tendsto (fun N : ℕ => A * (Real.log N)^(-(1-c)/2)) atTop (𝓝 0) := by
    rw [neg_div]
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (1-c)/2)).comp log_tends).const_mul A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => by positivity)) h

end A211384Before
