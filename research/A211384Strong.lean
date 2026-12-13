import A211384LogCount
import Mathlib.Data.Nat.Squarefree

/-!
# A uniform sieve for independent families of primes

Test residue zero at all primes and residue one at the primes of a
second family. On odd primes, the second test can also exclude minus
one. This occurs when a fixed factor divides a(p) and a(q), and q²
or another even power of q gives a unit step. Centering the tests
gives exact orthogonality on complete residue systems. A logarithmic
moment bound controls the omitted large products.
-/

namespace A211384Strong
open Finset Filter PrimeSieve
open scoped Topology

/-- Primes in G avoid the stated residue classes for every prime in F. -/
structure Cross (both : Bool) (F G : ℕ → Prop) : Prop where
  source : ∀ {p}, F p → p.Prime
  odd : ∀ {p}, F p → both = true → 2 < p
  target : ∀ {q}, G q → q.Prime
  avoids : ∀ {p q}, F p → G q → ¬ (q%p = 1 ∨ (both = true ∧ q%p = p-1))

def weight (both : Bool) : ℝ := if both then 2 else 1

private structure Rules where
  base : Finset ℕ
  both : Bool
  odd : ∀ p ∈ base, both = true → 2 < p

private theorem pairs {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (f g : ℕ → ℝ) (hf : ∀ x, f x = f (x%a)) (hg : ∀ x, g x = g (x%b)) :
    ∑ x ∈ range (a*b), f x * g x = (∑ x ∈ range a, f x) * ∑ x ∈ range b, g x := by
  rw [sum_mul_sum,← sum_product' (range a) (range b) (fun i j => f i * g j)]
  refine sum_bij (fun x _ => (x%a,x%b)) ?_ ?_ ?_ ?_
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x ha),
      mem_range.mpr (Nat.mod_lt x hb)⟩
  · intro x hx y hy he
    have he' := (Nat.modEq_and_modEq_iff_modEq_mul hc (a:=x) (b:=y)).mp
      ⟨(congrArg Prod.fst he : x%a = y%a),(congrArg Prod.snd he : x%b = y%b)⟩
    exact he'.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨t,hi',hj'⟩ := Nat.chineseRemainder hc i j
    have ht : t%(a*b) ≡ t [MOD a*b] := Nat.mod_mod ..
    have hm : t%(a*b) ≡ i [MOD a] := (ht.of_dvd (dvd_mul_right ..)).trans hi'
    have hm' : t%(a*b) ≡ j [MOD b] := (ht.of_dvd (dvd_mul_left ..)).trans hj'
    exact ⟨t%(a*b),mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb)),Prod.ext
      (Eq.trans hm (Nat.mod_eq_of_lt (mem_range.mp hi)))
      (Eq.trans hm' (Nat.mod_eq_of_lt (mem_range.mp hj)))⟩
  · intro x _
    exact congrArg₂ (· * ·) (hf x) (hg x)

private theorem complete (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p x, f p x = f p (x%p)) :
    ∑ x ∈ range (∏ p ∈ S, p), ∏ p ∈ S, f p x =
      ∏ p ∈ S, ∑ x ∈ range p, f p x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hpr := hp p (mem_insert_self ..)
    have hp' (q : ℕ) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpr (hp' q hq)).mpr (by rintro rfl; contradiction)
    have hm : 0 < ∏ q ∈ S, q := prod_pos (fun q hq => (hp' q hq).pos)
    have hg (x : ℕ) :
        (∏ q ∈ S, f q x) = ∏ q ∈ S, f q (x%(∏ q ∈ S,q)) := by
      apply prod_congr rfl
      intro q hq
      rw [hf q x,hf q (x%(∏ q ∈ S,q)),Nat.mod_mod_of_dvd _ (dvd_prod_of_mem (fun r => r) hq)]
    simp only [prod_insert hn]
    rw [pairs hpr.pos hm hc (f p) (fun x => ∏ q ∈ S, f q x) (hf p) hg,ih hp']

private theorem fragments {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ)
    (hf : ∀ x, f x = f (x%m)) (hb : ∀ x, f x ≤ 1) (N : ℕ) :
    ∑ x ∈ range N, f x ≤ (↑(N/m:ℕ):ℝ) * ∑ x ∈ range m, f x + m := by
  have h (k : ℕ) : ∑ x ∈ range (m*k), f x = (k:ℝ) * ∑ x ∈ range m, f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      congr 1
      apply sum_congr rfl
      intro x hx
      rw [hf (m*k+x),Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hx)]
  conv_lhs => rw [← Nat.div_add_mod N m]
  rw [sum_range_add,h]
  apply add_le_add_right
  have hr := sum_le_card_nsmul (range (N%m)) (fun x => f (m*(N/m)+x)) 1 (fun x _ => hb _)
  rw [nsmul_eq_mul,card_range,mul_one] at hr
  exact hr.trans (by exact_mod_cast (Nat.mod_lt N hm).le)

private def size (S : Finset ℕ) := ∏ p ∈ S, p

private noncomputable def c (B : Rules) (p : ℕ) : ℝ :=
  (if p ∈ B.base then 1 + weight B.both else 1)/(p:ℝ)

private noncomputable def bad (B : Rules) (p x : ℕ) : ℝ :=
  if x%p = 0 ∨ (p ∈ B.base ∧ (x%p = 1 ∨ (B.both = true ∧ x%p = p-1))) then 1 else 0

private noncomputable def test (B : Rules) (p x : ℕ) : ℝ := c B p - bad B p x

private theorem c_bounds (B : Rules) {p : ℕ} (hp : p.Prime) : 0 ≤ c B p ∧ c B p ≤ 1 := by
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₃ (h : p ∈ B.base) (hb : B.both = true) : (3:ℝ) ≤ p := by
    exact_mod_cast B.odd p h hb
  unfold c weight
  split_ifs with h hb <;> exact ⟨by positivity,(div_le_one h₀).mpr (by first | linarith | linarith [h₃ h hb])⟩

private theorem periodic (B : Rules) (p x : ℕ) : test B p x = test B p (x%p) := by
  simp only [test,bad,Nat.mod_mod]

private theorem unit (B : Rules) {p : ℕ} (hp : p.Prime) (x : ℕ) :
    |test B p x| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := c_bounds B hp
  unfold test bad
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private theorem bad_sum (B : Rules) {p : ℕ} (hp : p.Prime) :
    ∑ x ∈ range p, bad B p x = (p:ℝ) * c B p := by
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hb : ∀ x ∈ range p, bad B p x = (if x = 0 then 1 else 0) +
      (if p ∈ B.base then (if x = 1 then 1 else 0) +
        (if B.both = true then (if x = p-1 then 1 else 0) else 0) else 0) := by
    intro x hx
    unfold bad
    rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    have h := B.odd p
    split_ifs <;> simp_all
    omega
  rw [sum_congr rfl hb,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hp.pos)]
  unfold c weight
  by_cases h : p ∈ B.base
  · simp only [ite_eq_left h]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hp.one_lt)]
    by_cases hb : B.both = true
    · simp only [ite_eq_left hb]
      rw [sum_ite_eq',ite_eq_left (mem_range.mpr (show p-1 < p by have := hp.pos; omega))]
      field_simp
      norm_num
    simp only [ite_eq_right hb,sum_const_zero]
    field_simp
    norm_num
  simp only [ite_eq_right h,sum_const_zero,add_zero]
  field_simp

private theorem zero_sum (B : Rules) {p : ℕ} (hp : p.Prime) :
    ∑ x ∈ range p, test B p x = 0 := by
  unfold test
  rw [sum_sub_distrib,bad_sum B hp,sum_const,card_range,nsmul_eq_mul,sub_self]

private theorem square (B : Rules) {p : ℕ} (hp : p.Prime) :
    ∑ x ∈ range p, test B p x * test B p x ≤ (p:ℝ) * c B p := by
  have h (x : ℕ) : test B p x * test B p x =
      (c B p)^2 + (1 - 2*c B p)*bad B p x := by unfold test bad; split_ifs <;> ring
  simp only [h,sum_add_distrib,← mul_sum,bad_sum B hp,sum_const,card_range,nsmul_eq_mul]
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sq_nonneg (c B p))]

private def atoms (Y : ℕ) := ((Pr Y).powerset.filter (fun s => size s ≤ Y^16))

private noncomputable def cost (B : Rules) (S : Finset ℕ) := ∏ p ∈ S, c B p

private noncomputable def score (B : Rules) (Y : ℕ) := ∑ S ∈ atoms Y, cost B S

private noncomputable def chip (B : Rules) (S : Finset ℕ) (x : ℕ) := ∏ p ∈ S, test B p x

private theorem pp {S : Finset ℕ} {Y : ℕ} (h : S ∈ atoms Y) (p : ℕ) (hp : p ∈ S) :
    p.Prime ∧ p ≤ Y :=
  let h₁ := mem_filter.mp (mem_powerset.mp (mem_filter.mp h).1 hp)
  ⟨h₁.2,(mem_Ioc.mp h₁.1).2⟩

private theorem atom_card (Y : ℕ) : #(atoms Y) ≤ Y^16 := by
  have m : Set.MapsTo size ↑(atoms Y) ↑(Ioc 0 (Y^16)) := by
    intro s hs
    exact mem_Ioc.mpr ⟨prod_pos (fun p hp => (pp hs _ hp).1.pos),(mem_filter.mp hs).2⟩
  have i : Set.InjOn size ↑(atoms Y) := by
    intro s hs t ht he
    have h := congrArg Nat.primeFactors he
    unfold size at h
    rw [Nat.primeFactors_prod (fun p hp => (pp hs p hp).1),
      Nat.primeFactors_prod (fun p hp => (pp ht p hp).1)] at h
    exact h
  simpa using card_le_card_of_injOn _ m i

private theorem diagonal (B : Rules) (S T : Finset ℕ)
    (hp : ∀ p ∈ S ∪ T, p.Prime) :
    ∑ x ∈ range (size (S ∪ T)), chip B S x * chip B T x ≤
    if S = T then (size (S ∪ T):ℝ) * cost B S else 0 := by
  by_cases hh : S = T
  · subst T
    rw [union_idempotent,ite_eq_left rfl]
    rw [union_idempotent] at hp
    have h₁ : (∑ x ∈ range (size S), chip B S x * chip B S x) =
        ∏ p ∈ S, ∑ x ∈ range p, test B p x * test B p x := by
      simp only [chip,← prod_mul_distrib]
      exact complete S hp (fun p x => test B p x * test B p x)
        (by intro p x; rw [periodic B p x])
    rw [h₁,size,Nat.cast_prod,cost,← prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p _ => sum_nonneg (fun x _ => mul_self_nonneg _))
      (fun p h => square B (hp _ h))
  rw [ite_eq_right hh]
  let f (V : Finset ℕ) (p x : ℕ) := if p ∈ V then test B p x else 1
  let U := S ∪ T
  have ext (V : Finset ℕ) (hV : V ⊆ U) (x : ℕ) : chip B V x = ∏ p ∈ U, f V p x := by
    unfold f
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hV]
    rfl
  have hz : ∃ p ∈ U, ∑ x ∈ range p, f S p x * f T p x = 0 := by
    by_contra! h
    apply hh
    ext p
    constructor
    · intro hs
      by_contra ht
      have hu : p ∈ U := mem_union_left _ hs
      exact h p hu (by simpa [f,hs,ht] using zero_sum B (hp p hu))
    · intro ht
      by_contra hs
      have hu : p ∈ U := mem_union_right _ ht
      exact h p hu (by simpa [f,hs,ht] using zero_sum B (hp p hu))
  obtain ⟨p,hp',hz⟩ := hz
  have he := complete U hp (fun p x => f S p x * f T p x)
    (by intro p x; unfold f; rw [periodic B p x])
  rw [prod_eq_zero (f:=fun p => ∑ x ∈ range p, f S p x * f T p x) hp' hz] at he
  simp only [ext S subset_union_left,ext T subset_union_right,← prod_mul_distrib]
  exact he.le

private theorem cost_nn (B : Rules) (S : Finset ℕ) : 0 ≤ cost B S :=
  prod_nonneg (by intro p _; unfold c weight; split_ifs <;> positivity)

private theorem energy_pair (B : Rules) {Y : ℕ} (N : ℕ) {S T : Finset ℕ}
    (hs : S ∈ atoms Y) (ht : T ∈ atoms Y) :
    ∑ x ∈ range N, chip B S x * chip B T x ≤
      (if S = T then (N:ℝ) * cost B S else 0) + (Y:ℝ)^32 := by
  let U := S ∪ T
  let m := size U
  have hm (p : ℕ) (h : p ∈ U) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact (pp hs _ h).1
    · exact (pp ht _ h).1
  have hm0 : 0 < m := prod_pos (fun p h => (hm _ h).pos)
  have hmY : m ≤ Y^32 := by
    have h : m = size S * ∏ p ∈ T \ S, p := by
      unfold m U size
      rw [← prod_union disjoint_sdiff_self_right,union_sdiff_self_eq_union]
    have hh := prod_le_prod_of_subset_of_one_le (s:=T \ S)
      (f:=fun p => p) sdiff_subset (fun p h _ => (pp ht _ h).1.one_lt.le)
    rw [h,show Y^32 = Y^16*Y^16 by ring]
    exact Nat.mul_le_mul (mem_filter.mp hs).2 (hh.trans (mem_filter.mp ht).2)
  let f (x : ℕ) := chip B S x * chip B T x
  have hf (x : ℕ) : f x = f (x%m) := by
    have hc (V : Finset ℕ) (hv : V ⊆ U) : chip B V x = chip B V (x%m) := by
      apply prod_congr rfl
      intro p h
      rw [periodic _ _ x,periodic _ _ (x%m),Nat.mod_mod_of_dvd _ (show p ∣ m from dvd_prod_of_mem (fun r => r) (hv h))]
    exact congrArg₂ (· * ·) (hc S subset_union_left) (hc T subset_union_right)
  have hb (x : ℕ) : f x ≤ 1 := by
    have small (V : Finset ℕ) (hv : V ⊆ U) : |chip B V x| ≤ 1 := by
      unfold chip
      rw [abs_prod]
      exact prod_le_one₀ (by intros; positivity) (fun p h => unit B (hm p (hv h)) _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (small S subset_union_left) (by positivity)).trans
      (by rw [one_mul]; exact small T subset_union_right)
  refine (fragments hm0 f hf hb N).trans (add_le_add ?_ (by exact_mod_cast hmY))
  have h₁ := diagonal B S T hm
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (N/m))).trans ?_
  by_cases h : S = T
  · rw [ite_eq_left h,ite_eq_left h,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N m) (cost_nn ..)
  rw [ite_eq_right h,ite_eq_right h,mul_zero]

private theorem energy (B : Rules) (Y N : ℕ) :
    ∑ x ∈ range N, (∑ S ∈ atoms Y, chip B S x)^2 ≤
      (N:ℝ)*score B Y + (Y:ℝ)^64 := by
  have hE : ∑ x ∈ range N, (∑ S ∈ atoms Y, chip B S x)^2 =
      ∑ S ∈ atoms Y, ∑ T ∈ atoms Y, ∑ x ∈ range N, chip B S x * chip B T x := by
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    exact sum_comm
  rw [hE]
  have hj (S : Finset ℕ) (hs : S ∈ atoms Y) :
      ∑ T ∈ atoms Y, ∑ x ∈ range N, chip B S x * chip B T x ≤
      N * cost B S + ((atoms Y).card:ℝ)*Y^32 := by
    refine (sum_le_sum fun T ht => energy_pair B N hs ht).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hs]
  refine (sum_le_sum hj).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have ha : ((atoms Y).card:ℝ) ≤ (Y:ℝ)^16 := by exact_mod_cast atom_card Y
  exact (mul_le_mul ha (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (Y:ℝ)^32))
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

private theorem primes_log (Y : ℕ) (hY : 0 < Y) :
    ∑ p ∈ Pr Y, Real.log p / (p:ℝ) ≤ 2 * Real.log Y := by
  let S := (Pr Y).sigma (fun p => Ioc 0 (Y/p))
  let T := (Ioc 0 Y).sigma (fun n => n.divisors)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1*z.2,z.1⟩
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun z => ArithmeticFunction.vonMangoldt z.2
  have hs : S.image f ⊆ T := by
    intro z hz
    obtain ⟨⟨p,m⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hm⟩ := mem_sigma.mp h
    have hp0 := (mem_filter.mp hp).2.pos
    obtain ⟨hm0,hmy⟩ := mem_Ioc.mp hm
    have hpm := Nat.mul_pos hp0 hm0
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hpm,
      (Nat.mul_le_mul_left p hmy).trans (Nat.mul_div_le ..)⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right ..,hpm.ne'⟩⟩
  have hi : Set.InjOn f ↑S := by
    rintro ⟨p,m⟩ h ⟨q,n⟩ _ he
    have h₁ : p = q := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    subst q
    have h₂ : p*m = p*n := congrArg Sigma.fst he
    have hp := (mem_filter.mp (mem_sigma.mp h).1).2.pos
    rw [Nat.eq_of_mul_eq_mul_left hp h₂]
  have ht := sum_le_sum_of_subset_of_nonneg (f:=g) hs
    (by intros; exact ArithmeticFunction.vonMangoldt_nonneg)
  rw [sum_image hi] at ht
  have hx : ∑ z ∈ T, g z ≤ (Y:ℝ) * Real.log Y := by
    unfold T g
    rw [sum_sigma]
    refine le_trans (sum_le_card_nsmul _ _ (Real.log Y) ?_) ?_
    · intro n hn
      obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
      rw [ArithmeticFunction.vonMangoldt_sum]
      exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hn')
    simp [nsmul_eq_mul]
  have hsrc : ∑ z ∈ S, g (f z) = ∑ p ∈ Pr Y, ((Y/p:ℕ):ℝ) * Real.log p := by
    unfold S f g
    rw [sum_sigma]
    apply sum_congr rfl
    intro p hp
    simp [nsmul_eq_mul,ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [hsrc] at ht
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hY : (0:ℝ) < Y)
  rw [mul_sum]
  have hbound (p : ℕ) (h : p ∈ Pr Y) :
      Y * (Real.log p / (p:ℝ)) ≤ 2 * (((Y/p:ℕ):ℝ) * Real.log p) := by
    have hp := (mem_filter.mp h).2.pos
    have hu := (mem_Ioc.mp (mem_filter.mp h).1).2
    have hle : (Y:ℝ) / p ≤ 2 * ((Y/p:ℕ):ℝ) := by
      apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)).mpr
      have h₁ := Nat.lt_div_mul_add (a:=Y) hp
      have h₂ := Nat.mul_le_mul_right p ((Nat.one_le_div_iff hp).mpr hu)
      rw [one_mul] at h₂
      exact_mod_cast (by rw [mul_assoc]; omega : Y ≤ 2 * (Y/p) * p)
    rw [← mul_div_assoc,mul_comm (Y:ℝ),mul_div_assoc,mul_comm (Real.log p),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg _)
  refine (sum_le_sum hbound).trans ?_
  rw [← mul_sum]
  linarith

private theorem moment (B : Rules) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    (∑ T ∈ S.powerset, cost B T * Real.log (size T)) ≤
      (∑ T ∈ S.powerset, cost B T) * ∑ p ∈ S, c B p * Real.log p := by
  induction S using Finset.induction_on with
  | empty => simp [size]
  | @insert p S h ih =>
    have hp' (q : ℕ) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have hpr := hp p (mem_insert_self ..)
    have hc := (c_bounds B hpr).1
    have he (T : Finset ℕ) (hT : T ∈ S.powerset) :
        cost B (insert p T) * Real.log (size (insert p T)) =
        c B p * (cost B T * Real.log (size T)) + c B p * Real.log p * cost B T := by
      have hne : p ∉ T := fun ht => h (mem_powerset.mp hT ht)
      have hx : 0 < ∏ q ∈ T, q := prod_pos (fun q hq => (hp' q (mem_powerset.mp hT hq)).pos)
      unfold cost size
      rw [prod_insert hne,prod_insert hne,Nat.cast_mul,Real.log_mul
        (by exact_mod_cast hpr.ne_zero) (by exact_mod_cast hx.ne')]
      ring
    have he' (T : Finset ℕ) (hT : T ∈ S.powerset) :
        cost B (insert p T) = c B p * cost B T := by
      exact prod_insert (fun ht => h (mem_powerset.mp hT ht))
    rw [sum_powerset_insert h,sum_powerset_insert h,sum_insert h,
      sum_congr rfl he,sum_congr rfl he',sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
    have ht := ih hp'
    have ht' := mul_le_mul_of_nonneg_left ht hc
    have hs : 0 ≤ ∑ T ∈ S.powerset, cost B T := sum_nonneg (fun _ _ => cost_nn ..)
    linarith [mul_nonneg (mul_nonneg (sq_nonneg (c B p)) (Real.log_natCast_nonneg p)) hs]

private theorem cutoff (B : Rules) {Y : ℕ} (hY : 1 < Y) :
    (∏ p ∈ Pr Y, (1+c B p)) ≤ 2 * score B Y := by
  let R := Pr Y
  let T := R.powerset
  let U := T.filter (fun s => ¬size s ≤ Y^16)
  have h₁ := moment B R (fun p hp => (mem_filter.mp hp).2)
  have h₂ : (∑ p ∈ R, c B p * Real.log p) ≤ 6 * Real.log Y := by
    have hh : ∑ p ∈ R, c B p * Real.log p ≤ ∑ p ∈ R, 3 * (Real.log p / p) := by
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc,← div_mul_eq_mul_div]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
      unfold c
      exact div_le_div_of_nonneg_right (by unfold weight; split_ifs <;> norm_num) (by positivity)
    rw [← mul_sum] at hh
    unfold R at hh ⊢
    linarith [primes_log Y (by omega)]
  have h₃ : (∑ S ∈ U, cost B S) * (16 * Real.log Y) ≤
      ∑ S ∈ T, cost B S * Real.log (size S) := by
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun s => ¬size s ≤ Y^16) T)
       (fun S _ _ => mul_nonneg (cost_nn ..) (Real.log_natCast_nonneg _)))
    apply sum_le_sum
    intro S hS
    apply mul_le_mul_of_nonneg_left _ (cost_nn ..)
    have hs : Y^16 ≤ size S := le_of_not_ge (mem_filter.mp hS).2
    have hy : (0:ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have h := Real.log_le_log (by positivity : (0:ℝ) < (Y:ℝ)^16) (by exact_mod_cast hs : (Y:ℝ)^16 ≤ size S)
    rw [Real.log_pow] at h
    exact_mod_cast h
  have ht : 0 ≤ ∑ S ∈ T, cost B S := sum_nonneg (by intros; exact cost_nn ..)
  have h₄ := h₃.trans (h₁.trans (mul_le_mul_of_nonneg_left h₂ ht))
  have h₅ : (∑ S ∈ U, cost B S) * (8/3) ≤ ∑ S ∈ T, cost B S := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by exact_mod_cast hY : (1:ℝ) < Y))
    linarith
  rw [prod_one_add]
  change (∑ S ∈ T, cost B S) ≤ 2 * score B Y
  have h₆ : score B Y + (∑ S ∈ U, cost B S) = ∑ S ∈ T, cost B S :=
    sum_filter_add_sum_filter_not T (fun s => size s ≤ Y^16) _
  linarith

noncomputable def K := ∑' i : ℕ, 1/(i:ℝ)^2

theorem K_pos : 0 < K := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
    ({1} : Finset ℕ) (by intros; positivity)
  exact lt_of_lt_of_le (by simp) h

private theorem loss {x : ℝ} (hx : 0 ≤ x) : x - x^2 ≤ Real.log (1+x) := by
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1+x))
  rw [Real.log_inv] at hl
  have hh : x-x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by linarith : 0 < 1+x)]
    linarith [pow_nonneg hx 3]
  linarith

private theorem product_lower {Y : ℕ} {B : Rules} (hB : B.base ⊆ Pr Y) :
    Real.exp (PrimeSieve.harmonic (Pr Y) + weight B.both * PrimeSieve.harmonic B.base - 9*K) ≤
      ∏ p ∈ Pr Y, (1+c B p) := by
  have hc (p : ℕ) (hp : p ∈ Pr Y) := (c_bounds B (mem_filter.mp hp).2).1
  have hp : 0 < ∏ p ∈ Pr Y, (1+c B p) :=
    prod_pos fun p h => add_pos_of_pos_of_nonneg zero_lt_one (hc _ h)
  apply (Real.le_log_iff_exp_le hp).mp
  rw [Real.log_prod (fun p h => (add_pos_of_pos_of_nonneg zero_lt_one (hc _ h)).ne')]
  have he : (∑ p ∈ Pr Y, c B p) = PrimeSieve.harmonic (Pr Y) +
      weight B.both * PrimeSieve.harmonic B.base := by
    unfold PrimeSieve.harmonic
    conv_rhs => rhs; rhs; rw [← inter_eq_right.mpr hB,← filter_mem_eq_inter,sum_filter]
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold c
    split_ifs <;> ring
  have hh : ∑ p ∈ Pr Y, (c B p)^2 ≤ 9*K := by
    have hsum : (∑ i ∈ Pr Y, 1/(i:ℝ)^2) ≤ K :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (by intros; positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 9))
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    unfold c
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by unfold weight; split_ifs <;> norm_num) (by positivity)
  have h := sum_le_sum (fun p hp => loss (hc p hp))
  rw [sum_sub_distrib,he] at h
  linarith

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

private noncomputable def w : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' n m := by rw [Nat.cast_mul,mul_inv]

private theorem w_nn (n : ℕ) : 0 ≤ w n := by change 0 ≤ (n:ℝ)⁻¹; positivity

private theorem w_lt {p : ℕ} (hp : p.Prime) : w p < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt : (1:ℝ) < p)

private theorem refined (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1-w p)⁻¹ ≤ Real.exp (PrimeSieve.harmonic S + 2*K) := by
  have hs : (∑ p ∈ S, 1/(p:ℝ)^2) ≤ K :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (by intros; positivity)
  refine le_trans ?_ (Real.exp_le_exp.mpr
    (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) _))
  rw [PrimeSieve.harmonic,mul_sum,← sum_add_distrib,Real.exp_sum]
  have hw (p : ℕ) (hp : p.Prime) : 0 < 1-w p := sub_pos.mpr (w_lt hp)
  refine Finset.prod_le_prod₀ (fun p h => (inv_pos.mpr (hw p (hp p h))).le) ?_
  intro p h
  have h₁ := hw p (hp p h)
  have h₂ : w p ≤ 1/2 := by
    change (p:ℝ)⁻¹ ≤ _
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hp p h).two_le)
  have hi : (1-w p)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ h₁]
    linarith
  have hx := mul_le_mul_of_nonneg_right hi (sq_nonneg (w p))
  have he := inv_mul_cancel₀ h₁.ne'
  rw [mul_sub,mul_one] at he
  have h0 : 1/(p:ℝ) = w p := one_div _
  rw [← one_div_pow,h0]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith [congrArg (fun z => z * w p) he]

theorem product_harm {T S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hT : ∀ n ∈ T, 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    PrimeSieve.harmonic T ≤ Real.exp (PrimeSieve.harmonic S + 2*K) := by
  have hw {p : ℕ} (hp : p.Prime) : ‖w p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (w_nn p)]
    exact w_lt hp
  have he := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hw S).2
  rw [filter_true_of_mem hp] at he
  have hsub : (↑T : Set ℕ) ⊆ Nat.factoredNumbers S := by
    intro n hn
    obtain ⟨hn',hd⟩ := hT n hn
    refine Nat.mem_factoredNumbers.mpr ⟨hn'.ne',?_⟩
    intro p hp
    obtain ⟨hpr,hp⟩ := (Nat.mem_primeFactorsList hn'.ne').mp hp
    exact hd p hpr hp
  have hb := he.summable.sum_le_tsum (T.attach.image (Set.inclusion hsub))
    (fun m _ => w_nn m.val)
  rw [he.tsum_eq,sum_image (Set.inclusion_injective hsub).injOn] at hb
  refine le_trans ?_ (refined S hp)
  rw [PrimeSieve.harmonic,← sum_attach]
  simp only [one_div]
  exact hb

private theorem score_floor {Y : ℕ} (hY : 1 < Y) {B : Rules} (hb : B.base ⊆ Pr Y) :
    Real.log (Y+1:ℕ) * Real.exp (weight B.both * PrimeSieve.harmonic B.base) ≤
      2 * Real.exp (11*K) * score B Y := by
  have hh := product_harm (S:=Pr Y) (T:=Ioc 0 Y) (fun p h => (mem_filter.mp h).2)
    (fun n hn => ⟨(mem_Ioc.mp hn).1,fun p hp hd => mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp.pos,(Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2⟩,hp⟩⟩)
  have hprod := (product_lower hb).trans (cutoff B hY)
  refine (mul_le_mul_of_nonneg_right ((harm_floor Y).trans hh) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,show PrimeSieve.harmonic (Pr Y)+2*K+weight B.both * PrimeSieve.harmonic B.base =
    11*K+(PrimeSieve.harmonic (Pr Y)+weight B.both * PrimeSieve.harmonic B.base-9*K) by ring,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans (le_of_eq (by ring))

private theorem sieve {both : Bool} {F G : ℕ → Prop} [DecidablePred F] [DecidablePred G]
    (hf : Cross both F G) {N Y : ℕ} (hY : 1 < Y) (hN : Y^64 ≤ N) :
    (#(E G N):ℝ)*Real.log (Y+1:ℕ) * Real.exp (weight both * PrimeSieve.harmonic (E F Y)) ≤
      8 * Real.exp (11*K) * N := by
  let B : Rules := ⟨E F Y, both, fun _ h => hf.odd (mem_filter.mp h).2⟩
  let P := E G N \ E G Y
  have hsub : B.base ⊆ Pr Y := by
    intro p h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,hf.source (mem_filter.mp h).2⟩
  have hscore := score_floor (B:=B) hY hsub
  have hpos : 1 ≤ score B Y := by
    have hm : ∅ ∈ atoms Y := mem_filter.mpr
      ⟨mem_powerset.mpr (empty_subset _),by simp only [size,prod_empty]; exact Nat.one_le_pow _ _ (by omega)⟩
    simpa [cost,score] using single_le_sum (f:=cost B) (fun _ _ => cost_nn ..) hm
  have hu : score B Y ≤ (Y:ℝ)^16 := by
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro S hS
      exact prod_le_one₀ (fun p h => (c_bounds B (pp hS _ h).1).1)
        (fun p h => (c_bounds B (pp hS _ h).1).2)
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast atom_card Y
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ Y < p ∧ p < N+1 ∧
      ∀ q ∈ B.base, ¬ (p%q = 1 ∨ (both = true ∧ p%q = q-1)) := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_Ioc.mp h₃
    exact ⟨hf.target h₄,lt_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₅,h⟩,h₄⟩)),
      by omega,fun q hq => hf.avoids (mem_filter.mp hq).2 h₄⟩
  have hyN := (Nat.le_self_pow (by decide : 64 ≠ 0) Y).trans hN
  let f (x : ℕ) := (∑ S ∈ atoms Y, chip B S x)^2
  have he : ∑ x ∈ P, f x = (P.card:ℝ) * score B Y^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hpr,hxy,_,hav⟩ := hp x hx
    unfold f score
    congr 1
    apply sum_congr rfl
    intro S hs
    apply prod_congr rfl
    intro p h
    obtain ⟨hp',hpY⟩ := pp hs p h
    have h₀ : x%p ≠ 0 := by
      intro hh
      have he := (Nat.prime_dvd_prime_iff_eq hp' hpr).mp (Nat.dvd_of_mod_eq_zero hh)
      omega
    have hh : ¬(p ∈ B.base ∧ (x%p = 1 ∨ (B.both = true ∧ x%p = p-1))) :=
      fun hh => hav p hh.1 hh.2
    unfold test bad
    rw [ite_eq_right (not_or_intro h₀ hh),sub_zero]
  have hs : P ⊆ range (N+1) := fun p h => mem_range.mpr (hp _ h).2.2.1
  have hh := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun p _ _ => sq_nonneg _)
  have h₀ := he.ge.trans (hh.trans (energy B Y (N+1)))
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hn' : (Y:ℝ)^64 ≤ N := by exact_mod_cast hN
  rw [Nat.cast_add,Nat.cast_one] at h₀
  have h₁ : (P.card:ℝ) * score B Y ≤ 3*N := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < score B Y)
    linarith [mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ score B Y),
      mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α:=ℝ) N)]
  have h₂ : (#(E G Y):ℝ) * score B Y ≤ N := by
    have hb : (#(E G Y):ℝ) ≤ Y := by exact_mod_cast (show #(E G Y) ≤ Y by simpa [E] using card_filter_le (Ioc 0 Y) G)
    have h₃ := mul_le_mul hb hu (by linarith : 0 ≤ score B Y) (Nat.cast_nonneg (α:=ℝ) Y)
    refine h₃.trans ?_
    rw [← pow_succ']
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 16+1 ≤ 64)).trans hN
  have hcard : (#(E G N):ℝ) = (P.card:ℝ)+ #(E G Y) := by
    exact_mod_cast (card_sdiff_add_card_eq_card (show E G Y ⊆ E G N from
      filter_subset_filter _ (Ioc_subset_Ioc_right hyN))).symm
  change (#(E G N):ℝ) * _ * Real.exp (weight B.both * PrimeSieve.harmonic B.base) ≤ _
  have h₃ := mul_le_mul_of_nonneg_left hscore (Nat.cast_nonneg (α:=ℝ) #(E G N))
  have h₄ : (#(E G N):ℝ) * score B Y ≤ 4*N := by rw [hcard,add_mul]; linarith
  linarith [mul_le_mul_of_nonneg_left h₄ (Real.exp_pos (11*K)).le]

noncomputable def scale (n : ℕ) := (#(Pr n):ℝ) * Real.log n / n

theorem pnt : Tendsto scale atTop (𝓝 1) := by
  unfold scale
  simpa [Pr,Nat.ModEq,Nat.mod_one,Function.comp_def] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (Nat.coprime_one_left 1)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem gap_uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ℕ,
      PrimeSieve.harmonic (Pr ((Y+1)^64)) ≤ PrimeSieve.harmonic (Pr Y) + M := by
  have hm := pnt.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  obtain ⟨A,hA⟩ := eventually_atTop.mp hm
  have hd (N : ℕ) (hN : A ≤ N) (hN' : 1 < N) :
      (#(Pr N):ℝ)*Real.log N ≤ 2*N := by
    exact ((div_lt_iff₀ (by exact_mod_cast (by omega : 0 < N) : (0:ℝ) < N)).mp (hA N hN)).le
  have hf (k : ℕ) (hk : A ≤ k) (hk' : 1 < k) :
      PrimeSieve.harmonic (Pr (2*k)) ≤ PrimeSieve.harmonic (Pr k) + 4 / Real.log k := by
    have h0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk')
    have hs : Pr k ⊆ Pr (2*k) := filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have hu := hd (2*k) (by omega) (by omega)
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log h0
      (show (k:ℝ) ≤ ↑(2*k:ℕ) by exact_mod_cast (by omega : k ≤ 2*k))) (Nat.cast_nonneg (α:=ℝ) #(Pr (2*k)))
    have h₂ : ∑ p ∈ Pr (2*k) \ Pr k, 1/(p:ℝ) ≤ #(Pr (2*k)) * (1/(k:ℝ)) := by
      refine le_trans (sum_le_card_nsmul _ _ (1/(k:ℝ)) ?_) ?_
      · intro p hp
        obtain ⟨hh,hn⟩ := mem_sdiff.mp hp
        obtain ⟨ht,hpr⟩ := mem_filter.mp hh
        have hk : k < p := lt_of_not_ge fun h =>
          hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,h⟩,hpr⟩)
        exact one_div_le_one_div_of_le h0 (by exact_mod_cast hk.le)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) (by positivity)
    have h₃ : (#(Pr (2*k)):ℝ) * (1/(k:ℝ)) ≤ 4 / Real.log k := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ h0 hl]
      push_cast at hu h₁
      linarith
    unfold PrimeSieve.harmonic
    rw [← sum_sdiff hs]
    linarith
  have hstep (Y : ℕ) (hY : A ≤ Y) (hY' : 1 < Y) (j : ℕ) :
      PrimeSieve.harmonic (Pr (2^j*Y)) ≤
        PrimeSieve.harmonic (Pr Y) + j*(4/Real.log Y) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₀ : Y ≤ 2^j*Y := Nat.le_mul_of_pos_left _ (by positivity)
      have h₁ := hf (2^j*Y) (by omega) (by omega)
      have hy : (1:ℝ) < Y := by exact_mod_cast hY'
      have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (Real.log_pos hy)
        (Real.log_le_log (by linarith : (0:ℝ) < Y) (by exact_mod_cast h₀ : (Y:ℝ) ≤ ↑(2^j*Y:ℕ)))
      rw [pow_succ',mul_assoc,Nat.cast_succ]
      linarith
  let L := (A+3)^64
  have hnn (k : ℕ) : 0 ≤ PrimeSieve.harmonic (Pr k) := sum_nonneg (by intros; positivity)
  refine ⟨2000 + PrimeSieve.harmonic (Pr L),by linarith [hnn L],?_⟩
  intro Y
  by_cases hu : A+2 ≤ Y
  · let d := Nat.log 2 Y
    have hY : (1:ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
    have hL := Real.log_pos hY
    have hj : (Y+1)^64 ≤ 2^(64*(d+1))*Y := by
      have hh : Y+1 ≤ 2^(d+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y
      rw [mul_comm 64,pow_mul]
      exact (Nat.pow_le_pow_left hh 64).trans (Nat.le_mul_of_pos_right _ (by omega))
    have h₀ : PrimeSieve.harmonic (Pr ((Y+1)^64)) ≤ PrimeSieve.harmonic (Pr (2^(64*(d+1))*Y)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hj))
        (by intros; positivity)
    have hd : (d:ℝ) * Real.log 2 ≤ Real.log Y := by
      have h := Real.log_le_log (by positivity : (0:ℝ) < 2^d)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0) : (2:ℝ)^d ≤ Y)
      rwa [Real.log_pow] at h
    have h₂ : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num)
      (by exact_mod_cast (by omega : 2 ≤ Y))
    have hterm : (↑(64*(d+1):ℕ):ℝ)*(4/Real.log Y) ≤ 2000 := by
      rw [← mul_div_assoc,div_le_iff₀ hL]
      push_cast
      have := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) d)
      linarith [Real.log_two_gt_d9]
    exact h₀.trans ((hstep _ (by omega) (by omega) _).trans (by linarith [hnn L]))
  have hh : (Y+1)^64 ≤ L := Nat.pow_le_pow_left (by omega) _
  have h₀ : PrimeSieve.harmonic (Pr ((Y+1)^64)) ≤ PrimeSieve.harmonic (Pr L) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hh))
      (by intros; positivity)
  linarith [hnn Y]


/-- A uniform two-family sieve. All primes in G avoid one or both signs
modulo every prime in F, including those outside G. -/
theorem cross_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ both : Bool, ∀ F G : ℕ → Prop, ∀ [DecidablePred F]
      [DecidablePred G], Cross both F G → ∀ N : ℕ,
        (#(E G N):ℝ) * Real.exp (weight both * PrimeSieve.harmonic (E F N)) ≤ C * #(Pr N) := by
  obtain ⟨M,hm,hgap⟩ := gap_uniform
  have hp := pnt.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    ((hp.and (hl.eventually (eventually_ge_atTop 64))).and (eventually_gt_atTop 0))
  let D := 1024 * Real.exp (11*K) * Real.exp (2*M)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D + Real.exp (2*PrimeSieve.harmonic (Pr A)),by positivity,?_⟩
  intro both F G iF iG hf N
  have hw₁ : 0 ≤ weight both := by unfold weight; split_ifs <;> norm_num
  have hw₂ : weight both ≤ 2 := by unfold weight; split_ifs <;> norm_num
  by_cases hN : A ≤ N
  swap
  · have hs : E F N ⊆ Pr N := fun p h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,hf.source (mem_filter.mp h).2⟩
    have ht : E G N ⊆ Pr N := fun p h =>
      mem_filter.mpr ⟨(mem_filter.mp h).1,hf.target (mem_filter.mp h).2⟩
    have hu : Pr N ⊆ Pr A := filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have hh : PrimeSieve.harmonic (E F N) ≤ PrimeSieve.harmonic (Pr A) :=
      sum_le_sum_of_subset_of_nonneg (hs.trans hu) (by intros; positivity)
    have h₁ := mul_le_mul hw₂ hh (show 0 ≤ PrimeSieve.harmonic (E F N) by
      unfold PrimeSieve.harmonic; positivity) (by norm_num)
    rw [mul_comm]
    exact mul_le_mul ((Real.exp_le_exp.mpr h₁).trans (le_add_of_nonneg_left hD))
      (by exact_mod_cast card_le_card ht) (by positivity) (by positivity)
  obtain ⟨⟨hpn,hlN⟩,hN'⟩ := hA N hN
  change 1/2 < (#(Pr N):ℝ)*Real.log N / N at hpn
  change 64 ≤ Real.log N at hlN
  have hpos : (0:ℝ) < N := by exact_mod_cast hN'
  have hp' := (lt_div_iff₀ hpos).mp hpn
  let W := (range (N+1)).filter (fun k => k^64 ≤ N)
  have hw : W.Nonempty := ⟨0, by simp [W]⟩
  let Y := W.max' hw
  have hy : Y^64 ≤ N := (mem_filter.mp (max'_mem _ hw)).2
  have hy' : N < (Y+1)^64 := by
    by_contra! hle
    have hh : Y+1 ≤ N := (Nat.le_self_pow (by decide : 64 ≠ 0) _).trans hle
    have hmem : Y+1 ∈ W := mem_filter.mpr ⟨mem_range.mpr (by omega),hle⟩
    have : Y+1 ≤ Y := le_max' W _ hmem
    omega
  have hlog : Real.log N ≤ 64 * Real.log (Y+1:ℕ) := by
    have h := Real.log_le_log hpos (by exact_mod_cast hy'.le : (N:ℝ) ≤ ((Y+1:ℕ):ℝ)^64)
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h
  have hy2 : 1 < Y := by
    by_contra! h
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < ((Y+1:ℕ):ℝ))
    have hy'' : (Y:ℝ) ≤ 1 := by exact_mod_cast h
    push_cast at hlog hh
    have hlog₂ := Real.log_le_log (by positivity : 0 < (Y:ℝ)+1) (by linarith : (Y:ℝ)+1 ≤ 2)
    linarith [Real.log_two_lt_d9]
  have hs : PrimeSieve.harmonic (E F N) ≤ PrimeSieve.harmonic (E F Y) + M := by
    have hyN := (Nat.le_self_pow (by decide : 64 ≠ 0) Y).trans hy
    have hsub : E F Y ⊆ E F N := filter_subset_filter _ (Ioc_subset_Ioc_right hyN)
    have hpr : Pr Y ⊆ Pr ((Y+1)^64) := filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have hdiff : E F N \ E F Y ⊆ Pr ((Y+1)^64) \ Pr Y := by
      intro p h
      obtain ⟨hx,hn⟩ := mem_sdiff.mp h
      obtain ⟨hu,hf'⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨Ioc_subset_Ioc_right hy'.le hu,hf.source hf'⟩,
        fun hp => hn (mem_filter.mpr ⟨(mem_filter.mp hp).1,hf'⟩)⟩
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hdiff (by intros; positivity)
    have hg := hgap Y
    unfold PrimeSieve.harmonic at hg ⊢
    rw [← sum_sdiff hsub]
    rw [← sum_sdiff hpr] at hg
    linarith
  have hh := sieve hf hy2 hy
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) #(E G N)))
    (Real.exp_pos (weight both * PrimeSieve.harmonic (E F Y))).le
  have h₂ : (#(E G N):ℝ) * Real.log N * Real.exp (weight both * PrimeSieve.harmonic (E F Y)) ≤
      512 * Real.exp (11*K) * N := by linarith
  have h₃ := mul_le_mul_of_nonneg_left hp'.le
    (by positivity : 0 ≤ 1024 * Real.exp (11*K))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (Real.exp_pos (2*PrimeSieve.harmonic (Pr A))).le : D ≤ D + _) (Nat.cast_nonneg (α:=ℝ) #(Pr N)))
  have hs' : weight both * PrimeSieve.harmonic (E F N) ≤
      weight both * PrimeSieve.harmonic (E F Y) + 2*M := by
    have h := mul_le_mul_of_nonneg_left hs hw₁
    rw [mul_add] at h
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hw₂ hm) _)
  have h₄ := Real.exp_le_exp.mpr hs'
  rw [Real.exp_add] at h₄
  refine (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) #(E G N))).trans ?_
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log N)
  unfold D
  have hh' : (#(E G N):ℝ) * Real.log N * Real.exp (weight both * PrimeSieve.harmonic (E F Y)) ≤
      1024 * Real.exp (11*K) * (#(Pr N):ℝ) * Real.log N := by linarith
  linarith [mul_le_mul_of_nonneg_right hh' (Real.exp_pos (2*M)).le]

theorem _root_.PrimeSieve.Independent.cross {F : ℕ → Prop} (hf : Independent F) :
    Cross false F F := by
  refine ⟨hf.prime,by simp,hf.prime,?_⟩
  intro p q hp hq he
  exact hf.avoids hp hq ((he.resolve_right (by simp)).trans
    (Nat.mod_eq_of_lt (hf.prime hp).one_lt).symm)

theorem uniform_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℕ → Prop, ∀ [DecidablePred F], Independent F →
      ∀ N : ℕ, (#(E F N):ℝ) * Real.exp (PrimeSieve.harmonic (E F N)) ≤ C * #(Pr N) := by
  obtain ⟨C,hC,h⟩ := cross_count
  refine ⟨C,hC,?_⟩
  intro F iF hf N
  simpa only [weight,Bool.false_eq_true,ite_false,one_mul] using h false F F hf.cross N

private noncomputable def partialSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n, f p

private noncomputable def delta (n : ℕ) : ℝ := 1/(n:ℝ) - 1/(↑(n+1:ℕ):ℝ)

private theorem parts (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Ioc 0 (n+1), f p * (1/(p:ℝ)) =
    partialSum f (n+1) / (↑(n+1:ℕ):ℝ) +
    ∑ i ∈ range n, partialSum f (i+1) * delta (i+1) := by
  induction n with
  | zero => simp [partialSum,show Ioc 0 1 = ({1} : Finset ℕ) by ext x; simp]
  | succ n ih =>
    have he : Ioc 0 (n+1+1) = insert (n+1+1) (Ioc 0 (n+1)) := by ext x; simp; omega
    have hn : n+1+1 ∉ Ioc 0 (n+1) := by simp
    have hpre : partialSum f (n+1+1) = f (n+1+1) + partialSum f (n+1) := by
      rw [partialSum,he,sum_insert hn,partialSum]
    rw [he,sum_range_succ,sum_insert hn,ih,hpre]
    unfold delta
    ring

private theorem by_parts (f g : ℕ → ℝ) (h : ∀ n, partialSum f n ≤ partialSum g n) (n : ℕ) :
    (∑ p ∈ Ioc 0 n, f p * (1/(p:ℝ))) ≤ ∑ p ∈ Ioc 0 n, g p * (1/(p:ℝ)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [parts,parts]
    refine add_le_add (div_le_div_of_nonneg_right (h _) (by positivity)) ?_
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h _) (by
      unfold delta
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.le_succ _)

private theorem exp_sum (w : ℝ) (F : ℕ → Prop) [DecidablePred F] (n : ℕ) :
    Real.exp (w * PrimeSieve.harmonic (E F n)) ≤ 1 +
      w * ∑ p ∈ E F n, Real.exp (w * PrimeSieve.harmonic (E F p)) * (1/(p:ℝ)) := by
  induction n with
  | zero => simp [E,PrimeSieve.harmonic]
  | succ n ih =>
    have he : E F (n+1) = if F (n+1) then insert (n+1) (E F n) else E F n := by
      unfold E
      rw [show Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) by ext x; simp; omega,filter_insert]
    have hn : n+1 ∉ E F n := by simp [E]
    by_cases hh : F (n+1)
    swap
    · rw [he,ite_eq_right hh]
      exact ih
    rw [ite_eq_left hh] at he
    have ht : PrimeSieve.harmonic (E F (n+1)) =
        1/((n+1:ℕ):ℝ)+PrimeSieve.harmonic (E F n) := by
      rw [he,PrimeSieve.harmonic,sum_insert hn,PrimeSieve.harmonic]
    have hh' := Real.add_one_le_exp (-(w*(1/((n+1:ℕ):ℝ))))
    have hu := mul_le_mul_of_nonneg_left hh' (Real.exp_pos (w * PrimeSieve.harmonic (E F (n+1)))).le
    rw [← Real.exp_add,show w * PrimeSieve.harmonic (E F (n+1)) + -(w*(1/((n+1:ℕ):ℝ))) =
      w * PrimeSieve.harmonic (E F n) by rw [ht]; ring] at hu
    rw [he,sum_insert hn,← he]
    linarith

/-- A bound weighted by the reciprocal mass accumulated in F up to each prime of G. -/
theorem cross_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ both : Bool, ∀ F G : ℕ → Prop, ∀ [DecidablePred F]
      [DecidablePred G], Cross both F G → ∀ N : ℕ,
        (∑ p ∈ E G N, Real.exp (weight both * PrimeSieve.harmonic (E F p)) * (1/(p:ℝ))) ≤
          C * PrimeSieve.harmonic (Pr N) := by
  obtain ⟨C,hC,h⟩ := cross_count
  refine ⟨C,hC,?_⟩
  intro both F G iF iG hf N
  let f (p : ℕ) := if G p then Real.exp (weight both * PrimeSieve.harmonic (E F p)) else 0
  let g (p : ℕ) := if p.Prime then C else 0
  have hfg (n : ℕ) : partialSum f n ≤ partialSum g n := by
    unfold partialSum f g
    rw [← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ C]
    refine le_trans ?_ (h both F G hf n)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hu))
        (by intros; positivity)) (by unfold weight; split_ifs <;> norm_num)
  have hv := by_parts f g hfg N
  unfold f g at hv
  simp only [ite_mul,zero_mul,← sum_filter] at hv
  rw [← mul_sum] at hv
  exact hv

/-- Exponentiation when every prime in a family avoids one or both signs
modulo all the others. -/
theorem cross_exp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ both : Bool, ∀ F : ℕ → Prop, ∀ [DecidablePred F],
      Cross both F F → ∀ N : ℕ, Real.exp (weight both * PrimeSieve.harmonic (E F N)) ≤
        1 + weight both * (C * PrimeSieve.harmonic (Pr N)) := by
  obtain ⟨C,hC,h⟩ := cross_sum
  refine ⟨C,hC,?_⟩
  intro both F iF hf N
  refine (exp_sum _ F N).trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_left (h both F F hf N) (by unfold weight; split_ifs <;> norm_num)

/-- A uniform upper bound on the exponential of the sum of reciprocals.
The constant is independent of both the prime family and the endpoint. -/
theorem uniform_exp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℕ → Prop, ∀ [DecidablePred F], Independent F →
      ∀ N : ℕ, Real.exp (PrimeSieve.harmonic (E F N)) ≤
        1 + C * PrimeSieve.harmonic (Pr N) := by
  obtain ⟨C,hC,h⟩ := cross_exp
  refine ⟨C,hC,?_⟩
  intro F iF hf N
  simpa only [weight,Bool.false_eq_true,ite_false,one_mul] using h false F hf.cross N

open A211384LogCount OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

theorem hereditary {r n d : ℕ} (hr : r.Prime) (h : only r n) (hd : d ∣ n) :
    only r d := by
  obtain ⟨k,he⟩ := h
  obtain ⟨e,_,he'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a d ∣ r^k by rw [← he]; exact term_dvd hd)
  exact ⟨e,he'⟩

theorem prime_mem {r N p : ℕ} (hp : p.Prime) (hN : p ≤ N) (h : only r p) :
    p ∈ insert 2 (E (HasFactor r) N) := by
  by_cases h₂ : p = 2
  · exact mem_insert.mpr (Or.inl h₂)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨k,hk⟩ := h
  have hk' : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk
    have ha : p ≤ a p := PrimeSieve.increasing.id_le _
    omega
  exact mem_insert.mpr (Or.inr (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hp.pos,hN⟩,hp,hp3,by rw [hk]; exact dvd_pow_self _ hk'⟩))

/-- Uniform in the prime base, including bases larger than the endpoint. -/
theorem fixed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N r : ℕ, r.Prime →
      PrimeSieve.harmonic (indices r N) ≤ C * (1 + PrimeSieve.harmonic (Pr N)) := by
  obtain ⟨C,hC,h⟩ := uniform_exp
  let Z := Real.exp (1/2 + 2*K)
  have hZ : 0 < Z := Real.exp_pos _
  refine ⟨Z * (1+C),by positivity,?_⟩
  intro N r hr
  let S := insert 2 (E (HasFactor r) N)
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := by
    rcases mem_insert.mp h with rfl|h
    · decide
    · exact (mem_filter.mp h).2.1
  have hf (n : ℕ) (hn : n ∈ indices r N) :
      0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S := by
    classical
    obtain ⟨ht,he⟩ := mem_filter.mp hn
    obtain ⟨hn',hu⟩ := mem_Ioc.mp ht
    exact ⟨hn',fun p hp hd => prime_mem hp ((Nat.le_of_dvd hn' hd).trans hu) (hereditary hr he hd)⟩
  have h₂ : 2 ∉ E (HasFactor r) N := by
    intro ht
    have := (mem_filter.mp ht).2.2.1
    omega
  refine (product_harm hp hf).trans ?_
  have hh : PrimeSieve.harmonic S + 2*K =
      1/2 + 2*K + PrimeSieve.harmonic (E (HasFactor r) N) := by
    unfold S
    rw [PrimeSieve.harmonic,sum_insert h₂,PrimeSieve.harmonic]
    norm_num
    ring
  rw [hh,Real.exp_add,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hZ.le
  have hh' := h _ (independent_factor hr.one_lt) N
  have hp' : 0 ≤ PrimeSieve.harmonic (Pr N) := sum_nonneg (by intros; positivity)
  linarith

end A211384Strong
