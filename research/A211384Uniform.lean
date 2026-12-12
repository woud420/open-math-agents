import A211384LogCount
import Mathlib.Data.Nat.Squarefree

/-!
# A uniform sieve for independent families of primes

A squarefree product d tests avoidance of the zero residue at its
prime factors. A further prime q in the family tests avoidance of
the residue one. The centered tests have mean zero. Two different
marks on the same product have a small, explicitly bounded correlation.
-/

namespace A211384Uniform
open Finset Filter PrimeSieve
open scoped Topology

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

private noncomputable def test (p q x : ℕ) : ℝ :=
  if q = 0 then 1
  else if q = 1 then (1/(p:ℝ)) - (if x%p = 0 then 1 else 0)
  else (1/(p:ℝ)) - (if x%p = 1 then 1 else 0)

private theorem periodic (p q x : ℕ) : test p q x = test p q (x%p) := by
  simp only [test,Nat.mod_mod]

private theorem unit {p : ℕ} (hp : p.Prime) (q x : ℕ) :
    |test p q x| ≤ 1 := by
  have hx : 1/(p:ℝ) ≤ 1 := by
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    exact (div_le_one (by linarith : (0:ℝ) < p)).mpr hp'
  have h0 : 0 ≤ 1/(p:ℝ) := by positivity
  unfold test
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private theorem test_sum {p i : ℕ} (hp : p.Prime) (hi : i < p) :
    ∑ x ∈ range p, (1/(p:ℝ) - (if x%p = i then 1 else 0)) = 0 := by
  have h : ∑ x ∈ range p, (if x%p = i then (1:ℝ) else 0) = 1 := by
    refine Eq.trans (sum_congr rfl (g:=fun x => if x = i then 1 else 0)
      (fun x hx => by simp only [Nat.mod_eq_of_lt (mem_range.mp hx)])) ?_
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr hi)]
  rw [sum_sub_distrib,h,sum_const,card_range,nsmul_eq_mul]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  field_simp
  ring

private theorem test_pair {p i j : ℕ} (hp : p.Prime) (hi : i < p) (hj : j < p) :
    ∑ x ∈ range p, (1/(p:ℝ) - (if x%p = i then 1 else 0)) *
        (1/(p:ℝ) - (if x%p = j then 1 else 0)) =
      (if i = j then 1 else 0) - 1/(p:ℝ) := by
  let f (x : ℕ) := (1/(p:ℝ) - (if x%p = i then 1 else 0))
  have he : ∑ x ∈ range p, f x * (if x%p = j then 1 else 0) = f j := by
    refine Eq.trans (sum_congr rfl (g:=fun x => if x = j then f x else 0)
      (fun x hx => by simp [Nat.mod_eq_of_lt (mem_range.mp hx)])) ?_
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr hj)]
  have hz : ∑ x ∈ range p, f x = 0 := test_sum hp hi
  simp only [mul_sub (1/(p:ℝ) - _),sum_sub_distrib,← sum_mul]
  rw [he,← sum_sub_distrib,hz]
  simp only [f,Nat.mod_eq_of_lt hj,eq_comm (a:=j)]
  ring

private theorem closed {p : ℕ} (hp : p.Prime) (u v : ℕ) (hu : u ≤ 2) (hv : v ≤ 2)
    (hn : u ≠ 0 ∨ v ≠ 0) :
    (∑ x ∈ range p, test p u x * test p v x) =
      if u = 0 ∨ v = 0 then 0 else if u = v then 1 - 1/(p:ℝ) else -(1/(p:ℝ)) := by
  have h0 := test_sum hp hp.pos
  have h1 := test_sum hp hp.one_lt
  have h00 := test_pair hp hp.pos hp.pos
  have h01 := test_pair hp hp.pos hp.one_lt
  have h10 := test_pair hp hp.one_lt hp.pos
  have h11 := test_pair hp hp.one_lt hp.one_lt
  interval_cases u <;> interval_cases v <;> simp [test] at * <;> assumption

/-- The marked prime q is excluded from S. -/
private def kind (S : Finset ℕ) (q p : ℕ) : ℕ := if p = q then 2 else if p ∈ S then 1 else 0

private noncomputable def chip (S : Finset ℕ) (q x : ℕ) :=
  ∏ p ∈ insert q S, test p (kind S q p) x

private theorem chip_join (S : Finset ℕ) (q x : ℕ) (U : Finset ℕ) (hu : insert q S ⊆ U) :
    chip S q x = ∏ p ∈ U, test p (kind S q p) x := by
  apply prod_subset hu
  intro p _ hp
  simp [mem_insert] at hp
  simp [kind,hp.1,hp.2,test]

private theorem kind_nonzero {p q : ℕ} {S : Finset ℕ} :
    kind S q p ≠ 0 ↔ p ∈ insert q S := by
  simp only [kind,mem_insert]
  split_ifs <;> simp_all

private theorem diagonal {S T : Finset ℕ} {q r : ℕ} (hq : q ∉ S) (hr : r ∉ T)
    (hp : ∀ p ∈ insert q S ∪ insert r T, p.Prime) :
    let U := insert q S ∪ insert r T
    ∑ x ∈ range (∏ p ∈ U, p), chip S q x * chip T r x ≤
      if S = T ∧ q = r then 1 else if insert q S = insert r T then 1/((q:ℝ)*r) else 0 := by
  let U := insert q S ∪ insert r T
  let M (p : ℕ) := ∑ x ∈ range p, test p (kind S q p) x * test p (kind T r p) x
  have hM (p : ℕ) (h : p ∈ U) := closed (hp p h) (kind S q p) (kind T r p)
    (by unfold kind; split_ifs <;> decide) (by unfold kind; split_ifs <;> decide)
    (by simpa only [kind_nonzero] using mem_union.mp h)
  have hn (p : ℕ) (h : p ∈ U) : |M p| ≤ 1 := by
    have h₂ : (1:ℝ) ≤ p := by exact_mod_cast (hp p h).one_lt.le
    have hu := (div_le_one (by linarith : (0:ℝ) < p)).mpr h₂
    have hl : 0 ≤ 1/(p:ℝ) := by positivity
    unfold M
    rw [hM p h,abs_le]
    split_ifs <;> constructor <;> linarith
  have he : (∑ x ∈ range (∏ p ∈ U, p), chip S q x * chip T r x) = ∏ p ∈ U, M p := by
    refine Eq.trans (sum_congr rfl (g:=fun x => ∏ p ∈ U,
      test p (kind S q p) x * test p (kind T r p) x) ?_)
      (complete U hp (fun p x => test p (kind S q p) x * test p (kind T r p) x)
        (by intro p x; rw [periodic p (kind S q p) x,periodic p (kind T r p) x]))
    intro x _
    rw [chip_join S q x U subset_union_left,chip_join T r x U subset_union_right,
      prod_mul_distrib]
  have small (V : Finset ℕ) (hV : V ⊆ U) : |∏ p ∈ V, M p| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (by intros; positivity) (fun p h => hn p (hV h))
  dsimp only
  rw [he]
  by_cases hall : S = T ∧ q = r
  · rw [ite_eq_left hall]
    exact (le_abs_self _).trans (small U (Subset.refl _))
  rw [ite_eq_right hall]
  by_cases hu : insert q S = insert r T
  · rw [ite_eq_left hu]
    have hqr : q ≠ r := by
      intro h
      subst r
      have he := congrArg (fun s => s.erase q) hu
      simp only [erase_insert hq,erase_insert hr] at he
      exact hall ⟨he,rfl⟩
    have hqU : q ∈ U := mem_union_left _ (mem_insert_self ..)
    have hrU : r ∈ U := mem_union_right _ (mem_insert_self ..)
    have hqT : q ∈ T := (mem_insert.mp (hu ▸ mem_insert_self q S : q ∈ insert r T)).resolve_left hqr
    have hrS : r ∈ S := (mem_insert.mp (hu.symm ▸ mem_insert_self r T : r ∈ insert q S)).resolve_left hqr.symm
    have hqM : M q = -(1/(q:ℝ)) := by unfold M; rw [hM q hqU]; simp [kind,hqr,hqT]
    have hrM : M r = -(1/(r:ℝ)) := by unfold M; rw [hM r hrU]; simp [kind,hqr.symm,hrS]
    have hs := (le_abs_self _).trans (small ((U.erase q).erase r)
      ((erase_subset ..).trans (erase_subset ..)))
    rw [← mul_prod_erase _ M hqU,← mul_prod_erase _ M (mem_erase.mpr ⟨hqr.symm,hrU⟩),
      hqM,hrM,← mul_assoc,neg_mul_neg,div_mul_div_comm,one_mul]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (by rw [mul_one])
  rw [ite_eq_right hu]
  have hex : ∃ p ∈ U, M p = 0 := by
    by_contra! h
    apply hu
    ext p
    have hh (hp : p ∈ U) : kind S q p ≠ 0 ∧ kind T r p ≠ 0 := by
      have hf := h p hp
      unfold M at hf
      rw [hM p hp] at hf
      by_contra! hb
      exact hf (ite_eq_left (by tauto))
    constructor
    · intro ht
      exact kind_nonzero.mp (hh (mem_union_left _ ht)).2
    · intro ht
      exact kind_nonzero.mp (hh (mem_union_right _ ht)).1
  obtain ⟨p,hp,hz⟩ := hex
  exact (prod_eq_zero hp hz).le

private def atoms (B : Finset ℕ) (Y : ℕ) : Finset (Finset ℕ × ℕ) :=
  let R := (Ioc 0 Y).filter Squarefree
  ((R.image Nat.primeFactors) ×ˢ B).filter (fun z => z.2 ∉ z.1)

private def roots (z : Finset ℕ × ℕ) := insert z.2 z.1

private def norm (z : Finset ℕ × ℕ) := ∏ p ∈ roots z, p

private noncomputable def cost (z : Finset ℕ × ℕ) := 1/(norm z:ℝ)

private theorem atom {Y : ℕ} {B : Finset ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ p ≤ Y) {z : Finset ℕ × ℕ} (hz : z ∈ atoms B Y) :
    z.2 ∉ z.1 ∧ z.2 ∈ B ∧ (∀ p ∈ roots z, p.Prime ∧ p ≤ Y) ∧
    0 < norm z ∧ norm z ≤ Y^2 := by
  obtain ⟨hm,hn⟩ := mem_filter.mp hz
  obtain ⟨hd,hq⟩ := mem_product.mp hm
  obtain ⟨d,hd,he⟩ := mem_image.mp hd
  obtain ⟨hl,hs⟩ := mem_filter.mp hd
  obtain ⟨hd0,hdy⟩ := mem_Ioc.mp hl
  obtain ⟨hp,hpy⟩ := hB z.2 hq
  have hprod : norm z = z.2*d := by
    unfold norm roots
    rw [prod_insert hn,← he,Nat.prod_primeFactors_of_squarefree hs]
  refine ⟨hn,hq,?_,by rw [hprod]; exact Nat.mul_pos hp.pos hd0,
    by rw [hprod,sq]; exact Nat.mul_le_mul hpy hdy⟩
  intro p h
  rcases mem_insert.mp h with heq|hm
  · exact heq.symm ▸ hB _ hq
  rw [← he] at hm
  obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hm
  exact ⟨hpr,(Nat.le_of_dvd hd0 hdiv).trans hdy⟩

private theorem atom_card (Y : ℕ) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime ∧ p ≤ Y) :
    #(atoms B Y) ≤ Y^2 := by
  have hb : #B ≤ Y := by
    have h : B ⊆ Ioc 0 Y := fun p hp => mem_Ioc.mpr ⟨(hB _ hp).1.pos,(hB _ hp).2⟩
    simpa using card_le_card h
  unfold atoms
  refine (card_filter_le ..).trans ?_
  rw [card_product,sq]
  exact Nat.mul_le_mul (card_image_le.trans (by simpa [E] using card_filter_le (Ioc 0 Y) Squarefree)) hb

private noncomputable def score (B : Finset ℕ) (Y : ℕ) := ∑ z ∈ atoms B Y, cost z

private theorem weight_at {Y : ℕ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≤ Y)
    {x : ℕ} (hx : x.Prime) (hxY : Y < x) (avoid : ∀ q ∈ B, ¬ x ≡ 1 [MOD q])
    {z : Finset ℕ × ℕ} (hz : z ∈ atoms B Y) : chip z.1 z.2 x = cost z := by
  obtain ⟨hn,hq,hp,_⟩ := atom hB hz
  unfold chip cost norm
  rw [Nat.cast_prod,one_div,← prod_inv_distrib]
  apply prod_congr rfl
  intro p h
  obtain ⟨hpr,hpy⟩ := hp _ h
  have h₀ : x%p ≠ 0 := by
    intro hh
    have he := (Nat.prime_dvd_prime_iff_eq hpr hx).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have h₁ : x%z.2 ≠ 1 := by
    intro he
    apply avoid z.2 hq
    exact he.trans (Nat.mod_eq_of_lt (hB _ hq).1.one_lt).symm
  rcases mem_insert.mp h with he|hm
  · subst p
    simp [kind,test,h₁,one_div]
  · have hne : p ≠ z.2 := by rintro rfl; contradiction
    simp [kind,test,h₀,hne,hm,one_div]

private theorem energy_pair {Y : ℕ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≤ Y)
    (N : ℕ) {z w : Finset ℕ × ℕ} (hz : z ∈ atoms B Y) (hw : w ∈ atoms B Y) :
    ∑ x ∈ range N, chip z.1 z.2 x * chip w.1 w.2 x ≤
      (N:ℝ)*cost z * ((if z = w then 1 else 0) +
        (if roots z = roots w then 1/((z.2:ℝ)*w.2) else 0)) + (Y:ℝ)^4 := by
  obtain ⟨hz',_,hp,hz0,hzY⟩ := atom hB hz
  obtain ⟨hw',_,hp',hw0,hwY⟩ := atom hB hw
  let U := roots z ∪ roots w
  let m := ∏ p ∈ U, p
  have hm (p : ℕ) (h : p ∈ U) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact (hp _ h).1
    · exact (hp' _ h).1
  have hm0 : 0 < m := prod_pos (fun p h => (hm _ h).pos)
  have hmY : m ≤ Y^4 := by
    have h : m = norm z * ∏ p ∈ roots w \ roots z, p := by
      unfold m U norm
      rw [← prod_union disjoint_sdiff_self_right,union_sdiff_self_eq_union]
    have hh := prod_le_prod_of_subset_of_one_le (s:=roots w \ roots z)
      (f:=fun p => p) sdiff_subset (fun p ht _ => (hp' _ ht).1.one_lt.le)
    rw [h,show Y^4 = Y^2*Y^2 by ring]
    exact Nat.mul_le_mul hzY (hh.trans hwY)
  have hnm : norm z ≤ m := prod_le_prod_of_subset_of_one_le subset_union_left
    (fun p h _ => (hm p h).one_lt.le)
  let f (x : ℕ) := chip z.1 z.2 x * chip w.1 w.2 x
  have hf (x : ℕ) : f x = f (x%m) := by
    have hc (a : Finset ℕ × ℕ) (hs : roots a ⊆ U) :
        chip a.1 a.2 x = chip a.1 a.2 (x%m) := by
      apply prod_congr rfl
      intro p h
      rw [periodic _ _ x,periodic _ _ (x%m),
        Nat.mod_mod_of_dvd _ (dvd_prod_of_mem (fun r => r) (hs h))]
    exact congrArg₂ (· * ·) (hc z subset_union_left) (hc w subset_union_right)
  have hb (x : ℕ) : f x ≤ 1 := by
    have small (a : Finset ℕ × ℕ) (hs : roots a ⊆ U) : |chip a.1 a.2 x| ≤ 1 := by
      unfold chip
      rw [abs_prod]
      exact prod_le_one₀ (by intros; positivity) (fun p h => unit (hm p (hs h)) _ _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (small z subset_union_left) (by positivity)).trans
      (by rw [one_mul]; exact small w subset_union_right)
  refine (fragments hm0 f hf hb N).trans (add_le_add ?_ (by exact_mod_cast hmY))
  have h1 := diagonal hz' hw' hm
  have h2 : ∑ x ∈ range m, f x ≤ (if z = w then (1:ℝ) else 0) +
        (if roots z = roots w then 1/((z.2:ℝ)*w.2) else 0) := by
    refine h1.trans ?_
    simp only [roots,Prod.ext_iff]
    by_cases hg : z.1 = w.1 ∧ z.2 = w.2
    · simp only [ite_eq_left hg]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    · simp only [ite_eq_right hg,zero_add]
      exact le_rfl
  have h3 : ((N/m:ℕ):ℝ) ≤ (N:ℝ)*cost z := by
    unfold cost
    rw [← mul_div_assoc,mul_one]
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hz0) (by exact_mod_cast hnm))
  exact (mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ (N/m:ℕ))).trans
    (mul_le_mul_of_nonneg_right h3 (by split_ifs <;> positivity))

private noncomputable def K := ∑' i : ℕ, 1/(i:ℝ)^2

private theorem diagonal_sum {Y : ℕ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≤ Y) :
    ∑ z ∈ atoms B Y, ∑ w ∈ atoms B Y,
      cost z * (if roots z = roots w then 1/((z.2:ℝ)*w.2) else 0)
        ≤ K * score B Y := by
  let A := atoms B Y
  let G (z w : Finset ℕ × ℕ) :=
    cost z * (if roots z = roots w then 1/((z.2:ℝ)*w.2) else 0)
  let H (z w : Finset ℕ × ℕ) :=
    cost z * (if roots z = roots w then 1/(w.2:ℝ)^2 else 0)
  have row (z : Finset ℕ × ℕ) : ∑ w ∈ A, H z w ≤ K * cost z := by
    unfold H
    rw [← mul_sum,← sum_filter,mul_comm K]
    apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
    let R := A.filter (fun w => roots z = roots w)
    have hinj : Set.InjOn (fun x : Finset ℕ × ℕ => x.2) ↑R := by
      intro x hx y hy he
      change x.2 = y.2 at he
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      have h := congrArg (fun s => s.erase x.2) (hx'.symm.trans hy')
      change (insert x.2 x.1).erase x.2 = (insert y.2 y.1).erase x.2 at h
      rw [erase_insert (atom hB hx).1,he,erase_insert (atom hB hy).1] at h
      exact Prod.ext h he
    have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
      (R.image Prod.snd) (by intros; positivity)
    rw [sum_image hinj] at hs
    exact hs
  have cmp (z w : Finset ℕ × ℕ) (hz : z ∈ A) (hw : w ∈ A) :
      2*G z w ≤ H z w + H w z := by
    by_cases he : roots z = roots w
    · have he' : cost z = cost w := by unfold cost norm; rw [he]
      have hz' : 0 < (z.2:ℝ) := by exact_mod_cast (hB _ (atom hB hz).2.1).1.pos
      have hw' : 0 < (w.2:ℝ) := by exact_mod_cast (hB _ (atom hB hw).2.1).1.pos
      simp only [G,H,ite_eq_left he,ite_eq_left he.symm,← he']
      rw [mul_left_comm,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
      field_simp
      nlinarith [sq_nonneg ((z.2:ℝ)-w.2)]
    · simp [G,H,he,Ne.symm he]
  have hg : 2*(∑ z ∈ A, ∑ w ∈ A, G z w) ≤
      (∑ z ∈ A, ∑ w ∈ A, H z w) + ∑ z ∈ A, ∑ w ∈ A, H w z := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun w hw => cmp z w hz hw
  rw [sum_comm (f:=fun z w => H w z)] at hg
  have hr := sum_le_sum (s:=A) (fun z _ => row z)
  rw [← mul_sum] at hr
  change ∑ z ∈ A, ∑ w ∈ A, G z w ≤ K * ∑ z ∈ A, cost z
  linarith

private theorem energy {Y : ℕ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≤ Y)
    (N : ℕ) :
    ∑ x ∈ range N, (∑ z ∈ atoms B Y, chip z.1 z.2 x)^2 ≤
      (N:ℝ)*(1+K)*score B Y + (Y:ℝ)^8 := by
  let A := atoms B Y
  let D (z w : Finset ℕ × ℕ) := cost z *
    (if roots z = roots w then 1/((z.2:ℝ)*w.2) else 0)
  let Q (z : Finset ℕ × ℕ) (x : ℕ) := chip z.1 z.2 x
  have hE : ∑ x ∈ range N, (∑ z ∈ A, Q z x)^2 =
      ∑ z ∈ A, ∑ w ∈ A, ∑ x ∈ range N, Q z x * Q w x := by
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    exact sum_comm
  rw [hE]
  have hj (z : Finset ℕ × ℕ) (hz : z ∈ A) :
      ∑ w ∈ A, ∑ x ∈ range N, Q z x * Q w x ≤
      N * cost z + N * ∑ w ∈ A, D z w + (A.card:ℝ)*Y^4 := by
    calc
      _ ≤ ∑ w ∈ A, ((if z = w then (N:ℝ)*cost z else 0) + N*D z w + Y^4) := by
        apply sum_le_sum
        intro w hw
        refine (energy_pair hB N hz hw).trans (le_of_eq ?_)
        unfold D
        split_ifs <;> ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
        simp [hz]
  refine (sum_le_sum hj).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · have hd : ∑ z ∈ A, ∑ w ∈ A, D z w ≤ K * score B Y := diagonal_sum hB
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) N)) _).trans
      (le_of_eq (by change (N:ℝ)*score B Y + _ = _; ring))
  · have ha : (A.card:ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast atom_card Y B hB
    exact (mul_le_mul ha (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (Y:ℝ)^4))
      (by positivity) (by positivity)).trans (le_of_eq (by ring))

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

private def sqfree (Y : ℕ) := (Ioc 0 Y).filter Squarefree

private theorem sf_lower (Y : ℕ) :
    Real.log (Y+1:ℕ) ≤ K * PrimeSieve.harmonic (sqfree Y) := by
  refine (harm_floor Y).trans ?_
  let E := Ioc 0 Y
  let T := E ×ˢ sqfree Y
  let f (u : ℕ × ℕ) := u.1^2 * u.2
  have hs : E ⊆ T.image f := by
    intro x hx
    obtain ⟨x0,xY⟩ := mem_Ioc.mp hx
    obtain ⟨e,d,he,hd⟩ := exists_sq_mul_squarefree x
    have hep : 0 < e := by by_contra! h; rw [show e = 0 by omega] at he; simp at he; omega
    have hdp : 0 < d := by by_contra! h; rw [show d = 0 by omega] at he; simp at he; omega
    have h₁ : e ∣ x := by rw [← he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    have h₂ : d ∣ x := by rw [← he]; exact dvd_mul_left ..
    exact mem_image.mpr ⟨(e,d),mem_product.mpr
      ⟨mem_Ioc.mpr ⟨hep,(Nat.le_of_dvd x0 h₁).trans xY⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hdp,(Nat.le_of_dvd x0 h₂).trans xY⟩,hd⟩⟩,he⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => 1/(x:ℝ)) hs (by intros; positivity)
  have h2 := sum_image_le_of_nonneg (s:=T) (g:=f) (f:=fun x : ℕ => 1/(x:ℝ)) (by intros; positivity)
  refine (h1.trans h2).trans ?_
  rw [sum_product]
  have hz : (∑ i ∈ E, 1/(i:ℝ)^2) ≤ K :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum E (by intros; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz
    (by unfold PrimeSieve.harmonic; positivity : 0 ≤ PrimeSieve.harmonic (sqfree Y)))
  rw [PrimeSieve.harmonic,sum_mul_sum]
  exact le_of_eq (sum_congr rfl fun m _ => sum_congr rfl fun d _ => by simp [f,one_div,mul_comm])

private theorem score_lower {Y : ℕ} {B : Finset ℕ} :
    PrimeSieve.harmonic (sqfree Y) * PrimeSieve.harmonic B
      ≤ score B Y + K * PrimeSieve.harmonic (sqfree Y) := by
  let V := sqfree Y
  let T := V ×ˢ B
  let J := T.filter (fun z => z.2 ∉ z.1.primeFactors)
  let f (z : ℕ × ℕ) := (z.1.primeFactors,z.2)
  let W (z : ℕ × ℕ) := (1/(z.1:ℝ)) * (1/(z.2:ℝ))
  have sub : J.image f ⊆ atoms B Y := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨h,hne⟩ := mem_filter.mp hz
    obtain ⟨hs,hb⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hs,hb⟩,hne⟩
  have hinj : Set.InjOn f ↑J := by
    intro x hx y hy he
    have hx' := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2
    have hy' := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).2
    have he' : x.1.primeFactors = y.1.primeFactors := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    refine Prod.ext ?_ h₂
    rw [← Nat.prod_primeFactors_of_squarefree hx',he',Nat.prod_primeFactors_of_squarefree hy']
  have hyes : ∑ z ∈ J, W z ≤ score B Y := by
    have hh := sum_le_sum_of_subset_of_nonneg (f:=cost) sub (by intros; unfold cost; positivity)
    rw [sum_image hinj] at hh
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
    intro z hz
    have hx := (mem_filter.mp (mem_product.mp (mem_filter.mp hz).1).1).2
    change (1/(z.1:ℝ)) * (1/(z.2:ℝ)) =
      1/((↑(∏ p ∈ insert z.2 z.1.primeFactors,p):ℝ))
    rw [prod_insert (mem_filter.mp hz).2,Nat.prod_primeFactors_of_squarefree hx,Nat.cast_mul,
      div_mul_div_comm,one_mul,mul_comm]
  have hno : ∑ z ∈ T with ¬ z.2 ∉ z.1.primeFactors, W z ≤ K * PrimeSieve.harmonic V := by
    let A := T.filter (fun z => ¬ z.2 ∉ z.1.primeFactors)
    let g (z : ℕ × ℕ) := (z.1/z.2,z.2)
    have data (z : ℕ × ℕ) (hz : z ∈ A) :
        z.1 = z.1/z.2 * z.2 ∧ g z ∈ T := by
      obtain ⟨ht,hd⟩ := mem_filter.mp hz
      obtain ⟨hs,hb⟩ := mem_product.mp ht
      obtain ⟨hy,hsq⟩ := mem_filter.mp hs
      obtain ⟨hx0,hxy⟩ := mem_Ioc.mp hy
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (not_not.mp hd)
      exact ⟨(Nat.div_mul_cancel hd).symm,mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx0 hd) hp.pos,
          (Nat.div_le_self ..).trans hxy⟩,hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)⟩,hb⟩⟩
    have hsub : A.image g ⊆ T := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      exact (data z hz).2
    have hgi : Set.InjOn g ↑A := by
      intro x hx y hy he
      have hx' := (data x hx).1
      have hy' := (data y hy).1
      have h₂ := congrArg Prod.snd he
      refine Prod.ext ?_ h₂
      exact hx'.trans ((congrArg (fun z : ℕ × ℕ => z.1 * z.2) he).trans hy'.symm)
    let R (z : ℕ × ℕ) := 1/(z.1:ℝ) * (1/(z.2:ℝ)^2)
    have hb := sum_le_sum_of_subset_of_nonneg (f:=R) hsub (by intros; unfold R; positivity)
    rw [sum_image hgi] at hb
    have he : ∑ z ∈ A, W z = ∑ z ∈ A, R (g z) := by
      apply sum_congr rfl
      intro z hz
      change 1/(z.1:ℝ) * (1/(z.2:ℝ)) = 1/((z.1/z.2:ℕ):ℝ) * (1/(z.2:ℝ)^2)
      conv_lhs => rw [(data z hz).1,Nat.cast_mul]
      simp only [one_div,mul_inv]
      ring
    refine he.le.trans (hb.trans ?_)
    have hk : (∑ q ∈ B, 1/(q:ℝ)^2) ≤ K :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum B (by intros; positivity)
    rw [mul_comm K]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by unfold PrimeSieve.harmonic; positivity))
    unfold T
    rw [sum_product,PrimeSieve.harmonic,sum_mul_sum]
  have htot : ∑ z ∈ T, W z = PrimeSieve.harmonic V * PrimeSieve.harmonic B := by
    unfold T
    rw [sum_product,PrimeSieve.harmonic,PrimeSieve.harmonic,sum_mul_sum]
  rw [← htot,← sum_filter_add_sum_filter_not T (fun z => z.2 ∉ z.1.primeFactors)]
  exact add_le_add hyes hno

private theorem K_pos : 0 < K := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
    ({1} : Finset ℕ) (by intros; positivity)
  exact lt_of_lt_of_le (by simp) h

private theorem sieve {Y : ℕ} {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ p ≤ Y)
    (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y < p ∧ p < N ∧
      ∀ q ∈ B, ¬ p ≡ 1 [MOD q]) :
    (P.card:ℝ) * score B Y ^ 2 ≤ (N:ℝ)*(1+K)*score B Y + (Y:ℝ)^8 := by
  let f (x : ℕ) := (∑ z ∈ atoms B Y, chip z.1 z.2 x)^2
  have hs : P ⊆ range N := fun p h => mem_range.mpr (hP p h).2.2.1
  have hh := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun p _ _ => sq_nonneg _)
  have he : ∑ p ∈ P, f p = (P.card:ℝ) * score B Y ^ 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro p h
    obtain ⟨hp,hpY,_,ha⟩ := hP p h
    unfold f score
    rw [sum_congr rfl (fun z hz => weight_at hB hp hpY ha hz)]
  exact he.ge.trans (hh.trans (energy hB N))

private theorem score_floor {Y : ℕ} {B : Finset ℕ}
    (h : K ≤ PrimeSieve.harmonic B) :
    Real.log (Y+1:ℕ) * (PrimeSieve.harmonic B - K) ≤ K * score B Y := by
  have h₁ := mul_le_mul_of_nonneg_right (sf_lower Y) (sub_nonneg.mpr h)
  refine h₁.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [score_lower (B:=B) (Y:=Y)]) K_pos.le

private theorem cap {F : ℕ → Prop} [DecidablePred F] (hf : Independent F)
    {N Y : ℕ} (hY : 1 < Y) (hN : Y^8 ≤ N)
    (hB : 2*K ≤ PrimeSieve.harmonic (E F Y)) (hl : 1 ≤ Real.log (Y+1:ℕ)) :
    ((#(E F N) - #(E F Y):ℕ):ℝ) * Real.log (Y+1:ℕ) *
       PrimeSieve.harmonic (E F Y) ≤ 4*K*(2+K)*N := by
  let B := E F Y
  let P := E F N \ B
  have hb (q : ℕ) (h : q ∈ B) : q.Prime ∧ q ≤ Y :=
    ⟨hf.prime (mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ Y < p ∧ p < N+1 ∧ ∀ q ∈ B, ¬ p ≡ 1 [MOD q] := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_Ioc.mp h₃
    exact ⟨hf.prime h₄,lt_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₅,h⟩,h₄⟩)),
      by omega,fun q hq => hf.avoids (mem_filter.mp hq).2 h₄⟩
  have hN' : Y ≤ N := (Nat.le_self_pow (by decide) Y).trans hN
  have hsub : B ⊆ E F N := filter_subset_filter _ (Ioc_subset_Ioc_right hN')
  rw [← card_sdiff_of_subset hsub]
  change (P.card:ℝ) * _ * PrimeSieve.harmonic B ≤ _
  change 2*K ≤ PrimeSieve.harmonic B at hB
  have h₁ := score_floor (Y:=Y) (by linarith [K_pos] : K ≤ PrimeSieve.harmonic B)
  have h₂ : 1 ≤ score B Y := by
    apply le_of_mul_le_mul_left _ K_pos
    have h₀ := mul_le_mul hl (by linarith : K ≤ PrimeSieve.harmonic B-K) K_pos.le
      (by linarith : 0 ≤ Real.log (Y+1:ℕ))
    linarith
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h₃ := sieve hb (N+1) P hp
  have h₄ : (Y:ℝ)^8 ≤ N := by exact_mod_cast hN
  rw [Nat.cast_add,Nat.cast_one] at h₃
  have h₅ : (P.card:ℝ) * score B Y ≤ 2*(2+K)*N := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < score B Y)
    have hh := mul_le_mul_of_nonneg_right (by linarith : (N:ℝ)+1 ≤ 2*N)
      (by exact mul_nonneg (by linarith [K_pos]) (by linarith) : 0 ≤ (1+K)*score B Y)
    have hh' := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (N:ℝ))
    linarith
  have h₆ := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ Real.log (Y+1:ℕ))
  have h₇ := mul_le_mul_of_nonneg_left (by linarith :
    Real.log (Y+1:ℕ) * PrimeSieve.harmonic B ≤ 2 * K * score B Y) (Nat.cast_nonneg (α:=ℝ) P.card)
  linarith [mul_le_mul_of_nonneg_left h₅ K_pos.le]

private noncomputable def scale (n : ℕ) := (#(Pr n):ℝ) * Real.log n / n

private theorem pnt : Tendsto scale atTop (𝓝 1) := by
  unfold scale
  simpa [Pr,Nat.ModEq,Nat.mod_one,Function.comp_def] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (Nat.coprime_one_left 1)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))

private noncomputable def delta (n : ℕ) : ℝ := 1/(n:ℝ) - 1/(↑(n+1:ℕ):ℝ)

private theorem parts (S : ℕ → Prop) [DecidablePred S] (n : ℕ) :
    PrimeSieve.harmonic ((Ioc 0 (n+1)).filter S) =
    (#((Ioc 0 (n+1)).filter S) : ℝ) / (↑(n+1:ℕ):ℝ) +
    ∑ i ∈ range n, (#((Ioc 0 (i+1)).filter S):ℝ) * delta (i+1) := by
  induction n with
  | zero =>
    by_cases hs : S 1 <;>
      simp [PrimeSieve.harmonic, show Ioc 0 1 = ({1} : Finset ℕ) by ext x; simp, filter_singleton, hs]
  | succ n ih =>
    rw [show Ioc 0 (n+1+1) = insert (n+1+1) (Ioc 0 (n+1)) by
      ext x; simp; omega, sum_range_succ]
    have hn : n+1+1 ∉ (Ioc 0 (n+1)).filter S := by simp
    unfold PrimeSieve.harmonic at ih ⊢
    rw [filter_insert]
    split
    · rw [sum_insert hn,card_insert_of_notMem hn,ih]
      unfold delta
      push_cast
      ring
    · rw [ih]
      unfold delta
      ring

private theorem monotone_weight {S T : ℕ → Prop} [DecidablePred S] [DecidablePred T]
    (c B : ℝ) (h : ∀ n, (#((Ioc 0 n).filter S):ℝ) ≤ c * #((Ioc 0 n).filter T) + B)
    (n : ℕ) :
    PrimeSieve.harmonic ((Ioc 0 (n+1)).filter S) ≤ c * PrimeSieve.harmonic ((Ioc 0 (n+1)).filter T) + B := by
  rw [parts,parts]
  have h1 := div_le_div_of_nonneg_right (h (n+1)) (by positivity : (0:ℝ) ≤ ↑(n+1:ℕ))
  have h2 := sum_le_sum (s:=range n) (fun i _ =>
    mul_le_mul_of_nonneg_right (h (i+1)) (show 0 ≤ delta (i+1) by
      unfold delta
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.le_succ _))
  have hδ : ∑ i ∈ range n, delta (i+1) = 1 - 1/(↑(n+1:ℕ):ℝ) := by
    simpa only [delta,zero_add,Nat.cast_one,div_one] using
      sum_range_sub' (fun i => (1:ℝ)/↑(i+1:ℕ)) n
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,hδ] at h2
  exact (add_le_add h1 h2).trans (by apply le_of_eq; ring)


private theorem sum_mono {F : ℕ → Prop} [DecidablePred F] {u v : ℕ} (h : u ≤ v) :
    PrimeSieve.harmonic (E F u) ≤ PrimeSieve.harmonic (E F v) :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right h))
    (by intros; positivity)

private theorem sum_upper {F : ℕ → Prop} [DecidablePred F] (hf : Independent F) (N : ℕ) :
    PrimeSieve.harmonic (E F N) ≤ PrimeSieve.harmonic (Pr N) := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  intro p h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,hf.prime (mem_filter.mp h).2⟩

private theorem gap_uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ℕ,
      PrimeSieve.harmonic (Pr ((Y+1)^8)) ≤ PrimeSieve.harmonic (Pr Y) + M := by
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
  let L := (A+3)^8
  have hnn (k : ℕ) : 0 ≤ PrimeSieve.harmonic (Pr k) := sum_nonneg (by intros; positivity)
  refine ⟨200 + PrimeSieve.harmonic (Pr L),by linarith [hnn L],?_⟩
  intro Y
  by_cases hu : A+2 ≤ Y
  · let d := Nat.log 2 Y
    have hY : (1:ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
    have hL := Real.log_pos hY
    have hj : (Y+1)^8 ≤ 2^(8*(d+1))*Y := by
      have hh : Y+1 ≤ 2^(d+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y
      rw [mul_comm 8,pow_mul]
      exact (Nat.pow_le_pow_left hh 8).trans (Nat.le_mul_of_pos_right _ (by omega))
    have h₀ : PrimeSieve.harmonic (Pr ((Y+1)^8)) ≤ PrimeSieve.harmonic (Pr (2^(8*(d+1))*Y)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hj))
        (by intros; positivity)
    have hd : (d:ℝ) * Real.log 2 ≤ Real.log Y := by
      have h := Real.log_le_log (by positivity : (0:ℝ) < 2^d)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0) : (2:ℝ)^d ≤ Y)
      rwa [Real.log_pow] at h
    have h₂ : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num)
      (by exact_mod_cast (by omega : 2 ≤ Y))
    have hterm : (↑(8*(d+1):ℕ):ℝ)*(4/Real.log Y) ≤ 200 := by
      rw [← mul_div_assoc,div_le_iff₀ hL]
      push_cast
      have := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) d)
      linarith [Real.log_two_gt_d9]
    exact h₀.trans ((hstep _ (by omega) (by omega) _).trans (by linarith [hnn L]))
  have hh : (Y+1)^8 ≤ L := Nat.pow_le_pow_left (by omega) _
  have h₀ : PrimeSieve.harmonic (Pr ((Y+1)^8)) ≤ PrimeSieve.harmonic (Pr L) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right hh))
      (by intros; positivity)
  linarith [hnn Y]


private theorem uniform_count (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, ∀ F : ℕ → Prop, ∀ [DecidablePred F], Independent F →
      ∀ N : ℕ, M ≤ PrimeSieve.harmonic (E F N) →
        (#(E F N):ℝ) ≤ ε * #(Pr N) := by
  obtain ⟨M,hm,hgap⟩ := gap_uniform
  have hp := pnt.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl' := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((hp.and hl').and (hl.eventually (eventually_ge_atTop 8)))
  let L := 128*K*(2+K)/ε + 2*K
  have hK := K_pos
  have hL : 2*K ≤ L := by unfold L; exact le_add_of_nonneg_left (by positivity)
  have hcut : 128*K*(2+K) ≤ L*ε := by unfold L; field_simp; nlinarith
  refine ⟨L + M + A + 2,?_⟩
  intro F iF hf N hlarge
  have h₀ : PrimeSieve.harmonic (E F N) ≤ N := by
    refine (sum_le_card_nsmul (E F N) _ 1 ?_).trans ?_
    · intro p h
      have hp := hf.prime (mem_filter.mp h).2
      exact (div_le_one (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr (by exact_mod_cast hp.one_lt.le)
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast (show #(E F N) ≤ N by simpa [E] using card_filter_le (Ioc 0 N) F)
  have hn : A ≤ N := by exact_mod_cast (show (A:ℝ) ≤ N by linarith)
  have hn₀ : (1:ℝ) < N := by linarith [Nat.cast_nonneg (α:=ℝ) A]
  have hn₁ : 1 ≤ N := by exact_mod_cast hn₀.le
  obtain ⟨⟨hpn,hln⟩,hlN⟩ := hA N hn
  change 1/2 < (#(Pr N):ℝ)*Real.log N / N at hpn
  change Real.log N / (N:ℝ)^((1:ℝ)/2) < ε/4 at hln
  change 8 ≤ Real.log N at hlN
  have hpos : (0:ℝ) < N := by linarith
  have hpn' := (div_lt_iff₀ (by positivity : 0 < (N:ℝ)^((1:ℝ)/2))).mp hln
  have hp' := (lt_div_iff₀ hpos).mp hpn
  let W := (range (N+1)).filter (fun k => k^8 ≤ N)
  have hw : W.Nonempty := ⟨0, by simp [W]⟩
  let Y := W.max' hw
  have hy : Y^8 ≤ N := (mem_filter.mp (max'_mem _ hw)).2
  have hy' : N < (Y+1)^8 := by
    by_contra! hle
    have hh : Y+1 ≤ N := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hle
    have hmem : Y+1 ∈ W := mem_filter.mpr ⟨mem_range.mpr (by omega),hle⟩
    have : Y+1 ≤ Y := le_max' W _ hmem
    omega
  have hlog : Real.log N ≤ 8 * Real.log (Y+1:ℕ) := by
    have h := Real.log_le_log hpos (by exact_mod_cast hy'.le : (N:ℝ) ≤ ((Y+1:ℕ):ℝ)^8)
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
  have hys : (Y:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 2 ≤ 8)).trans hy
  have hs : PrimeSieve.harmonic (E F N) ≤ PrimeSieve.harmonic (E F Y) + M := by
    have hyN := (Nat.le_self_pow (by decide : 8 ≠ 0) Y).trans hy
    have hsub : E F Y ⊆ E F N := filter_subset_filter _ (Ioc_subset_Ioc_right hyN)
    have hpr : Pr Y ⊆ Pr ((Y+1)^8) := filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have hdiff : E F N \ E F Y ⊆ Pr ((Y+1)^8) \ Pr Y := by
      intro p h
      obtain ⟨hx,hn⟩ := mem_sdiff.mp h
      obtain ⟨hu,hf'⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨Ioc_subset_Ioc_right hy'.le hu,hf.prime hf'⟩,
        fun hp => hn (mem_filter.mpr ⟨(mem_filter.mp hp).1,hf'⟩)⟩
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hdiff (by intros; positivity)
    have hg := hgap Y
    unfold PrimeSieve.harmonic at hg ⊢
    rw [← sum_sdiff hsub]
    rw [← sum_sdiff hpr] at hg
    linarith
  have hHY : L ≤ PrimeSieve.harmonic (E F Y) := by linarith [Nat.cast_nonneg (α:=ℝ) A]
  have he₁ := cap hf hy2 hy (hL.trans hHY) (by linarith)
  let D := (#(E F N) - #(E F Y) : ℕ)
  have he₂ : (D:ℝ) * Real.log N ≤ ε/4 * N := by
    have hD := Nat.cast_nonneg (α:=ℝ) D
    have he₃ := mul_le_mul_of_nonneg_left hHY
      (mul_nonneg hD (by linarith : 0 ≤ Real.log (Y+1:ℕ)))
    have he₄ := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg hD (by linarith : 0 ≤ L))
    have hcut' := mul_le_mul_of_nonneg_right hcut hpos.le
    apply le_of_mul_le_mul_right _ (by linarith : 0 < L)
    unfold D at *
    linarith
  have he₃ : (Y:ℝ) * Real.log N ≤ ε/4 * N := by
    have h := mul_le_mul hys hpn'.le (by linarith : 0 ≤ Real.log N) (by positivity)
    rw [mul_left_comm,← Real.rpow_add hpos,show 1/2+1/2 = (1:ℝ) by ring,Real.rpow_one] at h
    exact h
  have hcard : #(E F N) ≤ D + Y := by
    have : #(E F Y) ≤ Y := by simpa [E] using card_filter_le (Ioc 0 Y) F
    unfold D
    omega
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log N)
  have hhh := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
    (#(E F N):ℝ) ≤ (D:ℝ) + Y) (by linarith : 0 ≤ Real.log N)
  linarith [mul_lt_mul_of_pos_left hp' he]

/-- Uniform in F. In particular F can be the primes with a(p)
supported on any single prime chosen as a function of n. -/
theorem uniform_harmonic {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F : ℕ → Prop, ∀ [DecidablePred F], Independent F →
      ∀ n : ℕ, PrimeSieve.harmonic (E F n) ≤ ε * PrimeSieve.harmonic (Pr n) + M := by
  obtain ⟨M,hM⟩ := uniform_count ε he
  let B := |M|+1
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hb,?_⟩
  intro F iF hf n
  classical
  have hnn : 0 ≤ PrimeSieve.harmonic (Pr n) := sum_nonneg (by intros; positivity)
  by_cases h : M ≤ PrimeSieve.harmonic (E F n)
  swap
  · have hB : M ≤ B := (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
    exact (le_of_not_ge h).trans (hB.trans (le_add_of_nonneg_left (mul_nonneg he.le hnn)))
  have hex : ∃ i, M ≤ PrimeSieve.harmonic (E F i) := ⟨n,h⟩
  let t := Nat.find hex
  have ht : M ≤ PrimeSieve.harmonic (E F t) := Nat.find_spec hex
  have hcut (j : ℕ) (hj : j < t) : PrimeSieve.harmonic (E F j) < M :=
    lt_of_not_ge (Nat.find_min hex hj)
  let G (p : ℕ) := F p ∧ t ≤ p
  have lo : PrimeSieve.harmonic (E F (t-1)) ≤ B := by
    by_cases ht' : t = 0
    · simpa [ht',E,PrimeSieve.harmonic] using hb
    exact (hcut _ (by omega : t-1 < t)).le.trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  have hi : PrimeSieve.harmonic (E G n) ≤ ε * PrimeSieve.harmonic (Pr n) := by
    cases n with
    | zero => simp [E,Pr,PrimeSieve.harmonic]
    | succ n =>
      rw [← add_zero (ε * _)]
      refine monotone_weight (S:=G) (T:=Nat.Prime) ε 0 ?_ n
      intro k
      rw [add_zero]
      by_cases htk : t ≤ k
      · have hs : E G k ⊆ E F k := by
          intro p hp
          exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
        exact (Nat.cast_le.mpr (card_le_card hs)).trans (hM F hf k (ht.trans (sum_mono htk)))
      have hz : E G k = ∅ := by
        ext p
        simp [E,G]
        omega
      change (#(E G k):ℝ) ≤ _
      rw [hz,card_empty,Nat.cast_zero]
      positivity
  have hs : E F n ⊆ E G n ∪ E F (t-1) := by
    intro p h
    obtain ⟨h,hF⟩ := mem_filter.mp h
    by_cases hp : t ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hF,hp⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,by omega⟩,hF⟩)
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hs (by intros; positivity)
  have h₂ : PrimeSieve.harmonic (E G n ∪ E F (t-1)) + PrimeSieve.harmonic (E G n ∩ E F (t-1)) =
      PrimeSieve.harmonic (E G n) + PrimeSieve.harmonic (E F (t-1)) := sum_union_inter
  have h₃ : 0 ≤ ∑ p ∈ E G n ∩ E F (t-1), 1/(p:ℝ) := sum_nonneg (by intros; positivity)
  unfold PrimeSieve.harmonic at hi lo h₂ ⊢
  linarith

end A211384Uniform
