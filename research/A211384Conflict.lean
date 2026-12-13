import A211384Strong

/-!
# A criterion for density zero of unit steps in A211384

Consider finite groups Sᵢ of pairwise coprime indices p ≥ 2, also
coprime between groups. Require a common divisor >1 of all the a(p)
within each group. At a unit step no group can hit both indices n
and n−1. The Chinese remainder theorem gives a precise density for
this necessary condition.

Consequently, if the sum of the squared reciprocal sums of the groups
can be arbitrarily large, the unit steps have natural density zero.
This includes adaptive groups and composite indices.
-/

namespace A211384Conflict
open Finset Filter PrimeSieve
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

def units (N : ℕ) := (range N).filter (fun n => 2 ≤ n ∧ a n = a (n-1)+1)

def size (S : Finset ℕ) := ∏ p ∈ S, p

structure Group (S : Finset ℕ) : Prop where
  large : ∀ p ∈ S, 2 ≤ p
  coprime : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q
  common : ∃ d : ℕ, 1 < d ∧ ∀ p ∈ S, d ∣ a p

structure Family (J : Finset ℕ) (S : ℕ → Finset ℕ) : Prop where
  group : ∀ i ∈ J, Group (S i)
  apart : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (size (S i)).Coprime (size (S j))

private theorem Group.pos {S : Finset ℕ} (h : Group S) : 0 < size S :=
  prod_pos (fun p hp => Nat.zero_lt_of_lt (h.large p hp))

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
private theorem complete (S : Finset ℕ) (m : ℕ → ℕ)
    (hp : ∀ p ∈ S, 0 < m p)
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (m p).Coprime (m q))
    (f : ℕ → ℕ → ℝ) (hf : ∀ p x, f p x = f p (x%m p)) :
    ∑ x ∈ range (∏ p ∈ S, m p), ∏ p ∈ S, f p x =
      ∏ p ∈ S, ∑ x ∈ range (m p), f p x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hpr := hp p (mem_insert_self ..)
    have hp' (q : ℕ) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have hc : (m p).Coprime (∏ q ∈ S, m q) := Nat.Coprime.prod_right fun q hq =>
      hcop p (mem_insert_self ..) q (mem_insert_of_mem hq) (by rintro rfl; contradiction)
    have hm : 0 < ∏ q ∈ S, m q := prod_pos hp'
    have hg (x : ℕ) :
        (∏ q ∈ S, f q x) = ∏ q ∈ S, f q (x%(∏ q ∈ S, m q)) := by
      apply prod_congr rfl
      intro q hq
      rw [hf q x,hf q (x%(∏ q ∈ S,m q)),Nat.mod_mod_of_dvd _ (dvd_prod_of_mem m hq)]
    simp only [prod_insert hn]
    rw [pairs hpr hm hc (f p) (fun x => ∏ q ∈ S, f q x) (hf p) hg,
      ih hp' (fun p hp q hq => hcop p (mem_insert_of_mem hp) q (mem_insert_of_mem hq))]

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

private def misses (S : Finset ℕ) (b x : ℕ) := ∀ p ∈ S, x%p ≠ b

private instance (S : Finset ℕ) (b x : ℕ) : Decidable (misses S b x) := by
  unfold misses; infer_instance

private def pass (S : Finset ℕ) (x : ℕ) : ℝ :=
  if misses S 0 x ∨ misses S 1 x then 1 else 0

private theorem passes {S : Finset ℕ} (h : Group S) {n : ℕ} (hn : 2 ≤ n)
    (hu : a n = a (n-1)+1) : pass S n = 1 := by
  apply ite_eq_left
  by_contra! he
  unfold misses at he
  push Not at he
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ := he
  obtain ⟨d,hd,hc⟩ := h.common
  have h₁ := (hc p hp).trans (term_dvd (Nat.dvd_of_mod_eq_zero hp'))
  have heq : n ≡ 1 [MOD q] := hq'.trans (Nat.mod_eq_of_lt (h.large q hq)).symm
  have h₂ := (hc q hq).trans (term_dvd ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mp heq.symm))
  rw [hu,Nat.dvd_add_right h₂] at h₁
  exact hd.ne' (Nat.eq_one_of_dvd_one h₁)

private theorem periodic (S : Finset ℕ) (x : ℕ) : pass S x = pass S (x % size S) := by
  have h (b : ℕ) : misses S b x ↔ misses S b (x % size S) := by
    unfold misses
    exact forall_congr' (fun p => forall_congr' fun hp => by
      rw [Nat.mod_mod_of_dvd _ (show p ∣ size S from dvd_prod_of_mem (fun p => p) hp)])
  unfold pass
  simp only [h 0,h 1]

private def single (b p x : ℕ) : ℝ := if x%p ≠ b then 1 else 0

private def both (p x : ℕ) : ℝ := single 0 p x * single 1 p x

private theorem one_sum {p b : ℕ} (hb : b < p) : ∑ x ∈ range p, single b p x = (p:ℝ)-1 := by
  have he (x : ℕ) (hx : x ∈ range p) :
      single b p x = 1 - (if x = b then 1 else 0) := by
    unfold single
    rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    split_ifs <;> simp_all
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,mul_one,
    sum_ite_eq',ite_eq_left (mem_range.mpr hb)]

private theorem both_sum {p : ℕ} (hp : 2 ≤ p) : ∑ x ∈ range p, both p x = (p:ℝ)-2 := by
  have he (x : ℕ) (hx : x ∈ range p) :
      both p x = 1 - ((if x = 0 then 1 else 0) + (if x = 1 then 1 else 0)) := by
    unfold both single
    rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    split_ifs <;> simp_all
  rw [sum_congr rfl he,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_one,
    sum_ite_eq',ite_eq_left (mem_range.mpr (by omega : 0 < p)),
    sum_ite_eq',ite_eq_left (mem_range.mpr (by omega : 1 < p))]
  norm_num

private theorem pass_eq (S : Finset ℕ) (x : ℕ) :
    pass S x = (∏ p ∈ S, single 0 p x) + (∏ p ∈ S, single 1 p x) - ∏ p ∈ S, both p x := by
  unfold pass misses both single
  rw [prod_mul_distrib,prod_ite_zero,prod_ite_zero,prod_const_one]
  split_ifs <;> norm_num <;> tauto

noncomputable def survival (S : Finset ℕ) :=
  2*(∏ p ∈ S, (1 - 1/(p:ℝ))) - ∏ p ∈ S, (1 - 2/(p:ℝ))

private theorem sum_group {S : Finset ℕ} (h : Group S) :
    ∑ x ∈ range (size S), pass S x = (size S:ℝ) * survival S := by
  have hp (p : ℕ) (hp : p ∈ S) : 0 < p := by have := h.large _ hp; omega
  have hs (b : ℕ) (hb : b ≤ 1) : ∑ x ∈ range (size S), ∏ p ∈ S, single b p x =
      ∏ p ∈ S, ((p:ℝ)-1) := by
    rw [size,complete S (fun p => p) hp h.coprime (single b) (by simp [single])]
    exact prod_congr rfl fun p hp => one_sum (by have := h.large _ hp; omega)
  have ht : ∑ x ∈ range (size S), ∏ p ∈ S, both p x = ∏ p ∈ S, ((p:ℝ)-2) := by
    rw [size,complete S (fun p => p) hp h.coprime both (by simp [both,single])]
    exact prod_congr rfl fun p hp => both_sum (h.large p hp)
  have hu (z : ℝ) : (size S:ℝ) * (∏ p ∈ S, (1-z/(p:ℝ))) = ∏ p ∈ S, ((p:ℝ)-z) := by
    rw [size,Nat.cast_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp'
    have h₀ : (p:ℝ) ≠ 0 := by exact_mod_cast (hp _ hp').ne'
    field_simp
  simp only [pass_eq,sum_sub_distrib,sum_add_distrib,hs 0 (by decide),hs 1 le_rfl,ht]
  rw [survival,mul_sub,mul_left_comm _ 2,hu,hu,two_mul]

private theorem surv_nn {S : Finset ℕ} (h : Group S) : 0 ≤ survival S := by
  have hp : (0:ℝ) < size S := by exact_mod_cast h.pos
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← sum_group h]
  exact sum_nonneg (fun _ _ => by unfold pass; split <;> norm_num)

private theorem prod_mod {J : Finset ℕ} {S : ℕ → Finset ℕ} (x : ℕ) :
    (∏ i ∈ J, pass (S i) x) = ∏ i ∈ J, pass (S i) (x % ∏ i ∈ J, size (S i)) := by
  apply prod_congr rfl
  intro i hi
  rw [periodic (S i) x,periodic (S i) (x % ∏ j ∈ J, size (S j)),Nat.mod_mod_of_dvd _
    (dvd_prod_of_mem (fun j => size (S j)) hi)]

private theorem prod_sum {J : Finset ℕ} {S : ℕ → Finset ℕ} (h : Family J S) :
    ∑ x ∈ range (∏ i ∈ J, size (S i)), ∏ i ∈ J, pass (S i) x =
      ((∏ i ∈ J, size (S i):ℕ):ℝ) * ∏ i ∈ J, survival (S i) := by
  rw [complete J (fun i => size (S i)) (fun i hi => (h.group i hi).pos) h.apart
    (fun i => pass (S i)) (fun i => periodic _),Nat.cast_prod,← prod_mul_distrib]
  exact prod_congr rfl (fun i hi => sum_group (h.group i hi))

/-- An explicit bound for all unit steps, with error at most one complete period. -/
theorem count {J : Finset ℕ} {S : ℕ → Finset ℕ} (h : Family J S) (N : ℕ) :
    (#(units N):ℝ) ≤ (N:ℝ)*(∏ i ∈ J, survival (S i)) + ((∏ i ∈ J, size (S i):ℕ):ℝ) := by
  let m := ∏ i ∈ J, size (S i)
  let f (x : ℕ) := ∏ i ∈ J, pass (S i) x
  have hp : 0 < m := prod_pos (fun i hi => (h.group i hi).pos)
  have hnn (i x : ℕ) : 0 ≤ pass (S i) x := by unfold pass; split <;> norm_num
  have hb (x : ℕ) : f x ≤ 1 :=
    prod_le_one₀ (fun i _ => hnn i x) (fun _ _ => by unfold pass; split <;> norm_num)
  have he (x : ℕ) (hx : x ∈ units N) : f x = 1 := by
    obtain ⟨_,hx,hu⟩ := mem_filter.mp hx
    exact prod_eq_one (fun i hi => passes (h.group i hi) hx hu)
  have hs := sum_le_sum_of_subset_of_nonneg (f:=f) (show units N ⊆ range N from filter_subset ..)
    (fun x _ _ => prod_nonneg (fun i _ => hnn i x))
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one] at hs
  refine hs.trans ((fragments hp f (prod_mod (S:=S) (J:=J)) hb N).trans ?_)
  unfold m f
  rw [prod_sum h,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N m)
    (prod_nonneg fun i hi => surv_nn (h.group i hi))) le_rfl

private theorem first_bound {S : Finset ℕ} (h : Group S) :
    (∏ p ∈ S, (1 - 1/(p:ℝ))) ≤ Real.exp (-PrimeSieve.harmonic S) := by
  rw [PrimeSieve.harmonic,← sum_neg_distrib,Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have hs : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by have := h.large p hp; omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hs |>.trans (by norm_num))
  intro p _
  linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]

private theorem first_nonneg {S : Finset ℕ} (h : Group S) (p : ℕ) (hp : p ∈ S) :
    0 ≤ (1:ℝ) - 2/p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast h.large p hp
  exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p)).mpr hp')

private theorem large_group {S : Finset ℕ} (h : Group S) :
    survival S ≤ 2*Real.exp (-PrimeSieve.harmonic S) := by
  unfold survival
  exact (sub_le_self _ (prod_nonneg (first_nonneg h))).trans
    (mul_le_mul_of_nonneg_left (first_bound h) (by norm_num))

private noncomputable def err (S : Finset ℕ) := ∑ p ∈ S, 1/(p:ℝ)^2

private theorem small_group {S : Finset ℕ} (h : Group S) :
    (1 - ∏ p ∈ S, (1 - 1/(p:ℝ)))^2 ≤ 1 - survival S + err S := by
  suffices hu : (∏ p ∈ S, (1 - 1/(p:ℝ))^2) ≤
      (∏ p ∈ S, (1 - 2/(p:ℝ))) + err S by
    rw [prod_pow] at hu
    unfold survival
    linarith
  induction S using Finset.induction_on with
  | empty => simp [err]
  | @insert p S hp ih =>
    have h' : Group S := by
      obtain ⟨hl,hc,d,hd,hf⟩ := h
      exact ⟨fun q hq => hl q (mem_insert_of_mem hq),
        fun q hq r hr => hc q (mem_insert_of_mem hq) r (mem_insert_of_mem hr),
        d,hd,fun q hq => hf q (mem_insert_of_mem hq)⟩
    have hp' := first_nonneg h p (mem_insert_self ..)
    have hu : (∏ p ∈ S, (1 - 1/(p:ℝ))^2) ≤ 1 := by
      apply prod_le_one₀ (fun _ _ => sq_nonneg _)
      intro q hq
      have h₁ : 0 ≤ (1:ℝ) - 1/q := by
        have hq' := first_nonneg h' q hq
        rw [show (2:ℝ)/q = 2*(1/q) by ring] at hq'
        linarith
      exact pow_le_one₀ h₁ (sub_le_self _ (by positivity))
    have hh : 0 ≤ err S := sum_nonneg (by intros; positivity)
    have he : ((1:ℝ)-1/p)^2 = (1-2/p)+1/(p:ℝ)^2 := by ring
    rw [prod_insert hp,prod_insert hp,he]
    have hsum : err (insert p S) = 1/(p:ℝ)^2 + err S := sum_insert hp
    rw [hsum]
    linarith [mul_le_mul_of_nonneg_left (ih h') hp',
      mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 1/(p:ℝ)^2),
      mul_nonneg (by positivity : (0:ℝ) ≤ 2/p) hh]

private theorem surplus {S : Finset ℕ} (h : Group S) {D : ℝ}
    (hu : PrimeSieve.harmonic S ≤ D) :
    (PrimeSieve.harmonic S)^2 ≤ (1+D)^2 * (1-survival S + err S) := by
  let H := PrimeSieve.harmonic S
  have hH : 0 ≤ H := sum_nonneg (by intros; positivity)
  let R := ∏ p ∈ S, (1 - 1/(p:ℝ))
  have hR : R ≤ (1+H)⁻¹ := by
    refine (first_bound h).trans ?_
    rw [Real.exp_neg]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp H])
  have hmul : R*(1+H) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ 1+H)
    rwa [inv_mul_cancel₀ (by positivity : 1+H ≠ 0)] at h
  have hR' : 0 ≤ 1-R := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith : 1 ≤ 1+H)
    rw [one_div,one_div,inv_one] at h
    linarith
  have hh : H ≤ (1+D)*(1-R) := by
    linarith [mul_le_mul_of_nonneg_right hu hR']
  refine (pow_le_pow_left₀ hH hh 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (small_group h) (sq_nonneg _)

private theorem surv_le_one {S : Finset ℕ} (h : Group S) : survival S ≤ 1 := by
  have hs := sum_le_card_nsmul (range (size S)) (pass S) 1
    (fun _ _ => by unfold pass; split <;> norm_num)
  rw [sum_group h,nsmul_eq_mul,card_range] at hs
  exact le_of_mul_le_mul_left hs (by exact_mod_cast h.pos : (0:ℝ) < size S)

private theorem family_err {J : Finset ℕ} {S : ℕ → Finset ℕ} (h : Family J S) :
    ∑ i ∈ J, err (S i) ≤ A211384Strong.K := by
  have hd : (↑J : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj he
    apply disjoint_left.mpr
    intro p hp hq
    have h₁ : p ∣ size (S i) := dvd_prod_of_mem (fun p => p) hp
    have h₂ : p ∣ size (S j) := dvd_prod_of_mem (fun p => p) hq
    have h₀ := ((h.apart i hi j hj he).of_dvd_left h₁).of_dvd_right h₂
    have := (h.group i hi).large p hp
    rw [Nat.coprime_self] at h₀
    omega
  unfold err
  rw [← sum_biUnion hd]
  exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (by intros; positivity)

private theorem group_bound {J : Finset ℕ} {S : ℕ → Finset ℕ} (h : Family J S)
    {ε : ℝ} (he : 0 < ε) (hprod : ε ≤ ∏ i ∈ J, survival (S i)) (i : ℕ) (hi : i ∈ J) :
    PrimeSieve.harmonic (S i) ≤ Real.log (2/ε) := by
  have h1 : ∏ j ∈ J.erase i, survival (S j) ≤ 1 := by
    exact prod_le_one₀ (fun j hj => surv_nn (h.group j (mem_of_mem_erase hj)))
      (fun j hj => surv_le_one (h.group j (mem_of_mem_erase hj)))
  rw [← mul_prod_erase _ _ hi] at hprod
  have h2 := (hprod.trans (mul_le_of_le_one_right (surv_nn (h.group i hi)) h1)).trans
    (large_group (h.group i hi))
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm] at h2
  exact (Real.le_log_iff_exp_le (by positivity)).mpr ((le_div_iff₀ he).mpr h2)

/-- A lower bound for the proportion surviving the congruence tests bounds
the sum of squared harmonic masses over all groups. -/
theorem necessary {J : Finset ℕ} {S : ℕ → Finset ℕ} (h : Family J S)
    {ε : ℝ} (he : 0 < ε) (hprod : ε ≤ ∏ i ∈ J, survival (S i)) :
    ∑ i ∈ J, (PrimeSieve.harmonic (S i))^2 ≤
      (1+Real.log (2/ε))^2 * (A211384Strong.K - Real.log ε) := by
  have hu : ε ≤ Real.exp (∑ i ∈ J, (survival (S i)-1)) := by
    rw [Real.exp_sum]
    exact hprod.trans (prod_le_prod₀ (fun i hi => surv_nn (h.group i hi))
      (fun i _ => by linarith [Real.add_one_le_exp (survival (S i)-1)]))
  have hl := (Real.log_le_iff_le_exp he).mpr hu
  have hm : ∑ i ∈ J, (1 - survival (S i) + err (S i)) ≤
      A211384Strong.K - Real.log ε := by
    rw [sum_add_distrib,sum_sub_distrib]
    rw [sum_sub_distrib] at hl
    linarith [family_err h]
  have hs := sum_le_sum fun i hi => surplus (h.group i hi) (group_bound h he hprod i hi)
  rw [← mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))

/-- A sufficient condition using arbitrary collections of finite groups, with
no requirement that later collections retain the earlier assignments. -/
theorem density_zero
    (h : ∀ B : ℝ, ∃ (J : Finset ℕ) (S : ℕ → Finset ℕ), Family J S ∧
      B < ∑ i ∈ J, (PrimeSieve.harmonic (S i))^2) :
    Tendsto (fun N : ℕ => (#(units N):ℝ)/N) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Eventually.of_forall (fun N => hr.trans_le (by positivity))
  intro ε he
  have hd : 0 < ε/2 := by positivity
  obtain ⟨J,S,hf,hs⟩ := h ((1+Real.log (2/(ε/2)))^2 * (A211384Strong.K - Real.log (ε/2)))
  have hprod : ∏ i ∈ J, survival (S i) < ε/2 := lt_of_not_ge (fun h => hs.not_ge (necessary hf hd h))
  let P := ∏ i ∈ J, size (S i)
  have ht : Tendsto (fun N : ℕ => (P:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (P:ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hd)] with N hn hl
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  apply (div_lt_iff₀ hn').mpr
  refine (count hf N).trans_lt ?_
  have hh := (div_lt_iff₀ hn').mp hl
  unfold P at hh
  linarith [mul_lt_mul_of_pos_left hprod hn']

/-- A single group of arbitrarily large reciprocal mass suffices. -/
theorem single_zero (h : ∀ B : ℝ, ∃ S : Finset ℕ, Group S ∧ B < PrimeSieve.harmonic S) :
    Tendsto (fun N : ℕ => (#(units N):ℝ)/N) atTop (𝓝 0) := by
  apply density_zero
  intro B
  obtain ⟨S,hS,hb⟩ := h (B+1)
  refine ⟨{1},fun _ => S,⟨fun _ _ => hS,?_⟩,?_⟩
  · simp
  rw [sum_singleton]
  nlinarith [sq_nonneg (PrimeSieve.harmonic S-1)]

/-- In particular any fixed divisor shared by primes with divergent reciprocal
sum forces density zero. The indices used here need only be pairwise coprime. -/
theorem fixed_zero {d : ℕ} (hd : 1 < d)
    (h : ∀ B : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p ∧ d ∣ a p) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q) ∧ B < PrimeSieve.harmonic S) :
    Tendsto (fun N : ℕ => (#(units N):ℝ)/N) atTop (𝓝 0) := by
  apply single_zero
  intro B
  obtain ⟨S,hs,hc,hb⟩ := h B
  exact ⟨S,⟨fun _ hp => (hs _ hp).1,hc,d,hd,fun _ hp => (hs _ hp).2⟩,hb⟩

end A211384Conflict
