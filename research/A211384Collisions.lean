import A211384Strong

/-!
# Distinct prime factors at unit steps of A211384

Assign to each prime p≥3 the label ℓ(p)=minFac(a(p)). At a unit step n
the two sets of labels coming from n and n−1 are disjoint.
For x an integer set yₚ(x) = 1[p∣x]−1[p∣x−1]. At unit steps the products
yₚ yᵩ over equally labeled pairs are nonnegative, and count repeated labels.
Their sum has a small second moment by orthogonality. This allows the
usual lower bound for ω(n) to pass to the terms at unit steps.
-/

namespace A211384Collisions
open Finset Filter PrimeSieve A211384Strong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open scoped Topology

private def label (p : ℕ) := (a p).minFac

private def pool (Y : ℕ) := (Pr Y).filter (fun p => 3 ≤ p)

private def edge (Y : ℕ) : Finset (ℕ × ℕ) :=
  (pool Y ×ˢ pool Y).filter (fun t => t.1 < t.2 ∧ label t.1 = label t.2)

private def signs (p x : ℕ) : ℝ :=
  (if x%p = 0 then 1 else 0) - (if x%p = 1 then 1 else 0)

private noncomputable def centered (b p x : ℕ) : ℝ :=
  (if x%p = b then 1 else 0) - 1/(p:ℝ)

private noncomputable def atom (f : ℕ → ℕ → ℝ) (t : ℕ × ℕ) (x : ℕ) : ℝ :=
  f t.1 x * f t.2 x

private noncomputable def collisions (Y x : ℕ) : ℝ :=
  ∑ t ∈ edge Y, atom signs t x

private noncomputable def width (Y b x : ℕ) : ℝ :=
  ∑ p ∈ pool Y, centered b p x

private theorem pp {p Y : ℕ} (h : p ∈ pool Y) : p.Prime ∧ 3 ≤ p ∧ p ≤ Y := by
  obtain ⟨hp,h3⟩ := mem_filter.mp h
  obtain ⟨hpn,hp⟩ := mem_filter.mp hp
  exact ⟨hp,h3,(mem_Ioc.mp hpn).2⟩

private theorem ep {t : ℕ × ℕ} {Y : ℕ} (h : t ∈ edge Y) :
    t.1 ∈ pool Y ∧ t.2 ∈ pool Y ∧ t.1 < t.2 ∧ label t.1 = label t.2 := by
  simp only [edge,mem_filter,mem_product] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem pool_card (Y : ℕ) : #(pool Y) ≤ Y := by
  exact (card_filter_le ..).trans ((card_filter_le ..).trans (by simp))

private theorem edge_card (Y : ℕ) : #(edge Y) ≤ Y^2 := by
  exact (card_filter_le ..).trans (by rw [card_product,sq]; exact Nat.mul_le_mul (pool_card Y) (pool_card Y))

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

private theorem signs_mod (p x : ℕ) : signs p x = signs p (x%p) := by
  simp [signs]

private theorem signs_bound (p x : ℕ) : |signs p x| ≤ 1 := by
  unfold signs
  split_ifs <;> norm_num

private theorem signs_sum {p : ℕ} (hp : p.Prime) : ∑ x ∈ range p, signs p x = 0 := by
  have he (x : ℕ) (hx : x ∈ range p) :
      signs p x = (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0) := by
    rw [signs,Nat.mod_eq_of_lt (mem_range.mp hx)]
  rw [sum_congr rfl he,sum_sub_distrib,sum_ite_eq',sum_ite_eq',
    ite_eq_left (mem_range.mpr hp.pos),ite_eq_left (mem_range.mpr hp.one_lt),sub_self]

private theorem signs_sq {p : ℕ} (hp : p.Prime) :
    ∑ x ∈ range p, signs p x * signs p x = 2 := by
  have he (x : ℕ) (hx : x ∈ range p) :
      signs p x * signs p x = (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) := by
    unfold signs
    rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
    split_ifs <;> simp_all
  rw [sum_congr rfl he,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    ite_eq_left (mem_range.mpr hp.pos),ite_eq_left (mem_range.mpr hp.one_lt)]
  norm_num

private def ends (t : ℕ × ℕ) : Finset ℕ := {t.1,t.2}

private def size (S : Finset ℕ) := ∏ p ∈ S, p

private noncomputable def chip (S : Finset ℕ) (x : ℕ) := ∏ p ∈ S, signs p x

private theorem ends_sub {Y : ℕ} {t : ℕ × ℕ} (ht : t ∈ edge Y) :
    ends t ⊆ pool Y := by
  intro p hp
  simp only [ends,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact (ep ht).1
  · exact (ep ht).2.1

private theorem ends_inj {Y : ℕ} {s t : ℕ × ℕ} (hs : s ∈ edge Y) (ht : t ∈ edge Y)
    (h : ends s = ends t) : s = t := by
  have h₁ : s.1 ∈ ends t := h ▸ (show s.1 ∈ ends s by simp [ends])
  have h₂ : s.2 ∈ ends t := h ▸ (show s.2 ∈ ends s by simp [ends])
  have hs' := (ep hs).2.2.1
  have ht' := (ep ht).2.2.1
  simp only [ends,mem_insert,mem_singleton] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

private theorem ends_size {Y : ℕ} {t : ℕ × ℕ} (ht : t ∈ edge Y) :
    size (ends t) ≤ Y^2 := by
  rw [size,ends,prod_pair (ep ht).2.2.1.ne,sq]
  exact Nat.mul_le_mul (pp (ep ht).1).2.2 (pp (ep ht).2.1).2.2

private theorem diagonal (S T : Finset ℕ) (hp : ∀ p ∈ S ∪ T, p.Prime) (hne : S ≠ T) :
    ∑ x ∈ range (size (S ∪ T)), chip S x * chip T x = 0 := by
  let f (V : Finset ℕ) (p x : ℕ) := if p ∈ V then signs p x else 1
  let U := S ∪ T
  have ext (V : Finset ℕ) (hV : V ⊆ U) (x : ℕ) : chip V x = ∏ p ∈ U, f V p x := by
    unfold f
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hV]
    rfl
  have hz : ∃ p ∈ U, ∑ x ∈ range p, f S p x * f T p x = 0 := by
    by_contra! h
    apply hne
    ext p
    constructor
    · intro hs
      by_contra ht
      have hu : p ∈ U := mem_union_left _ hs
      exact h p hu (by simpa [f,hs,ht] using signs_sum (hp p hu))
    · intro ht
      by_contra hs
      have hu : p ∈ U := mem_union_right _ ht
      exact h p hu (by simpa [f,hs,ht] using signs_sum (hp p hu))
  obtain ⟨p,hp',hz⟩ := hz
  have he := complete U hp (fun p x => f S p x * f T p x)
    (by intro p x; unfold f; rw [signs_mod p x])
  rw [prod_eq_zero (f:=fun p => ∑ x ∈ range p, f S p x * f T p x) hp' hz] at he
  simp only [ext S subset_union_left,ext T subset_union_right,← prod_mul_distrib]
  exact he

private noncomputable def cost (t : ℕ × ℕ) : ℝ := 4*(1/(t.1:ℝ))*(1/(t.2:ℝ))

private theorem edge_sum {Y : ℕ} {s t : ℕ × ℕ} (hs : s ∈ edge Y) (ht : t ∈ edge Y) :
    ∑ x ∈ range (size (ends s ∪ ends t)), chip (ends s) x * chip (ends t) x =
      if s = t then (size (ends s ∪ ends t):ℝ) * cost s else 0 := by
  have hp (p : ℕ) (h : p ∈ ends s ∪ ends t) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact (pp (ends_sub hs h)).1
    · exact (pp (ends_sub ht h)).1
  by_cases he : s = t
  swap
  · rw [ite_eq_right he]
    exact diagonal _ _ hp (fun h => he (ends_inj hs ht h))
  subst t
  rw [union_idempotent,ite_eq_left rfl]
  rw [union_idempotent] at hp
  have he : (∑ x ∈ range (size (ends s)), chip (ends s) x * chip (ends s) x) =
      ∏ p ∈ ends s, ∑ x ∈ range p, signs p x * signs p x := by
    simp only [chip,← prod_mul_distrib]
    exact complete _ hp (fun p x => signs p x * signs p x)
      (by intro p x; rw [signs_mod p x])
  have hp₁ := (pp (ep hs).1).1
  have hp₂ := (pp (ep hs).2.1).1
  rw [he,size,ends,prod_pair (ep hs).2.2.1.ne,prod_pair (ep hs).2.2.1.ne,
    signs_sq hp₁,signs_sq hp₂,cost,Nat.cast_mul]
  have hp₁' : (s.1:ℝ) ≠ 0 := by exact_mod_cast hp₁.ne_zero
  have hp₂' : (s.2:ℝ) ≠ 0 := by exact_mod_cast hp₂.ne_zero
  field_simp
  norm_num

private theorem energy_pair {Y : ℕ} (N : ℕ) {s t : ℕ × ℕ}
    (hs : s ∈ edge Y) (ht : t ∈ edge Y) :
    ∑ x ∈ range N, atom signs s x * atom signs t x ≤
      (if s = t then (N:ℝ) * cost s else 0) + (Y:ℝ)^4 := by
  let S := ends s
  let T := ends t
  let U := S ∪ T
  let m := size U
  have hm (p : ℕ) (h : p ∈ U) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact (pp (ends_sub hs h)).1
    · exact (pp (ends_sub ht h)).1
  have hm0 : 0 < m := prod_pos (fun p h => (hm _ h).pos)
  have hmY : m ≤ Y^4 := by
    have h : m = size S * ∏ p ∈ T \ S, p := by
      unfold m U size
      rw [← prod_union disjoint_sdiff_self_right,union_sdiff_self_eq_union]
    have hh := prod_le_prod_of_subset_of_one_le (s:=T \ S)
      (f:=fun p => p) sdiff_subset (fun p h _ => (pp (ends_sub ht h)).1.one_lt.le)
    rw [h,show Y^4 = Y^2*Y^2 by ring]
    exact Nat.mul_le_mul (ends_size hs) (hh.trans (ends_size ht))
  let f (x : ℕ) := chip S x * chip T x
  have hf (x : ℕ) : f x = f (x%m) := by
    have hc (V : Finset ℕ) (hv : V ⊆ U) : chip V x = chip V (x%m) := by
      apply prod_congr rfl
      intro p h
      rw [signs_mod _ x,signs_mod _ (x%m),Nat.mod_mod_of_dvd _ (show p ∣ m from dvd_prod_of_mem (fun r => r) (hv h))]
    exact congrArg₂ (· * ·) (hc S subset_union_left) (hc T subset_union_right)
  have hb (x : ℕ) : f x ≤ 1 := by
    have small (V : Finset ℕ) (hv : V ⊆ U) : |chip V x| ≤ 1 := by
      unfold chip
      rw [abs_prod]
      exact prod_le_one₀ (by intros; positivity) (fun p _ => signs_bound p _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (small S subset_union_left) (by positivity)).trans
      (by rw [one_mul]; exact small T subset_union_right)
  have he (x : ℕ) : atom signs s x * atom signs t x = f x := by
    unfold f S T chip ends atom
    rw [prod_pair (ep hs).2.2.1.ne,prod_pair (ep ht).2.2.1.ne]
  simp only [he]
  refine (fragments hm0 f hf hb N).trans (add_le_add ?_ (by exact_mod_cast hmY))
  rw [edge_sum hs ht]
  by_cases h : s = t
  · rw [ite_eq_left h,ite_eq_left h,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N m) (by unfold cost; positivity)
  rw [ite_eq_right h,ite_eq_right h,mul_zero]

private theorem energy (Y N : ℕ) :
    ∑ x ∈ range N, (∑ S ∈ edge Y, atom signs S x)^2 ≤
      (N:ℝ)*(∑ s ∈ edge Y, cost s) + (Y:ℝ)^8 := by
  have hE : ∑ x ∈ range N, (∑ S ∈ edge Y, atom signs S x)^2 =
      ∑ S ∈ edge Y, ∑ T ∈ edge Y, ∑ x ∈ range N, atom signs S x * atom signs T x := by
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    exact sum_comm
  rw [hE]
  have hj (S : ℕ × ℕ) (hs : S ∈ edge Y) :
      ∑ T ∈ edge Y, ∑ x ∈ range N, atom signs S x * atom signs T x ≤
      N * cost S + ((edge Y).card:ℝ)*Y^4 := by
    refine (sum_le_sum fun T ht => energy_pair N hs ht).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hs]
  refine (sum_le_sum hj).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have ha : ((edge Y).card:ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast edge_card Y
  exact (mul_le_mul ha (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (Y:ℝ)^4))
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

private theorem prime_label {p : ℕ} (hp : p.Prime) : (label p).Prime :=
  Nat.minFac_prime (ne_of_gt (hp.one_lt.trans_le (increasing.id_le _)))

private theorem sub {p Y : ℕ} :
    (pool Y).filter (fun q => p < q ∧ label p = label q) ⊆ E (HasFactor (label p)) Y := by
  intro q hq
  obtain ⟨hq,_,he⟩ := mem_filter.mp hq
  obtain ⟨hq,hq3⟩ := mem_filter.mp hq
  obtain ⟨hqn,hqp⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hqn,hqp,hq3,by rw [he]; exact Nat.minFac_dvd _⟩

private theorem cost_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N Y : ℕ, Y ≤ N →
      ∑ t ∈ edge Y, cost t ≤ 4*PrimeSieve.harmonic (Pr N)*
        Real.log (1+C*PrimeSieve.harmonic (Pr N)) := by
  obtain ⟨C,hC,h⟩ := uniform_exp
  refine ⟨C,hC,?_⟩
  intro N Y hY
  have hs : Pr Y ⊆ Pr N := filter_subset_filter _ (Ioc_subset_Ioc_right hY)
  have hH : PrimeSieve.harmonic (Pr Y) ≤ PrimeSieve.harmonic (Pr N) :=
    sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
  let L := Real.log (1+C*PrimeSieve.harmonic (Pr N))
  have hL : 0 ≤ L := Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg hC (sum_nonneg (fun _ _ => by positivity))))
  have hcost (p : ℕ) (hp : p ∈ pool Y) :
      ∑ q ∈ (pool Y).filter (fun q => p < q ∧ label p = label q), cost (p,q) ≤
        4*(1/(p:ℝ))*L := by
    have hh := (h _ (independent_factor (prime_label (pp hp).1).one_lt) Y).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hH hC) 1)
    have h₁ := Real.log_le_log (Real.exp_pos _) hh
    rw [Real.log_exp] at h₁
    unfold cost
    simp only [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (sub (p:=p) (Y:=Y)) (by intros; positivity)).trans h₁) (by positivity)
  unfold edge
  rw [sum_filter,sum_product]
  simp only [← sum_filter]
  refine (sum_le_sum hcost).trans ?_
  rw [← sum_mul,← mul_sum]
  have hl : PrimeSieve.harmonic (pool Y) ≤ PrimeSieve.harmonic (Pr N) :=
    sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans hs) (by intros; positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) hL

private theorem centered_mod (b p x : ℕ) : centered b p x = centered b p (x%p) := by
  simp [centered]

private theorem centered_bound (b : ℕ) {p : ℕ} (hp : p.Prime) (x : ℕ) : |centered b p x| ≤ 1 := by
  have hu : (1:ℝ)/p ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast hp.one_lt.le) |>.trans (by norm_num)
  have hl : 0 ≤ (1:ℝ)/p := by positivity
  unfold centered
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private theorem residual {b p : ℕ} (hb : b < p) :
    ∑ x ∈ range p, (if x%p = b then (1:ℝ) else 0) = 1 := by
  have he (x : ℕ) (hx : x ∈ range p) :
      (if x%p = b then (1:ℝ) else 0) = (if x = b then (1:ℝ) else 0) := by
    rw [Nat.mod_eq_of_lt (mem_range.mp hx)]
  rw [sum_congr rfl he,sum_ite_eq',ite_eq_left (mem_range.mpr hb)]

private theorem centered_zero {b p : ℕ} (hb : b < p) :
    ∑ x ∈ range p, centered b p x = 0 := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  unfold centered
  rw [sum_sub_distrib,residual hb,sum_const,nsmul_eq_mul,card_range,mul_one_div_cancel hp,sub_self]

private theorem centered_sq {b p : ℕ} (hb : b < p) :
    ∑ x ∈ range p, centered b p x * centered b p x ≤ 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h (x : ℕ) : centered b p x * centered b p x =
      (1/(p:ℝ))^2 + (1-2*(1/(p:ℝ)))*(if x%p = b then 1 else 0) := by
    unfold centered; split_ifs <;> ring
  simp only [h,sum_add_distrib,← mul_sum,residual hb,sum_const,card_range,nsmul_eq_mul]
  field_simp
  linarith

private theorem centered_pair {Y p q b : ℕ} (N : ℕ) (hb : b ≤ 1)
    (hp : p ∈ pool Y) (hq : q ∈ pool Y) :
    ∑ x ∈ range N, centered b p x * centered b q x ≤
      (if p = q then (N:ℝ) * (1/(p:ℝ)) else 0) + (Y:ℝ)^2 := by
  obtain ⟨hpr,hp3,hpY⟩ := pp hp
  obtain ⟨hqr,hq3,hqY⟩ := pp hq
  let f (x : ℕ) := centered b p x * centered b q x
  have hu (x : ℕ) : f x ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (centered_bound b hpr x) (centered_bound b hqr x)
      (by positivity) (by positivity)).trans (by norm_num)
  by_cases he : p = q
  · subst q
    have hf (x : ℕ) : f x = f (x%p) := by unfold f; rw [centered_mod _ _ x]
    have h₁ : p ≤ Y^2 := hpY.trans (Nat.le_self_pow (by decide) _)
    refine (fragments hpr.pos f hf hu N).trans (add_le_add ?_ (by exact_mod_cast h₁))
    rw [ite_eq_left rfl]
    refine (mul_le_mul_of_nonneg_left (centered_sq (p:=p) (b:=b) (by omega))
      (Nat.cast_nonneg (α:=ℝ) (N/p))).trans ?_
    rw [mul_one,mul_one_div]
    exact Nat.cast_div_le
  have hc := (Nat.coprime_primes hpr hqr).mpr he
  have hv (x : ℕ) : f x = f (x%(p*q)) := by
    unfold f
    rw [centered_mod _ p x,centered_mod _ q x,centered_mod _ p (x%(p*q)),centered_mod _ q (x%(p*q)),
      Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mod_of_dvd _ (dvd_mul_left ..)]
  have hbound : p*q ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul hpY hqY
  refine (fragments (Nat.mul_pos hpr.pos hqr.pos) f hv hu N).trans (add_le_add ?_ (by exact_mod_cast hbound))
  unfold f
  rw [pairs hpr.pos hqr.pos hc _ _ (centered_mod _ _) (centered_mod _ _),
    centered_zero (by omega),zero_mul,mul_zero,ite_eq_right he]

private theorem width_energy (Y N : ℕ) {b : ℕ} (hb : b ≤ 1) :
    ∑ x ∈ range N, (width Y b x)^2 ≤
      (N:ℝ)*PrimeSieve.harmonic (pool Y) + (Y:ℝ)^4 := by
  have he : ∑ x ∈ range N, (width Y b x)^2 =
      ∑ p ∈ pool Y, ∑ q ∈ pool Y, ∑ x ∈ range N, centered b p x * centered b q x := by
    simp only [width,sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    exact sum_comm
  rw [he]
  have hj (p : ℕ) (hp : p ∈ pool Y) :
      ∑ q ∈ pool Y, ∑ x ∈ range N, centered b p x * centered b q x ≤
      N * (1/(p:ℝ)) + (#(pool Y):ℝ)*Y^2 := by
    refine (sum_le_sum fun q hq => centered_pair N hb hp hq).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hp]
  refine (sum_le_sum hj).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have ha : (#(pool Y):ℝ) ≤ Y := by exact_mod_cast pool_card Y
  exact (mul_le_mul ha (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (Y:ℝ)^2))
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

private def side (Y b x : ℕ) := (pool Y).filter (fun p => x%p = b)

private def repeats (Y b x : ℕ) :=
  (edge Y).filter (fun t => x%t.1 = b ∧ x%t.2 = b)

private theorem balance (Y b x : ℕ) :
    #(side Y b x) ≤ #((side Y b x).image label) + #(repeats Y b x) := by
  let S := side Y b x
  let D := (repeats Y b x).image Prod.snd
  have h (p q : ℕ) (hp : p ∈ S \ D) (hq : q ∈ S \ D) (he : label p = label q) :
      ¬p < q := by
    intro hlt
    obtain ⟨hp,_⟩ := mem_sdiff.mp hp
    obtain ⟨hq,hd⟩ := mem_sdiff.mp hq
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    exact hd (mem_image.mpr ⟨(p,q),
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hlt,he⟩,hp',hq'⟩,rfl⟩)
  have hi : Set.InjOn label ↑(S \ D) :=
    fun p hp q hq he => le_antisymm (le_of_not_gt (h q p hq hp he.symm))
      (le_of_not_gt (h p q hp hq he))
  have hs : #(S \ D) ≤ #(S.image label) :=
    card_le_card_of_injOn label (fun _ hp => mem_image_of_mem _ (sdiff_subset hp)) hi
  have hh : D ⊆ S := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨ht,_,hh⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(ep ht).2.1,hh⟩
  have hd : #D ≤ #(repeats Y b x) := card_image_le
  exact (card_sdiff_add_card_eq_card hh).ge.trans (Nat.add_le_add hs hd)

private theorem side_dvd {Y b x p : ℕ} (hx : 2 ≤ x) (hb : b ≤ 1)
    (hp : p ∈ side Y b x) : p ∣ x-b := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have := (pp hp).2.1
  exact (Nat.modEq_iff_dvd' (by omega : b ≤ x)).mp
    (show x ≡ b [MOD p] from he.trans (Nat.mod_eq_of_lt (by omega)).symm).symm

private theorem side_sub {Y b x : ℕ} (hx : 2 ≤ x) (hb : b ≤ 1) :
    (side Y b x).image label ⊆ (a (x-b)).primeFactors := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  exact Nat.mem_primeFactors.mpr ⟨prime_label (pp (mem_filter.mp hp).1).1,
    (Nat.minFac_dvd _).trans (term_dvd (side_dvd hx hb hp)),
    ne_of_gt (lt_of_lt_of_le (by omega : 0 < x-b) (increasing.id_le _))⟩

private theorem no_cross {Y x p q : ℕ} (hx : 2 ≤ x) (hu : a x = a (x-1)+1)
    (hp : p ∈ pool Y) (hq : q ∈ pool Y) (he : label p = label q)
    (hp' : x%p = 0) (hq' : x%q = 1) : False := by
  have h₁ : label p ∣ a x := (Nat.minFac_dvd _).trans (term_dvd (Nat.dvd_of_mod_eq_zero hp'))
  have h₂ : label p ∣ a (x-1) := he.symm ▸ (show label q ∣ a (x-1) from
    (Nat.minFac_dvd _).trans (term_dvd (side_dvd (Y:=Y) hx le_rfl (mem_filter.mpr ⟨hq,hq'⟩))))
  rw [hu,Nat.dvd_add_right h₂] at h₁
  exact (prime_label (pp hp).1).not_dvd_one h₁

private theorem collision_count {Y b x : ℕ} (hx : 2 ≤ x) (hb : b ≤ 1)
    (hu : a x = a (x-1)+1) :
    (#(repeats Y b x):ℝ) ≤ collisions Y x := by
  unfold repeats collisions
  rw [← sum_boole]
  apply sum_le_sum
  intro t ht
  obtain ⟨hp,hq,_,he⟩ := ep ht
  have h₁ := no_cross hx hu hp hq he
  have h₂ := no_cross hx hu hq hp he.symm
  unfold atom signs
  rcases (by omega : b = 0 ∨ b = 1) with rfl|rfl <;>
    split_ifs <;> norm_num <;> grind

private theorem side_le {Y b x : ℕ} (hx : 2 ≤ x) (hb : b ≤ 1) (hu : a x = a (x-1)+1) :
    PrimeSieve.harmonic (pool Y) + width Y b x ≤
      (#(a (x-b)).primeFactors:ℝ) + collisions Y x := by
  have h₁ := (balance Y b x).trans (Nat.add_le_add_right (card_le_card (side_sub hx hb)) _)
  have h₂ : (#(side Y b x):ℝ) ≤ (#(a (x-b)).primeFactors:ℝ) + #(repeats Y b x) := by
    exact_mod_cast h₁
  have he : width Y b x = (#(side Y b x):ℝ)-PrimeSieve.harmonic (pool Y) := by
    unfold width centered
    rw [sum_sub_distrib,sum_boole]
    rfl
  rw [he,add_sub_cancel]
  exact h₂.trans (add_le_add_right (collision_count hx hb hu) _)

private noncomputable def score (Y x : ℕ) :=
  (collisions Y x)^2 + ((width Y 0 x)^2 + (width Y 1 x)^2)

private theorem score_nn (Y x : ℕ) : 0 ≤ score Y x := by
  unfold score
  positivity

private theorem score_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N Y : ℕ, Y^8 ≤ N →
      ∑ x ∈ range N, score Y x ≤ N*(3 + 2*PrimeSieve.harmonic (Pr N) +
        4*PrimeSieve.harmonic (Pr N)*Real.log (1+C*PrimeSieve.harmonic (Pr N))) := by
  obtain ⟨C,hC,h⟩ := cost_bound
  refine ⟨C,hC,?_⟩
  intro N Y hy
  have hy' := (Nat.le_self_pow (by decide : 8 ≠ 0) Y).trans hy
  have hs : pool Y ⊆ Pr N :=
    (filter_subset ..).trans (filter_subset_filter _ (Ioc_subset_Ioc_right hy'))
  have hl : PrimeSieve.harmonic (pool Y) ≤ PrimeSieve.harmonic (Pr N) :=
    sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
  have h8 : (Y:ℝ)^8 ≤ N := by exact_mod_cast hy
  have h4 : (Y:ℝ)^4 ≤ N := by
    rcases Nat.eq_zero_or_pos Y with rfl | hY
    · simp
    exact_mod_cast (Nat.pow_le_pow_right hY (by decide : 4 ≤ 8)).trans hy
  unfold score collisions
  rw [sum_add_distrib,sum_add_distrib]
  linarith [energy Y N,width_energy Y N (by decide : 0 ≤ 1),width_energy Y N (le_refl 1),
    mul_le_mul_of_nonneg_left (h N Y hy') (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

/-- Unit steps where one of the two adjacent terms has few distinct prime factors. -/
noncomputable def sparse (c : ℝ) (N : ℕ) :=
  (range N).filter (fun x => 2 ≤ x ∧ a x = a (x-1)+1 ∧
    ((#(a x).primeFactors:ℝ) ≤ c*Real.log (Real.log N) ∨
     (#(a (x-1)).primeFactors:ℝ) ≤ c*Real.log (Real.log N)))

private theorem score_lower {N Y x : ℕ} {c D : ℝ} (hD : 0 ≤ D)
    (hl : c*Real.log (Real.log N) + D ≤ PrimeSieve.harmonic (pool Y))
    (hx : x ∈ sparse c N) : D^2 ≤ 2*score Y x := by
  obtain ⟨_,hx,hu,hs⟩ := mem_filter.mp hx
  have hp (b : ℕ) (hb : b ≤ 1) (h : (#(a (x-b)).primeFactors:ℝ) ≤ c*Real.log (Real.log N)) :
      D^2 ≤ 2*((collisions Y x)^2+(width Y b x)^2) := by
    have h₁ : D ≤ collisions Y x - width Y b x := by
      linarith [side_le (Y:=Y) hx hb hu]
    nlinarith [sq_nonneg (collisions Y x + width Y b x)]
  unfold score
  rcases hs with h|h
  · linarith [hp 0 (by decide) (by simpa using h),sq_nonneg (width Y 1 x)]
  · linarith [hp 1 le_rfl h,sq_nonneg (width Y 0 x)]

private theorem count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N Y : ℕ, Y^8 ≤ N → ∀ c D : ℝ, 0 ≤ D →
      c*Real.log (Real.log N) + D ≤ PrimeSieve.harmonic (pool Y) →
        (#(sparse c N):ℝ)*D^2 ≤
          2*(N*(3 + 2*PrimeSieve.harmonic (Pr N) +
            4*PrimeSieve.harmonic (Pr N)*Real.log (1+C*PrimeSieve.harmonic (Pr N)))) := by
  obtain ⟨C,hC,h⟩ := score_bound
  refine ⟨C,hC,?_⟩
  intro N Y hy c D hD hl
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (fun x hx => score_lower hD hl hx)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (show sparse c N ⊆ range N from filter_subset ..) (fun x _ _ => score_nn Y x)).trans
    (h N Y hy)) (by norm_num)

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

private theorem hlow :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 2^8 ≤ N → ∃ Y : ℕ, Y^8 ≤ N ∧
      Real.log (Real.log N) ≤ PrimeSieve.harmonic (pool Y) + M := by
  refine ⟨1+2*K+Real.log 16,by have := K_pos; positivity,?_⟩
  intro N hn
  let W := (range (N+1)).filter (fun k => k^8 ≤ N)
  have hw : W.Nonempty := ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩⟩
  let Y := W.max' hw
  have hy : Y^8 ≤ N := (mem_filter.mp (max'_mem _ hw)).2
  have hy2 : 2 ≤ Y := le_max' W 2 (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)
  have hy' : N < (Y+1)^8 := by
    by_contra! hle
    have hh : Y+1 ≤ N := (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans hle
    have hmem : Y+1 ∈ W := mem_filter.mpr ⟨mem_range.mpr (by omega),hle⟩
    have : Y+1 ≤ Y := le_max' W _ hmem
    omega
  have hN : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hY : (1:ℝ) < Y := by exact_mod_cast hy2
  have ht : (Y+1:ℝ) ≤ (Y:ℝ)^2 := by nlinarith [show (2:ℝ) ≤ Y from by exact_mod_cast hy2]
  have hl : Real.log N ≤ 16*Real.log Y := by
    have h := Real.log_le_log (by linarith : (0:ℝ) < N)
      (by exact_mod_cast hy'.le : (N:ℝ) ≤ ((Y+1:ℕ):ℝ)^8)
    have h' := Real.log_le_log (by positivity : (0:ℝ) < Y+1) ht
    rw [Real.log_pow] at h h'
    push_cast at h h'
    linarith
  have hh := Real.log_le_log (Real.log_pos hN) (hl.trans
    (mul_le_mul_of_nonneg_left (pool_floor Y) (by norm_num)))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_exp] at hh
  exact ⟨Y,hy,by linarith⟩

private theorem upper {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      3 + 2*PrimeSieve.harmonic (Pr N) +
      4*PrimeSieve.harmonic (Pr N)*Real.log (1+C*PrimeSieve.harmonic (Pr N)) ≤
        63*Real.log (Real.log N)*Real.log (Real.log (Real.log N)) := by
  have ht := Real.tendsto_log_atTop.comp log_tends
  have ht' := Real.tendsto_log_atTop.comp ht
  filter_upwards [A211384LogCount.mertens,ht.eventually (eventually_ge_atTop 1),
    ht'.eventually (eventually_ge_atTop 1),
    ht'.eventually (eventually_ge_atTop (Real.log (1+6*C)))] with N hN h1 h2 h3
  let H := PrimeSieve.harmonic (Pr N)
  let L := Real.log (Real.log N)
  let M := Real.log L
  change H ≤ 6*L at hN
  change 1 ≤ L at h1
  change 1 ≤ M at h2
  change Real.log (1+6*C) ≤ M at h3
  have hH : 0 ≤ H := sum_nonneg (by intros; positivity)
  have hL : 0 < L := by linarith
  have hM : 0 < M := by linarith
  have h4 : Real.log (1+C*H) ≤ 2*M := by
    have h : 1+C*H ≤ (1+6*C)*L := by linarith [mul_le_mul_of_nonneg_left hN hc]
    have hh := Real.log_le_log (by positivity : 0 < 1+C*H) h
    rw [Real.log_mul (by positivity) hL.ne'] at hh
    change _ ≤ _ + M at hh
    linarith
  change 3+2*H+4*H*Real.log (1+C*H) ≤ 63*L*M
  linarith [mul_le_mul_of_nonneg_left h2 hL.le,mul_le_mul_of_nonneg_right hN hM.le,
    mul_le_mul_of_nonneg_left h4 hH]

/-- At a unit step, a sparse term on either side is exceptional even
with cutoff c log log N, for any c < 1. -/
theorem rate {c : ℝ} (hc : c < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      (#(sparse c N):ℝ)/N ≤
        A * (Real.log (Real.log (Real.log N)) / Real.log (Real.log N)) := by
  obtain ⟨C,hC,h⟩ := count
  obtain ⟨M,_,hm⟩ := hlow
  let d := (1-c)/2
  have hd : 0 < d := by unfold d; linarith
  have ht := Real.tendsto_log_atTop.comp log_tends
  refine ⟨126/d^2,by positivity,?_⟩
  filter_upwards [upper hC,eventually_ge_atTop (2^8),
    ht.eventually (eventually_ge_atTop (M/d)),ht.eventually (eventually_gt_atTop 0)]
    with N hU hn h₁ h₂
  let L := Real.log (Real.log N)
  let T := Real.log L
  change 0 < L at h₂
  change M/d ≤ L at h₁
  have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨Y,hy,hy'⟩ := hm N hn
  change L ≤ _ at hy'
  have hD : c*L + d*L ≤ PrimeSieve.harmonic (pool Y) := by
    have hM := (div_le_iff₀ hd).mp h₁
    have he : 2*d*L = L-c*L := by unfold d; ring
    linarith
  have hs : (#(sparse c N):ℝ)*(d*L)^2 ≤ 2*(N*(63*L*T)) :=
    (h N Y hy c (d*L) (by positivity) hD).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hp.le) (by norm_num))
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (d*L)^2)
  refine hs.trans (le_of_eq ?_)
  change 2*((N:ℝ)*(63*L*T)) = 126/d^2*(T/L)*N*(d*L)^2
  field_simp
  ring

theorem density_zero {c : ℝ} (hc : c < 1) :
    Tendsto (fun N : ℕ => (#(sparse c N):ℝ)/N) atTop (𝓝 0) := by
  obtain ⟨A,_,h⟩ := rate hc
  have ht := Real.tendsto_log_atTop.comp log_tends
  have hv := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul A
  rw [mul_zero] at hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall (fun _ => by positivity)) h

end A211384Collisions
