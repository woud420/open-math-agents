import A211384ABCUpperScale
import A211384ABCPellUpperSeparation

/-!
# Counting exceptional upper cubes in a dyadic interval

For fixed coefficients d,j,I and a large interval [T,2T] of values
of m, at most one prime index survives the separation test.
-/

namespace A211384Bridge.UpperPower
open A211384ABC Filter Finset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000000000000

def upperParameter (p : ℕ) : ℕ :=
  let H := (a (p^2)-a p)/(a p*a (p-1))
  (a ((p+1)/2)+1)/H

def upperException (p : ℕ) : Prop :=
  p.Prime ∧ a (p^2)=a (p^2-1)+1 ∧
    mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 10000000000000 ≤ a (p^2) ∧
    ∃ q r : ℕ, q.Prime ∧ p+1=2*q ∧ r.Prime ∧ a q=r^3 ∧ (a p)^9 ≤ (a q)^20

private def Entry (p d j I : ℕ) : Prop :=
  let m := upperParameter p
  ∃ N r c : ℕ, 100≤N ∧ N^1000000≤ m ∧
    0<d ∧ d≤N ∧ 0<j ∧ j≤N ∧ 0<I ∧ I≤N ∧
    a ((p+1)/2)=r^3 ∧
    (∀ t : ℕ, d*I≠t^2) ∧ 6*j≠5*d ∧
    j*r^3+4*d*m^2+j=2*d*m^3+(j+d)*m ∧
    d*I*c^6+d*d*(2*m+1)=d*(d*((r^3+m)^2+m^2)+j)

private theorem entries :
    ∀ᶠ p : ℕ in atTop, upperException p → ∃ d j I : ℕ, Entry p d j I := by
  filter_upwards [cube_scale 6] with p hp hx
  obtain ⟨h₀,h₁,h₂,q,r,hq,hpq,hr,he,h₃⟩ := hx
  obtain ⟨m,N,d,j,I,c,hn,hN,hH,hd,hd',hj,hj',hi,hi',hm,_,_,hc,hc',hsq,_,_,hne⟩ :=
    ((hp h₀ h₁ q r hq hpq hr he).resolve_left (not_lt.mpr h₂)).resolve_left (not_lt.mpr h₃)
  have h₄ : upperParameter p=m := by
    have h₅ := (Nat.one_le_pow 25000000 _ (show 0<N by omega)).trans hH
    unfold upperParameter
    rw [show (p+1)/2=q by omega,hm]
    exact Nat.mul_div_cancel _ h₅
  refine ⟨d,j,I,?_⟩
  unfold Entry
  rw [h₄,show (p+1)/2=q by omega]
  exact ⟨N,r,c,hn,hN,hd,hd',hj,hj',hi,hi',he,hsq,
    hne 6 5 (by decide) (by decide) le_rfl (by decide),hc,hc'⟩

private theorem gap {p q d j I : ℕ} (hp : Entry p d j I) (hq : Entry q d j I)
    (h : upperParameter p < upperParameter q) :
    (3*upperParameter p-2)^11 < (3*upperParameter q-2)^10 := by
  obtain ⟨N,r,c,hn,hN,hd,hd',hj,hj',hi,hi',_,hsq,hne,he,hc⟩ := hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,he',hc'⟩ := hq
  exact slope_separation hn hN hd hd' hj hj' hi hi' hsq hne h he hc he' hc'

private theorem unique {p q d j I T : ℕ} (hp : Entry p d j I) (hq : Entry q d j I)
    (hp₀ : upperException p) (hq₀ : upperException q)
    (ht : 10^10≤T)
    (h : upperParameter p ∈ Icc T (2*T)) (h' : upperParameter q ∈ Icc T (2*T)) :
    p=q := by
  have h₁ := mem_Icc.mp h
  have h₂ := mem_Icc.mp h'
  have h₃ (x y : ℕ) (hx : T≤x) (hy : y≤2*T) :
      (3*y-2)^10 ≤ (3*x-2)^11 := calc
    _ ≤ (10*(3*x-2))^10 := by gcongr;omega
    _ = 10^10*(3*x-2)^10 := mul_pow ..
    _ ≤ (3*x-2)*(3*x-2)^10 := by gcongr;omega
    _ = _ := (pow_succ' ..).symm
  have he : upperParameter p=upperParameter q := by
    rcases lt_trichotomy (upperParameter p) (upperParameter q) with h|h|h
    · exact False.elim ((gap hp hq h).not_ge (h₃ _ _ h₁.1 h₂.2))
    · exact h
    exact False.elim ((gap hq hp h).not_ge (h₃ _ _ h₂.1 h₁.2))
  obtain ⟨_,r,_,_,_,_,_,hj,_,_,_,hr,_,_,hc,_⟩ := hp
  obtain ⟨_,s,_,_,_,_,_,_,_,_,_,hs,_,_,hc',_⟩ := hq
  rw [he] at hc
  have h₄ : r^3=s^3 := Nat.eq_of_mul_eq_mul_left hj (by omega)
  have h₅ := increasing.injective (hr.trans (h₄.trans hs.symm))
  obtain ⟨_,_,_,_,_,_,he₁,_⟩ := hp₀
  obtain ⟨_,_,_,_,_,_,he₂,_⟩ := hq₀
  omega

theorem upper_count :
    ∃ p₀ : ℕ, ∀ T : ℕ, 10^10≤T → ∀ s : Finset ℕ,
      (∀ p ∈ s, p₀≤p ∧ upperException p ∧ upperParameter p ∈ Icc T (2*T)) →
      s.card^1000000 ≤ (2*T)^3 := by
  classical
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.1 entries
  refine ⟨p₀,?_⟩
  intro T ht s hs
  have hw : ∀ p ∈ s, ∃ d j I : ℕ, Entry p d j I := fun p hp =>
    hp₀ p (hs p hp).1 (hs p hp).2.1
  choose! d j I h using hw
  let t := (range (2*T+1)).filter fun n => 0<n ∧ n^1000000≤2*T
  let N := t.card
  have ht₁ (n : ℕ) (hn : 0<n) (hn' : n^1000000≤2*T) : n∈t := by
    have h₀ := (Nat.le_self_pow (by decide : 1000000≠0) n).trans hn'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hn,hn'⟩
  have ht₂ : N^1000000≤2*T := by
    have ht₃ : t.Nonempty := ⟨1,ht₁ 1 (by decide) (by rw [one_pow];omega)⟩
    let M := t.max' ht₃
    have hM : M^1000000≤2*T := (mem_filter.mp (t.max'_mem ht₃)).2.2
    have h₀ : t⊆Icc 1 M := fun n hn =>
      mem_Icc.mpr ⟨(mem_filter.mp hn).2.1,le_max' t n hn⟩
    have h₁ := card_le_card h₀
    rw [Nat.card_Icc] at h₁
    exact (Nat.pow_le_pow_left (by unfold N;omega) _).trans hM
  have hh : s.card≤(t ×ˢ t ×ˢ t).card := by
    apply card_le_card_of_injOn (fun p => (d p,j p,I p))
    · intro p hp
      obtain ⟨L,_,_,_,hL,hd,hd',hj,hj',hi,hi',_⟩ := h p hp
      have h₀ := hL.trans (mem_Icc.mp (hs p hp).2.2).2
      exact mem_product.mpr ⟨ht₁ _ hd ((Nat.pow_le_pow_left hd' _).trans h₀),
        mem_product.mpr ⟨ht₁ _ hj ((Nat.pow_le_pow_left hj' _).trans h₀),
        ht₁ _ hi ((Nat.pow_le_pow_left hi' _).trans h₀)⟩⟩
    intro p hp q hq he
    simp only [Prod.mk.injEq] at he
    have h₀ := h p hp
    rw [he.1,he.2.1,he.2.2] at h₀
    exact unique h₀ (h q hq) (hs p hp).2.1 (hs q hq).2.1 ht (hs p hp).2.2 (hs q hq).2.2
  rw [card_product,card_product,show t.card*(t.card*t.card)=N^3 by unfold N;ring] at hh
  apply (Nat.pow_le_pow_left hh _).trans
  rw [←pow_mul,mul_comm 3,pow_mul]
  exact Nat.pow_le_pow_left ht₂ _

/-- Global count via dyadic intervals in m. -/
theorem upper_total :
    ∃ p₀ : ℕ, ∀ X : ℕ, ∀ s : Finset ℕ,
      (∀ p ∈ s, p₀≤p ∧ upperException p ∧ upperParameter p ≤ X) →
      s.card^1000000 ≤ (Nat.log 2 X+1)^1000000*(2*X)^3 := by
  classical
  obtain ⟨p₁,h₁⟩ := upper_count
  obtain ⟨p₂,h₂⟩ := eventually_atTop.1 entries
  refine ⟨max p₁ p₂,?_⟩
  intro X s hs
  let t (n : ℕ) := s.filter (fun p => Nat.log 2 (upperParameter p)=n)
  have hM (p : ℕ) (hp : p∈s) : 2*10^10≤upperParameter p := by
    obtain ⟨_,_,_,N,_,_,hn,hN,_⟩ := h₂ p ((le_max_right ..).trans (hs p hp).1) (hs p hp).2.1
    have h₃ := Nat.pow_le_pow_left hn 6
    have h₄ := (Nat.pow_le_pow_right (by omega : 0<N) (by decide : 6≤1000000)).trans hN
    omega
  have ht (n : ℕ) (p : ℕ) (hp : p∈t n) :
      upperParameter p ∈ Icc (2^n) (2*2^n) := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    rw [←he]
    have h₃ := hM p hp
    exact mem_Icc.mpr ⟨Nat.pow_log_le_self _ (by omega),by
      rw [←pow_succ'];exact (Nat.lt_pow_succ_log_self (by decide) _).le⟩
  let J := range (Nat.log 2 X+1)
  have hJ : J.Nonempty := nonempty_range_iff.mpr (by omega)
  let M := J.sup (fun n => (t n).card)
  have h₃ : M^1000000≤(2*X)^3 := by
    obtain ⟨n,_,h₄⟩ := exists_mem_eq_sup J hJ (fun n => (t n).card)
    unfold M
    rw [h₄]
    by_cases hne : (t n).Nonempty
    · obtain ⟨p,hp⟩ := hne
      have h₅ := mem_Icc.mp (ht n p hp)
      have h₆ := hM p (mem_filter.mp hp).1
      have h₇ : 2^n≤X := h₅.1.trans (hs p (mem_filter.mp hp).1).2.2
      apply (h₁ (2^n) (by omega) (t n) ?_).trans (by gcongr)
      intro q hq
      have h₈ := hs q (mem_filter.mp hq).1
      exact ⟨(le_max_left ..).trans h₈.1,h₈.2.1,ht n q hq⟩
    rw [not_nonempty_iff_eq_empty.mp hne,card_empty,zero_pow (by decide)]
    exact Nat.zero_le _
  have hm (p : ℕ) (hp : p∈s) : Nat.log 2 (upperParameter p)∈J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone (hs p hp).2.2))
  have h₄ := sum_fiberwise_of_maps_to (g:=fun p => Nat.log 2 (upperParameter p))
    hm (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h₄
  have h₅ : s.card≤(Nat.log 2 X+1)*M := calc
    _ = ∑ n ∈ J, (t n).card := h₄.symm
    _ ≤ ∑ _ ∈ J, M := sum_le_sum (fun n hn => le_sup (f:=fun i => (t i).card) hn)
    _ = _ := by simp [J]
  apply (Nat.pow_le_pow_left h₅ _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ h₃

end A211384Bridge.UpperPower

#print axioms A211384Bridge.UpperPower.upper_count

#print axioms A211384Bridge.UpperPower.upper_total
