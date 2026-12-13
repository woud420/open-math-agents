import A211384BoxTransverse

/-!
# A large prime factor of X forces larger growth at prime squares

If a(p)=RL with R prime, at most 2L+1 earlier prime pairs q−1,q
can have a term divisible by R. Applying the shifted denominator test
to the other pairs bounds R directly, without any primality assumption
on p or on the half-index m.
-/

namespace A211384Transverse
open Filter Finset SuperGrowth A211384Box
open OMA.S_oeis_a211384
set_option maxHeartbeats 1500000

private theorem count {p R L : ℕ} (hr : 0<R) (he : a p=R*L)
    {s : Finset ℕ} (hs : ∀ q ∈ s, 0<q ∧ q<p) (i : ℕ) :
    #(s.filter fun q => R ∣ a (q-i)) ≤ L + i := by
  let t := s.filter fun q => R ∣ a (q-i)
  let u := t.filter fun q => i≤q
  have hu : #u ≤ L := by
    rw [←card_range L]
    have hdiv (q : ℕ) (hq : q ∈ u) : R ∣ a (q-i) :=
      (mem_filter.mp (mem_filter.mp hq).1).2
    apply card_le_card_of_injOn (fun q => a (q-i)/R)
    · intro q hq
      have h₁ := (hs q (mem_filter.mp (mem_filter.mp hq).1).1).2
      have h₂ := increasing (show q-i < p by omega)
      rw [he,mul_comm R L] at h₂
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr h₂)
    intro q hq w hw h
    have h₁ := (mem_filter.mp hq).2
    have h₂ := (mem_filter.mp hw).2
    have h₃ : q-i=w-i := increasing.injective (by
      have := congrArg (R*·) (show a (q-i)/R=a (w-i)/R from h)
      rwa [Nat.mul_div_cancel' (hdiv q hq),Nat.mul_div_cancel' (hdiv w hw)] at this)
    omega
  have he' : t ⊆ u ∪ range i := by
    intro q hq
    rcases le_or_gt i q with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hq,h⟩))
    exact mem_union.mpr (.inr (mem_range.mpr h))
  exact (card_le_card he').trans ((card_union_le ..).trans (by rw [card_range];omega))

theorem exceptions {p R L : ℕ} (hr : R.Prime) (he : a p=R*L)
    {s : Finset ℕ} (hs : ∀ q ∈ s, 0<q ∧ q<p) :
    #(s.filter fun q => L < common p q) ≤ 2*L+1 := by
  let u (i : ℕ) := s.filter fun q => R ∣ a (q-i)
  have hu : (s.filter fun q => L < common p q) ⊆ u 0 ∪ u 1 := by
    intro q hq
    obtain ⟨hq,hl⟩ := mem_filter.mp hq
    have h₁ : R ∣ common p q := by
      by_contra hn
      have h₂ : common p q ∣ R*L := by rw [←he]; exact Nat.gcd_dvd_right ..
      have h₃ := (hr.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left h₂
      have h₄ : 0<L := Nat.pos_of_mul_pos_left
        (by rw [←he];exact (Nat.zero_le _).trans_lt (increasing ((hs q hq).1.trans (hs q hq).2)))
      exact hl.not_ge (Nat.le_of_dvd h₄ h₃)
    rcases hr.dvd_mul.mp (h₁.trans (Nat.gcd_dvd_left ..)) with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hq,h⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hq,h⟩))
  have hx : #(u 0) ≤ L+0 := count hr.pos he hs 0
  have hy : #(u 1) ≤ L+1 := count hr.pos he hs 1
  exact (card_le_card hu).trans ((card_union_le ..).trans (by omega))

theorem large_prime_cost (Q₀ T : ℕ) (hq₀ : 0<Q₀) :
    ∀ᶠ p : ℕ in atTop, ∀ n H R L : ℕ, ∀ s : Finset ℕ,
      H≤p^T → a (p^2) ≤ H * a p ^ 2 → a p=R*L → R.Prime → p≤Q₀*n →
      (∀ q ∈ s, q.Prime ∧ n≤q ∧ q<p) →
      s.card*a n ≤ 4*L*H*a p := by
  filter_upwards [transverse Q₀ T hq₀,eventually_gt_atTop 0]
    with p ht hp n H R L s hH ha he hr hn hs
  have hx : 0<a p := (Nat.zero_le _).trans_lt (increasing hp)
  have hl : 0<L := Nat.pos_of_mul_pos_left (by rwa [←he])
  have hh : 0<H := Nat.pos_of_mul_pos_right (lt_of_lt_of_le
    ((Nat.zero_le _).trans_lt (increasing (pow_pos hp 2))) ha)
  by_cases hnp : n≤p
  · let u := s.filter fun q => L < common p q
    let v := s.filter fun q => ¬ L < common p q
    have hu : #u ≤ 2*L+1 := exceptions hr he (fun q hq => ⟨(hs q hq).1.pos,(hs q hq).2.2⟩)
    have hv := ht n H L v hH ha hn (fun q hq => by
      obtain ⟨hq,hg⟩ := mem_filter.mp hq
      exact ⟨(hs q hq).1,(hs q hq).2.1,(hs q hq).2.2,le_of_not_gt hg⟩)
    have hs' : #u + #v = #s := card_filter_add_card_filter_not ..
    have hu' := Nat.mul_le_mul (show #u ≤ 3*L*H from
      (show #u ≤ 3*L by omega).trans (Nat.le_mul_of_pos_right _ hh)) (increasing.monotone hnp)
    rw [←hs',add_mul]
    exact (Nat.add_le_add hu' hv).trans (le_of_eq (by ring))
  have h₀ : s=∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
    hnp ((hs q hq).2.1.trans (hs q hq).2.2.le)
  simp [h₀]

theorem large_prime (T : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ m H R L : ℕ, p≤2*m → 3*m≤2*p →
      H≤p^T → a (p^2) ≤ H * a p ^ 2 → a p=R*L → R.Prime →
      (p:ℝ)*a m*R < 96*(H:ℝ)*(a p:ℝ)^2*Real.log p := by
  filter_upwards [large_prime_cost 2 T (by decide),interval (by norm_num : (0:ℝ)<2/3)
    (by norm_num : (2:ℝ)/3<3/4) (by norm_num),eventually_gt_atTop 1]
    with p ht hi hp m H R L h₁ h₂ hH hA he hr
  have hp₀ : (1:ℝ)<p := by exact_mod_cast hp
  have hs : ∀ q ∈ primes (2/3) (3/4) p, q.Prime ∧ m≤q ∧ q<p := by
    intro q hq
    obtain ⟨hpr,hl,hu⟩ := prime_mem (by norm_num) hq
    have hm : m ≤ q := by
      have h₂' : 3*(m:ℝ) ≤ 2*p := by exact_mod_cast h₂
      exact_mod_cast (show (m:ℝ) ≤ q by linarith)
    have hqp : q < p := by exact_mod_cast (show (q:ℝ) < p by linarith)
    exact ⟨hpr,hm,hqp⟩
  have hb := ht m H R L _ hH hA he hr h₁ hs
  have hb' : ((primes (2/3) (3/4) p).card:ℝ)*a m ≤ 4*(L:ℝ)*H*a p := by exact_mod_cast hb
  have hm₀ : (0:ℝ)<a m := by exact_mod_cast (Nat.zero_le _).trans_lt (increasing (by omega : 0<m))
  have hR : (0:ℝ)<R := by exact_mod_cast hr.pos
  have he' : (a p:ℝ) = R*(L:ℝ) := by exact_mod_cast he
  linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hi hm₀) hR,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb' (Real.log_pos hp₀).le) hR.le,
    congrArg (fun y : ℝ => y*H*a p*Real.log p) he']

end A211384Transverse

#print axioms A211384Transverse.large_prime
