import A211384WidePrimeSeparate

/-!
# Pairwise separate prime sources

Select any collection S of final indices n=qt with q>p prime and
t<p. When (4^u Z W^(|S|−1))²≤A each selected n has a prime above
u of multiplicity one missing Z, the small divisor terms and every
other selected term. This prime comes from a simple rounding factor
at qj for some divisor j of t.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2200000

def targets (p : ℕ) := (bigPrimes p).image fun q => q*((p^2-1)/q)

theorem target_index {p q t : ℕ} (hq : p<q) (hl : p*(p-1)≤q*t) (hu : q*t<p^2) :
    (p^2-1)/q=t := by
  have h₀ : 0<q := by omega
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul h₀).mpr
    rw [Nat.succ_mul,mul_comm t]
    rw [Nat.mul_sub,mul_one] at hl
    rw [sq] at hu ⊢
    omega
  exact (Nat.le_div_iff_mul_le h₀).mpr (by rw [mul_comm];omega)

theorem target_prime {p n : ℕ} (hp : 2≤p) (hn : n∈targets p) :
    p*(p-1)≤n ∧ n<p^2 ∧ ∃ q t : ℕ, p<q ∧ q.Prime ∧ 0<t ∧ t<p ∧ n=q*t := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
  obtain ⟨h₀,h₁,t,ht,ht',hl,hu⟩ := big_prime_witness hp hq
  rw [target_index h₀ hl hu]
  exact ⟨hl,hu,q,t,h₀,h₁,ht,ht',rfl⟩

theorem targets_card {p : ℕ} (hp : 2≤p) : #(targets p)=#(bigPrimes p) := by
  apply card_image_of_injOn
  intro q hq r hr h
  obtain ⟨hq₀,hq',t,ht,ht',hl,hu⟩ := big_prime_witness hp hq
  obtain ⟨hr₀,hr',s,hs,hs',hl',hu'⟩ := big_prime_witness hp hr
  change q*((p^2-1)/q)=r*((p^2-1)/r) at h
  rw [target_index hq₀ hl hu,target_index hr₀ hl' hu'] at h
  have h₀ := hq'.dvd_mul.mp (show q∣r*s by rw [←h];exact dvd_mul_right ..)
  exact (Nat.prime_dvd_prime_iff_eq hq' hr').mp
    (h₀.resolve_right (fun h' => hq₀.not_ge ((Nat.le_of_dvd hs h').trans hs'.le)))

theorem prime_sources (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, ∀ e D : ℕ, 5*D+7≤e →
      a (p^2)=a p^e → window p≤a p^D →
        (1/2-ε)*(p:ℝ)≤#(targets p) ∧
        ∀ S⊆targets p, ∀ u Z : ℕ, 0<Z →
          (4^u*Z*window p^(#S-1))^2 ≤ a (p^2) →
          ∀ n∈S, ∃ q t j r : ℕ, p<q ∧ q.Prime ∧ 0<t ∧ t<p ∧ n=q*t ∧ j∈t.divisors ∧
            u<r ∧ r.Prime ∧ ¬r∣Z ∧ r∣a n ∧ (a n).factorization r=1 ∧
            (∀ m∈S, m≠n → ¬r∣a m) ∧ r∣round (q*j) ∧ ¬r∣before n (q*j) ∧
            (round (q*j)).factorization r=1 ∧ (r-1)*modulus (q*j)≤a (q*j-1) := by
  filter_upwards [prime_budget ε hε,eventually_ge_atTop 5] with p hb hp e D he ha hw
  obtain ⟨h₀,h₁⟩ := hb e D he ha hw
  refine ⟨by rwa [targets_card (by omega)],fun S hS u Z hz hsize n hn => ?_⟩
  have h₂ := hS hn
  obtain ⟨q,hq,heq⟩ := mem_image.mp h₂
  obtain ⟨hq₀,hq',t,ht,ht',hl,hu,hcost,_⟩ := h₁ q hq
  rw [target_index hq₀ hl hu] at heq
  subst n
  have h₃ (m : ℕ) (hm : m∈S.erase (q*t)) :
      m≠q*t ∧ a m≤a (q*t)+window p ∧ a (q*t)≤a m+window p := by
    obtain ⟨hne,hm'⟩ := mem_erase.mp hm
    obtain ⟨hl',hu',_⟩ := target_prime (by omega) (hS hm')
    have h₄ := increasing.monotone hl'
    have h₅ := increasing.monotone hl
    have h₆ := increasing hu
    have h₇ := increasing hu'
    unfold window
    exact ⟨hne,by omega,by omega⟩
  have h₄ := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp (hsize.trans_lt hcost)
  rw [←card_erase_of_mem hn] at h₄
  obtain ⟨r,hr,hpr,hzr,hd,hk,he',hm⟩ := distinct_large (Nat.mul_pos hq'.pos ht) hz h₃ h₄
  obtain ⟨j,hj,h₅,h₆,h₇,h₈⟩ := source_factor hq' ht ht' (by omega) hpr hd he' hk
  exact ⟨q,t,j,r,hq₀,hq',ht,ht',rfl,hj,hr,hpr,hzr,hd,hk,
    fun m hm' hne => hm m (mem_erase.mpr ⟨hne,hm'⟩),h₅,h₆,h₇,h₈⟩

#print axioms prime_sources
end A211384Wide
