import A211384Jump17Third

/-!
# Few complementary factors fit below the threshold

Removing at most one exceptional prime, no more than two other primes
can have complementary factors below 12000.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

private theorem thin_card (hn : 0<n) (hs : H≤B^k) (hB : 0<B)
    (hb : B*H≤n) {s : Finset ℕ} (hsub : s⊆n.primeFactors)
    (hsmall : ∀ q ∈ s, n/q<H) : s.card≤k := by
  have ht : ∀ p ∈ s, B≤p := by
    intro p hp
    have h := (Nat.div_lt_iff_lt_mul (Nat.prime_of_mem_primeFactors (hsub hp)).pos).mp (hsmall p hp)
    by_contra! h'
    have := Nat.mul_le_mul_right H h'.le
    rw [mul_comm H] at h
    omega
  by_contra! h₀
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<s.card by omega)
  have hs' : k ≤ (s.erase p).card := by rw [Finset.card_erase_of_mem hp];omega
  have h₁ : B^k ≤ ∏ q ∈ s.erase p, q := by
    apply (Nat.pow_le_pow_right hB hs').trans
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => ht i (Finset.mem_erase.mp hi).2)
  have hv : (∏ q ∈ s.erase p, q) * p ∣ n := by
    rw [Finset.prod_erase_mul s (fun x => x) hp]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  have h₂ := Nat.le_of_dvd hn hv
  have h₃ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hsub hp))
  have h₄ := Nat.le_of_mul_le_mul_right (h₂.trans_eq h₃.symm) (Nat.prime_of_mem_primeFactors (hsub hp)).pos
  have := hsmall p hp
  omega

private theorem few_mod (hn : 1<n) (hH : 0<H) (hc : n.primeFactors.card≤k)
    (ha : ∀ p ∈ n.primeFactors, n/p<H) : M n ≤ a H^k := by
  let P := ∏ p ∈ n.primeFactors, a (n/p)
  have hP : M n ∣ P := A211384Drop.from_cofactors (by omega)
    (fun p hp => Finset.dvd_prod_of_mem (fun p => a (n/p)) hp)
  have hh : 0<P := Finset.prod_pos (s:=n.primeFactors) (f:=fun p => a (n/p)) (fun p hp => pos (n/p) (Nat.div_pos
    (Nat.le_of_dvd (by omega : 0<n) (Nat.dvd_of_mem_primeFactors hp))
    (Nat.prime_of_mem_primeFactors hp).pos))
  have hl : P ≤ ∏ _ ∈ n.primeFactors, a H :=
    Finset.prod_le_prod (s:=n.primeFactors) (f:=fun p => a (n/p)) (g:=fun _ => a H)
      (fun _ _ => Nat.zero_le _) (fun i hi => increasing.monotone (ha i hi).le)
  rw [Finset.prod_const] at hl
  exact ((Nat.le_of_dvd hh hP).trans hl).trans (Nat.pow_le_pow_right (pos H hH) hc)

private theorem bridge {u v w t : ℕ} (h : u ≤ v^4) (h₂ : 2^148*v^4≤w) (h₃ : w≤t) : 2^148*u≤t :=
  (Nat.mul_le_mul_left _ h).trans (h₂.trans h₃)

theorem no_all_small (hn : 1664100<n)
    (ha : ∀ p ∈ n.primeFactors, n/p<60000) : 2^148*M n ≤ a n :=
  by
  have hc : n.primeFactors.card≤4 := thin_card (by omega) (B:=27) (by decide)
    (by decide) (by omega) (Finset.Subset.refl _) ha
  exact bridge (few_mod (by omega) (by decide) hc ha) A211384Jump17.aggregate (increasing.monotone (by omega))

theorem one_large (hn : 2500000<n) (hp : p.Prime) (h : n=p*z)
    (ha : ∀ q ∈ n.primeFactors, q≠p → n/q<12000) (hb : 0<B)
    (hc : ∀ y, 0<y → p*y<12000 → mult p y≤B) :
    M n ≤ B^2 * a z := by
  have hz := Nat.pos_of_mul_pos_left (show 0<p*z by omega)
  let s := n.primeFactors.erase p
  have hsmall : ∀ q ∈ s, n/q<12000 := fun q hq => ha q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
  have hsize : s.card≤2 := thin_card (by omega) (B:=200) (by decide)
    (by decide) (by omega) (Finset.erase_subset _ _) hsmall
  have hzq : ∀ q ∈ s, q∣z := by
    intro q hq
    obtain ⟨hnq,hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    rw [h] at hd
    exact (hpr.dvd_mul.mp hd).resolve_left (fun hh => hnq ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hh))
  have hpos : ∀ q ∈ s, 0<z/q := fun q hq => Nat.div_pos (Nat.le_of_dvd hz (hzq q hq))
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).pos
  have he : ∀ q ∈ s, n/q=p*(z/q) := fun q hq => by rw [h,Nat.mul_div_assoc p (hzq q hq)]
  let f := fun q => mult p (z/q)
  have hP : M n ∣ (∏ q ∈ s, f q) * a z := by
    apply A211384Drop.from_cofactors (by omega)
    intro q hq
    by_cases hqp : q=p
    · rw [hqp,h,Nat.mul_div_cancel_left _ hp.pos]
      exact dvd_mul_left ..
    have hs : q ∈ s := Finset.mem_erase.mpr ⟨hqp,hq⟩
    rw [he q hs,mult_eq]
    exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem f hs) (term_dvd (Nat.div_dvd_of_dvd (hzq q hs)))
  have hpos' : 0 < ∏ q ∈ s, f q :=
    Finset.prod_pos (fun q hq => hp.pos.trans_le (mult_lower (hpos q hq) _))
  apply (Nat.le_of_dvd (Nat.mul_pos hpos' (pos _ hz)) hP).trans
  apply Nat.mul_le_mul_right
  have hl : (∏ q ∈ s, f q) ≤ ∏ _ ∈ s, B := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    exact hc _ (hpos q hq) (by rw [←he q hq];exact hsmall q hq)
  rw [Finset.prod_const] at hl
  exact hl.trans (Nat.pow_le_pow_right hb hsize)

end A211384Jump17
#print axioms A211384Jump17.no_all_small
#print axioms A211384Jump17.one_large
