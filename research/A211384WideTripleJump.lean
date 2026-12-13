import A211384WideTripleSearch
import A211384WideWindow
import A211384WideCurvature

/-!
# Width of the three half-index increments

At u and its neighbors 6u±1, all prime divisors are large.
The two outside increments are tiny. Bound the middle increment
by the lcm of the terms at 3u and 2u times a small extra factor.
-/

namespace A211384Wide
open Finset A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 5000

def roughBelow (p t : ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q^1326≤p/8 → ¬q∣t

theorem rough_site {p : ℕ} (hp : 2^1330≤p) :
    ∃ u : ℕ, 0<u ∧ lower p≤6*u-2 ∧ 6*u+1≤half p ∧
      roughBelow p u ∧ roughBelow p (6*u-1) ∧ roughBelow p (6*u+1) := by
  obtain ⟨h₀,h₁,_⟩ := bounds (show 100≤p by omega)
  obtain ⟨u,h₂,h₃,h⟩ := Triple.rough_triple (show 4^663≤p/8 by omega) (lower p+1)
  exact ⟨u,by omega,by omega,by omega,fun _ hq hs => (h _ hq hs).1,
    fun _ hq hs => (h _ hq hs).2.1,fun _ hq hs => (h _ hq hs).2.2⟩

private theorem rough_tail {p t : ℕ} {T : Finset ℕ} (hp : 2^1330≤p)
    (ht : 0<t) (ht' : t≤p^2) (hs : T⊆t.primeFactors)
    (h : ∀ q∈T, p/8<q^1326) :
    ∃ y, 0<y ∧ y^1400 < p^2799 ∧ (∏ q∈T,a (t/q)) ≤ a y^2800 := by
  have h₀ (q : ℕ) (hq : q∈T) : p<q^1400 := by
    have h₁ := h q hq
    have h₂ := (Nat.prime_of_mem_primeFactors (hs hq)).two_le
    have h₃ : p<8*q^1326 := by omega
    have h₄ : 8≤q^74 := (by decide : 8≤2^74).trans (Nat.pow_le_pow_left h₂ _)
    exact h₃.trans_le ((Nat.mul_le_mul_right _ h₄).trans_eq (by rw [←pow_add]))
  have hcard : #T≤2800 := by
    have h₁ : p^#T ≤ p^2800 := by
      calc
        _ = ∏ _ ∈ T, p := by simp
        _ ≤ ∏ q ∈ T, q^1400 := prod_le_prod (fun q hq => (h₀ q hq).le)
        _ = (∏ q ∈ T, q)^1400 := by rw [prod_pow]
        _ ≤ t^1400 := Nat.pow_le_pow_left (Nat.le_of_dvd ht
          ((Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd t))) _
        _ ≤ (p^2)^1400 := Nat.pow_le_pow_left ht' _
        _ = _ := by rw [←pow_mul]
    exact (Nat.pow_le_pow_iff_right (by omega : 1<p)).mp h₁
  rcases T.eq_empty_or_nonempty with hT|hT
  · subst T
    refine ⟨1,by decide,by rw [one_pow]; exact Nat.one_lt_pow (by decide) (by omega),?_⟩
    rw [prod_empty]
    exact Nat.one_le_pow _ _ (pos 1 (by decide))
  let r := T.min' hT
  have hr : r∈T := min'_mem ..
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (hs hr)
  let y := t/r
  have hy : 0<y := Nat.div_pos (Nat.le_of_dvd ht hd) hpr.pos
  have h₁ : y^1400 < p^2799 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p)
    calc
      y^1400 * p < y^1400*r^1400 := Nat.mul_lt_mul_of_pos_left (h₀ r hr) (by positivity)
      _ = t^1400 := by rw [←mul_pow,Nat.div_mul_cancel hd]
      _ ≤ (p^2)^1400 := Nat.pow_le_pow_left ht' _
      _ = p^2799*p := by rw [←pow_mul,←pow_succ]
  refine ⟨y,hy,h₁,?_⟩
  calc
    _ ≤ ∏ _ ∈ T,a y := prod_le_prod (fun q hq =>
      SuperGrowth.increasing.monotone (Nat.div_le_div_left (min'_le _ _ hq) hpr.pos))
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (pos _ hy) hcard

theorem outer_jump {p t : ℕ} (hp : 2^1330≤p) (ht : 3≤t) (ht' : t≤p^2)
    (h : roughBelow p t) :
    ∃ y, 0<y ∧ y^1400<p^2799 ∧ a t≤a (t-1)+a y^2800 := by
  have h₀ (q : ℕ) (hq : q∈t.primeFactors) : p/8<q^1326 := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact lt_of_not_ge (fun he => h q hpr he hd)
  obtain ⟨y,hy,hy',h₁⟩ := rough_tail hp (show 0<t by omega) ht' (subset_refl _) h₀
  have h₂ : 0<∏ q∈t.primeFactors,a (t/q) := by
    apply prod_pos
    intro q hq
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact pos _ (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpr.pos)
  have h₃ := Nat.le_of_dvd h₂ (lcm_dvd_of_cofactors (fun q hq => dvd_prod_of_mem _ hq)
    (show 0<t by omega))
  refine ⟨y,hy,hy',?_⟩
  rw [recurrence t ht,add_mul,one_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (h₃.trans h₁)

theorem middle_jump {p u : ℕ} (hp : 2^1330≤p) (hu : 0<u) (hu' : 6*u≤p^2)
    (h : roughBelow p u) :
    ∃ y, 0<y ∧ y^1400<p^2799 ∧ a (6*u)≤a (6*u-1)+(a (3*u)/a u)*a (2*u)*a y^2800 := by
  let T := (6*u).primeFactors.erase 2 |>.erase 3
  have hs : T ⊆ (6*u).primeFactors := (erase_subset ..).trans (erase_subset ..)
  have h₀ (q : ℕ) (hq : q∈T) : p/8<q^1326 := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (hs hq)
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hq
    have h₃ := (mem_erase.mp h₂).1
    have h₄ : ¬q∣6 := by
      rw [show 6=2*3 by decide,hpr.dvd_mul]
      exact fun h₄ => h₄.elim (fun h' => h₃ ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h'))
        (fun h' => h₁ ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h'))
    exact lt_of_not_ge (fun he => h q hpr he ((hpr.dvd_mul.mp hd).resolve_left h₄))
  obtain ⟨y,hy,hy',h₁⟩ := rough_tail hp (show 0<6*u by omega) hu' hs h₀
  let G := (a (3*u)/a u)*a (2*u)
  have h₂ : a (3*u) ∣ G := by
    obtain ⟨z,hz⟩ := term_dvd (dvd_mul_left u 2)
    unfold G
    rw [hz,←mul_assoc,Nat.div_mul_cancel (term_dvd (dvd_mul_left u 3))]
    exact dvd_mul_right ..
  have h₃ : a (2*u) ∣ G := dvd_mul_left ..
  have h₄ : 0<G := Nat.mul_pos
    (Nat.div_pos (SuperGrowth.increasing.monotone (by omega)) (pos _ hu)) (pos _ (by omega))
  have h₅ : 0<∏ q∈T,a (6*u/q) := by
    apply prod_pos
    intro q hq
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (hs hq)
    exact pos _ (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpr.pos)
  have h₆ : (6*u).properDivisors.lcm a ∣ G*(∏ q∈T,a (6*u/q)) := by
    apply lcm_dvd_of_cofactors _ (by omega)
    intro q hq
    by_cases hq₂ : q=2
    · rw [hq₂,show 6*u/2=3*u by omega]
      exact dvd_mul_of_dvd_left h₂ _
    by_cases hq₃ : q=3
    · rw [hq₃,show 6*u/3=2*u by omega]
      exact dvd_mul_of_dvd_left h₃ _
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_erase.mpr ⟨hq₃,mem_erase.mpr ⟨hq₂,hq⟩⟩)) _
  refine ⟨y,hy,hy',?_⟩
  rw [recurrence (6*u) (by omega),add_mul,one_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..)
    ((Nat.le_of_dvd (Nat.mul_pos h₄ h₅) h₆).trans (Nat.mul_le_mul_left _ h₁))

#print axioms middle_jump
end A211384Wide
