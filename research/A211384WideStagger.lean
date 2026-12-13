import A211384WideTripleWidth

/-!
# Two rough cofactors at the middle of a simultaneous block

Choose the center t ≡ 22 mod 36. Then t/2, (t−1)/3 and t+1
are all rough. This makes the middle jump controllable in terms
of the half-index and gives a second small increment one scale down.
-/

namespace A211384Wide
open Finset A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 5000

private theorem avoids_small {u v q : ℕ} (hu : u%6=5) (hv : v%6=1)
    (hq : q.Prime) (hs : q<5) :
    ¬ q∣u ∧ ¬q∣v ∧ ¬q∣2*u+1 := by
  have hp := hq.two_le
  have h : q≤3 := by
    by_contra! h
    rw [show q=4 by omega] at hq
    exact (by decide : ¬Nat.Prime 4) hq
  rcases (show q=2 ∨ q=3 by omega) with rfl|rfl <;> omega

theorem stagger_site {p : ℕ} (hp : 2^1330≤p) :
    ∃ u v : ℕ, 0<v ∧ 2*u=3*v+1 ∧ lower p≤2*u-2 ∧ 2*u+1≤half p ∧
      roughBelow p u ∧ roughBelow p v ∧ roughBelow p (2*u+1) := by
  obtain ⟨h₀,h₁,_⟩ := bounds (show 100≤p by omega)
  obtain ⟨n,h₂,h₃⟩ := Triple.cut_below (show 4^663≤p/8 by omega)
  have h₄ := Triple.survivors_mod h₂ (lower p+1) 22
  unfold Triple.count at h₄
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h₄)
  obtain ⟨h₅,h₆,h₇⟩ := mem_filter.mp ht
  obtain ⟨h₈,h₉⟩ := mem_Ioc.mp h₅
  have hr : t%36=22 := h₆
  let u := t/2
  let v := t/3
  have he : t=2*u := by unfold u;omega
  have he' : t=3*v+1 := by unfold v;omega
  have h (q : ℕ) (hq : q.Prime) (hs : q^1326≤p/8) :
      ¬ q∣u ∧ ¬q∣v ∧ ¬q∣2*u+1 := by
    by_cases hq' : q<5
    · exact avoids_small (by omega) (by omega) hq hq'
    have hl : q≤Sieve.cut (n+1) := by
      by_contra! h
      exact h₃.not_ge ((Nat.pow_le_pow_left h.le _).trans hs)
    have hc := h₇ q (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hl⟩,hq⟩)
    refine ⟨fun d => hc.1 ?_,fun d => hc.2.1 ?_,fun d => hc.2.2 ?_⟩
    · rw [he]; exact (dvd_mul_of_dvd_right d 2).modEq_zero_nat
    · rw [he']; exact (dvd_mul_of_dvd_right d 3).modEq_zero_nat.add_right 1
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1≤q),he]
    exact d.modEq_zero_nat.trans (dvd_refl q).zero_modEq_nat
  exact ⟨u,v,by omega,by omega,by omega,by omega,fun q hq hs => (h q hq hs).1,
    fun q hq hs => (h q hq hs).2.1,fun q hq hs => (h q hq hs).2.2⟩

theorem prime_rough_jump {p q u : ℕ} (hp : 2^1330≤p) (hq : q.Prime)
    (hu : 0<u) (ht : 3≤q*u) (ht' : q*u≤p^2) (h : roughBelow p u) :
    ∃ y, 0<y ∧ y^1400<p^2799 ∧ a (q*u)≤a (q*u-1)+a u*a y^2800 := by
  let T := (q*u).primeFactors.erase q
  have hs : T ⊆ (q*u).primeFactors := erase_subset ..
  have h₀ (r : ℕ) (hr : r∈T) : p/8<r^1326 := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (hs hr)
    have h₁ := (mem_erase.mp hr).1
    have h₂ : ¬r∣q := fun hd => h₁ ((Nat.prime_dvd_prime_iff_eq hpr hq).mp hd)
    exact lt_of_not_ge (fun he => h r hpr he ((hpr.dvd_mul.mp hd).resolve_left h₂))
  obtain ⟨y,hy,hy',h₁⟩ := rough_tail hp (by omega : 0<q*u) ht' hs h₀
  have h₂ : 0<∏ r∈T,a (q*u/r) := by
    apply prod_pos
    intro r hr
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (hs hr)
    exact pos _ (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpr.pos)
  have h₃ : (q*u).properDivisors.lcm a ∣ a u*(∏ r∈T,a (q*u/r)) := by
    apply lcm_dvd_of_cofactors _ (by omega)
    intro r hr
    by_cases h' : r=q
    · rw [h',Nat.mul_div_cancel_left _ hq.pos]
      exact dvd_mul_right ..
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_erase.mpr ⟨h',hr⟩)) _
  refine ⟨y,hy,hy',?_⟩
  rw [recurrence (q*u) ht,add_mul,one_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..)
    ((Nat.le_of_dvd (Nat.mul_pos (pos _ hu) h₂) h₃).trans (Nat.mul_le_mul_left _ h₁))

#print axioms stagger_site
#print axioms prime_rough_jump
end A211384Wide
