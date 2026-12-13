import A211384WidePrimeDichotomy

/-!
# The two possible locations of the new simple primes

For a positive proportion of the final indices n=qt, either
  * a(q)≥A/W, the adjacent multipliers agree and the simple-prime
    contribution at q is greater than √A, or
  * a(q)<√A, the multipliers decrease and the simple-prime
    contribution from strict multiples qj exceeds the fourth root of A.

The powers A and W are the endpoint and the width. This is a gap
in prime term sizes, with a separate origin condition on both sides.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2200000

def headBranch (p q t : ℕ) : Prop :=
  a (p^2)≤a q*window p ∧ a (p^2)<headMass p q t ^ 2 ∧
  ∃ v : ℕ, 0<v ∧ v<window p ∧ a t∣v ∧
    a ((q-1)*t)=a (q-1)*v ∧ a (q*t)=a q*v

def tailBranch (p q t : ℕ) : Prop :=
  a q^2<a (p^2) ∧ a (p^2)<tailMass p q t ^ 4 ∧
  tailMass p q t ∣ ∏ j∈t.divisors.erase 1,
      mass (round (q*j)) (before (q*t) (q*j)) 1 ∧
  ∃ u v : ℕ, a q≤v ∧ v<u ∧
    a ((q-1)*t)=a (q-1)*u ∧ a (q*t)=a q*v

theorem crossing_cases {p q t : ℕ} (hp : 2≤p) (hq : p<q)
    (hq' : q.Prime) (ht : 0<t) (ht' : t<p)
    (hl : p*(p-1)≤(q-1)*t) (hu : q*t<p^2)
    (hw : window p^4≤a (p^2))
    (hc : a (p^2)^3<lateCharge (q*t) p ^4) :
    headBranch p q t ∨ tailBranch p q t := by
  obtain ⟨u,hu₀⟩ := term_dvd (dvd_mul_right (q-1) t)
  obtain ⟨v,hv₀⟩ := term_dvd (dvd_mul_right q t)
  have hy := OMA.A211384.prime_increment q (by omega) hq'
  have hv : 0<v := Nat.pos_of_mul_pos_left
    (show 0<a q*v by rw [←hv₀];exact pos _ (Nat.mul_pos hq'.pos ht))
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_right (show q-1<q by omega) ht)
  have h₁ := increasing hu
  have h₂ := increasing.monotone hl
  have h₃ : a (p^2)≤a (q-1)*u+window p := by unfold window;omega
  rw [hu₀,hv₀,hy] at h₀
  rw [hv₀,hy] at h₁
  have h₄ : headMass p q t≤a (q-1)+1 := by
    rw [←hy]
    exact Nat.le_of_dvd (pos _ hq'.pos) (A211384LowMass.mass_self ..)
  have h₅ := Nat.le_of_dvd hv (tail_dvd (p:=p) hq'.pos hv₀)
  have h₆ := hc.trans_le (Nat.pow_le_pow_left
    (Nat.le_of_dvd (Nat.mul_pos (show 0<headMass p q t from mass_pos ..)
      (show 0<tailMass p q t from mass_pos ..)) (late_split hq'.pos ht)) 4)
  rcases crossing_charge hv h₀ h₁ h₃ hw h₄ h₅ h₆ with ⟨rfl,h,h',h₇⟩|⟨h,h',h₇,h₈⟩
  · refine .inl ⟨by rwa [hy],h₇,u,hv,h,?_,hu₀,hv₀⟩
    have h₈ : a t∣a (q*t)-a ((q-1)*t) :=
      Nat.dvd_sub (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_left ..))
    rw [hv₀,hu₀,hy,Nat.succ_mul,Nat.add_sub_cancel_left] at h₈
    exact h₈
  exact .inr ⟨by rwa [hy],h₈,tail_origin hq hq' hp ht ht',u,v,by rwa [hy],h,hu₀,hv₀⟩

theorem many_alternatives (ε : ℝ) (he : 0<ε) :
    ∃ B : ℕ, 0<B ∧ ∀ᶠ p : ℕ in atTop,
      ∀ e D : ℕ, 9*D+13≤e → a (p^2)=a p^e → window p≤a p^D →
        (1/2-ε)*(p:ℝ)≤#(crosses p B) ∧
        ∀ n∈crosses p B, ∃ q t : ℕ, B*p<q ∧ q.Prime ∧ 0<t ∧ B*t<p ∧
          n=q*t ∧ p*(p-1)≤(q-1)*t ∧ q*t<p^2 ∧
          (headBranch p q t ∨ tailBranch p q t) := by
  obtain ⟨B,hB,hm⟩ := crosses_many ε he
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop 5,hm,retained] with p hp hm hr e D he ha hw
  refine ⟨hm,fun n hn => ?_⟩
  obtain ⟨q,t,hq,hqB,hq',ht,ht',htB,rfl,hl,hu⟩ := cross_pair (by omega) hB hn
  have h₀ : window p^4≤a (p^2) := by
    rw [ha]
    apply (Nat.pow_le_pow_left hw 4).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (pos _ (by omega)) (by omega)
  have h₁ := hr e D he ha hw q t hq hq' ht
    (hl.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))) hu
  exact ⟨q,t,hqB,hq',ht,htB,rfl,hl,hu,crossing_cases (by omega) hq hq' ht ht' hl hu h₀ h₁⟩

#print axioms crossing_cases
#print axioms many_alternatives
end A211384Wide
