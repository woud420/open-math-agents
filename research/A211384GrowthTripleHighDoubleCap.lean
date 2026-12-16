import A211384GrowthTripleHigh

/-!
# The modulus when all odd deletions are below 12000
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

theorem high_modulus (hn : 2500000<n)
    (ha : ∀ q z : ℕ, q.Prime → q≠2 → n=q*z → z<12000) :
    (∃ m, n=2*m ∧ M n ≤ 2^56*a m) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ p<12000 ∧ q<12000 ∧ n=p*q) ∨ n.Prime := by
  by_cases hp : n.Prime
  · exact .inr (.inr hp)
  by_cases h : ∃ q : ℕ, q.Prime ∧ q∣n ∧ q≠2
  · obtain ⟨q,hq,⟨d,hd⟩,hne⟩ := h
    have hl := ha q d hq hne hd
    have hd₀ := Nat.pos_of_mul_pos_left (show 0<q*d by omega)
    have hq₀ : 200≤q := by
      by_contra! hh
      have := Nat.mul_le_mul hh.le hl.le
      omega
    by_cases h : ∃ t : ℕ, t.Prime ∧ t∣d ∧ t≠2
    · obtain ⟨t,ht,⟨u,hu⟩,ht'⟩ := h
      have hc := ha t (q*u) ht ht' (by rw [hd,hu,mul_left_comm q])
      have hu₀ := Nat.pos_of_mul_pos_left (show 0<t*u by omega)
      have hq' := Nat.le_mul_of_pos_right q hu₀
      have hu' : u<60 := by
        have := Nat.mul_le_mul_right u hq₀
        omega
      by_cases h₁ : u=1
      · rw [h₁,mul_one] at hu
        exact .inr (.inl ⟨q,t,hq,ht,by omega,by omega,by rw [hd,hu]⟩)
      obtain ⟨s,hs,v,hv⟩ := Nat.exists_prime_and_dvd h₁
      have hv' := Nat.pos_of_mul_pos_left (show 0<s*v by omega)
      have hs' : s=2 := by
        by_contra h'
        have h₁ := ha s (q*t*v) hs h' (by rw [hd,hu,hv];ring)
        have h₂ : 12000≤q*t*v := by
          by_contra! hh
          have h₃ := Nat.mul_le_mul hh.le (show s≤60 by
            have := Nat.le_mul_of_pos_right s hv';omega)
          rw [show n=q*t*v*s by rw [hd,hu,hv];ring] at hn
          omega
        omega
      subst s
      have hu₁ : 0<q*(t*v) := Nat.mul_pos hq.pos (Nat.mul_pos ht.pos hv')
      have hn' : n=2*(q*(t*v)) := by rw [hd,hu,hv];ring
      by_cases hs : ∃ s, Nat.Prime s ∧ s∣v ∧ s≠2
      · obtain ⟨s,hs,⟨w,hw⟩,hs'⟩ := hs
        have hc₁ := ha s (2*q*t*w) hs hs' (by rw [hd,hu,hv,hw];ring)
        have hw' := Nat.pos_of_mul_pos_left (show 0<s*w by omega)
        have hs₀ := Nat.le_mul_of_pos_right s hw'
        have hc₂ := Nat.mul_le_mul hc₁.le (show s≤60 by omega)
        rw [show n=2*q*t*w*s by rw [hd,hu,hv,hw];ring] at hn
        omega
      left
      refine ⟨q*(t*v),hn',?_⟩
      let A := a (q*(t*v))*mult 2 (q*v)*mult 2 (t*v)
      have hv₁ : M n∣A := by
        apply A211384Drop.from_cofactors (by omega)
        intro p hp
        obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
        rw [hn'] at hpd
        rcases hp.dvd_mul.mp hpd with h|h
        · rw [hn',(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h,
            Nat.mul_div_cancel_left _ (by decide : 0<2)]
          exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
        rcases hp.dvd_mul.mp h with h|h
        · have h₁ : n=q*(2*(t*v)) := by rw [hn'];ring
          rw [h₁,(Nat.prime_dvd_prime_iff_eq hp hq).mp h,Nat.mul_div_cancel_left _ hq.pos,mult_eq]
          unfold A
          rw [mul_comm (mult 2 (t*v))]
          exact Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left (term_dvd (dvd_mul_left ..)) _) _
        rcases hp.dvd_mul.mp h with h|h
        · have h₁ : n=t*(2*(q*v)) := by rw [hn'];ring
          rw [h₁,(Nat.prime_dvd_prime_iff_eq hp ht).mp h,Nat.mul_div_cancel_left _ ht.pos,mult_eq]
          unfold A
          rw [mul_comm (mult 2 (q*v))]
          exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right (term_dvd
            (show q*v∣q*(t*v) by exact Nat.mul_dvd_mul_left _ (dvd_mul_left ..))) _) _
        have h' : p=2 := Classical.byContradiction (fun hh => hs ⟨p,hp,h,hh⟩)
        rw [hn',h',Nat.mul_div_cancel_left _ (by decide : 0<2)]
        exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      have hqv := Nat.mul_pos hq.pos hv'
      have htv := Nat.mul_pos ht.pos hv'
      have h₁ := (mult_lower hqv 2)
      have h₂ := (mult_lower htv 2)
      have h₃ := Nat.le_of_dvd
        (Nat.mul_pos (Nat.mul_pos (pos _ hu₁) (show 0< mult 2 (q*v) by omega))
          (show 0< mult 2 (t*v) by omega)) hv₁
      rw [show q*u=2*(q*v) by rw [hv];ring] at hc
      rw [show d=2*(t*v) by rw [hu,hv];ring] at hl
      exact h₃.trans (by
        rw [mul_assoc]
        have h₄ := Nat.mul_le_mul (high_cap hqv (by omega)) (high_cap htv (by omega))
        exact (Nat.mul_le_mul_left _ h₄).trans_eq (by ring))
    have h₂ : d=2^d.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hd₀.ne'
      intro t ht htd
      exact Classical.byContradiction fun ht' => h ⟨t,ht,htd,ht'⟩
    cases he : d.primeFactorsList.length with
    | zero =>
      rw [he,pow_zero] at h₂
      exact (hp (by rwa [hd,h₂,mul_one])).elim
    | succ k =>
      rw [he,pow_succ'] at h₂
      have ht : n=2*(2^k*q) := by rw [hd,h₂];ring
      have hc := (cover_pow_prime hq k).modulus (Nat.mul_pos (by positivity) hq.pos)
      have hb := high_cap (d:=2^k) (by positivity) (by omega)
      have hb₀ := mult_lower (show 0<2^k by positivity) 2
      refine .inl ⟨2^k*q,ht,?_⟩
      rw [ht]
      exact (Nat.le_of_dvd (Nat.mul_pos (by omega) (pos _ (by omega))) hc).trans
        (Nat.mul_le_mul_right _ (by omega))
  have h₂ : n=2^n.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro t ht htd
    exact Classical.byContradiction fun ht' => h ⟨t,ht,htd,ht'⟩
  cases he : n.primeFactorsList.length with
  | zero => rw [he,pow_zero] at h₂;omega
  | succ k =>
    rw [he] at h₂
    refine .inl ⟨2^k,h₂.trans (pow_succ' ..),?_⟩
    rw [h₂]
    exact (power_modulus Nat.prime_two k).trans (Nat.le_mul_of_pos_left _ (by decide))

end A211384GrowthTriple
#print axioms A211384GrowthTriple.high_modulus
