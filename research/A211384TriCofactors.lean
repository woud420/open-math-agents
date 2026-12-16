import A211384TriReset

/-!
# Strict descent tests for doubling quotients using the proper divisors
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

variable {n m d p q z : ℕ}

theorem before_cross (hd : 7≤d) (hv : mult 2 d=2) (ha : a d≤3*a (d-1)) (he : 2∣d) :
    OddCross (d-1) := by
  have hl := low_double hd hv
  by_contra h
  have h₀ := odd_floor h (show 8≤d-1 by omega) le_rfl
  rw [limit,if_neg (by omega : ¬2∣d-1)] at h₀
  have h₁ := Nat.mul_le_mul_right (a (d-1)) h₀
  rw [←mult_eq] at h₁
  have h₂ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv] at h₂
  omega

theorem before_low (hd : 7≤d) (hv : mult 2 d=2) (ha : a d≤2*a (d-1)) :
    OddCross (d-1) := by
  have hl := low_double hd hv
  by_contra h
  have h₀ := odd_floor h (show 8≤d-1 by omega) le_rfl
  have h₁ := Nat.mul_le_mul_right (a (d-1)) (show 4 ≤ mult 2 (d-1) by
    unfold limit at h₀; split at h₀ <;> omega)
  rw [←mult_eq] at h₁
  have h₂ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv] at h₂
  omega

theorem deep_cross (hd : 7≤d) (hv : mult 2 d=2) (ha : a d≤3*a (d-1)) (he : 2∣d) :
    ∃ q z : ℕ, q.Prime ∧ q≠2 ∧ 8≤z ∧ q*z<d ∧
      mult 2 (q*z) < limit z ∧ limit z ≤ mult 2 z ∧
      ∀ i, 8 ≤ i → i < q*z → limit i ≤ mult 2 i := by
  classical
  have h : ∃ n, OddCross n := ⟨d-1,before_cross hd hv ha he⟩
  have h₁ := Nat.find_min' h (before_cross hd hv ha he)
  obtain ⟨q,z,hq,hr,hz,hl,hu,hv⟩ := Nat.find_spec h
  exact ⟨q,z,hq,hr,hz,by omega,hu,hv,fun i hi hi' =>
    odd_floor (Nat.find_min h (show i<Nat.find h by omega)) hi le_rfl⟩

theorem reset_at_first (hn : 10≤n) (ho : 2∣n) (hv : mult 2 n < limit n)
    (he : ∀ i, 8 ≤ i → i<n → limit i ≤ mult 2 i) :
    a n=M n ∧ (mult 2 n=2 → 3*a (n-1)<a n) ∧
      2*a (n-1)<a n ∧ (∀ p k, Nat.Prime p → n≠p^k) := by
  have h₀ := he (n-1) (by omega) (by omega)
  rw [limit,if_neg (by omega : ¬2∣n-1)] at h₀
  rw [limit,if_pos ho] at hv
  have h₁ := Nat.mul_le_mul_right (a (n-1)) h₀
  have h₂ := Nat.mul_le_mul_right (a n) (show mult 2 n≤3 by omega)
  rw [←mult_eq] at h₁ h₂
  have h₃ := increasing (show 2*(n-1)<2*n by omega)
  have h₄ : 3*a (n-1)<2*a n := by omega
  refine ⟨?_,?_,by omega,fun p k hp => no_power (by omega) h₄ p k hp⟩
  · have := greedy n (by omega)
    rcases low_multiplier (by omega) h₄ with hh|hh <;> omega
  intro hh
  rw [mult_eq 2 n,hh] at h₃
  omega

theorem every_cofactor (hv : mult 2 n=2) (he : ¬OddCross (n-1))
    (h : n=p*z) (hz : 8≤z) (hl : z<n) :
    (if 2∣z then 2 else 3) * mult p (2*z) ≤ mult p z := by
  have ht := odd_floor he hz (show z≤n-1 by omega)
  have h₁ := Nat.mul_le_mul_right (a z) ht
  rw [←mult_eq] at h₁
  have h₂ := Nat.mul_le_mul_left (mult p (2*z)) h₁
  rw [←mult_eq, mul_left_comm p 2 z,←h,mult_eq 2 n,hv] at h₂
  have h₃ : a n=mult p z*a z := by rw [h,mult_eq p z]
  rw [h₃,mul_left_comm (mult p (2*z)),←mul_assoc,←mul_assoc] at h₂
  have h₄ := Nat.le_of_mul_le_mul_right h₂ (pos z (by omega))
  unfold limit at h₄
  split at h₄ <;> simp only [*,if_true,if_false] <;> omega

theorem successive_losses (hv : mult 2 n=2) (he : ¬OddCross (n-1))
    (h : n=2*p*z) (hb : TwoBases 2 p z) (hz : 4≤z) :
    2*mult p (4*z) ≤ mult p (2*z) ∧
    (mult 2 z).gcd (mult p z)*mult p (2*z)=mult p z ∧
    (mult 2 z).gcd (mult p z)*mult 2 (p*z)=mult 2 z := by
  have hl : 2*z<n := by
    rw [h,mul_comm 2 p, mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_right hb.2.1.one_lt (show 0<2*z by omega)
  have hr : 2∣n := ⟨p*z, by rw [h,mul_assoc]⟩
  have hw := every_cofactor hv he (show n=p*(2*z) by rw [h,mul_comm 2 p,mul_assoc])
    (by omega) hl
  rw [if_pos (by omega : 2∣2*z),show 2*(2*z)=4*z by omega] at hw
  have h₁ := low_double (show 7≤n by omega) hv
  have ha := (reset_at_first (by omega) hr (show mult 2 n < limit n by
    rw [limit,if_pos hr,hv]; decide)
    (fun i hi hi' => odd_floor he hi (by omega))).1
  rw [h] at ha
  have hs : TwoBases p 2 z := ⟨hb.2.1,hb.1,hb.2.2.1,fun r a b => (hb.2.2.2 r a b).symm⟩
  refine ⟨hw,?_,hb.cross ha⟩
  rw [Nat.gcd_comm]
  exact hs.cross (by rw [mul_comm p 2]; exact ha)

theorem overlap_two (hv : mult 2 n=2) (he : ¬OddCross (n-1))
    (h : n=2*p*z) (hb : TwoBases 2 p z) (hz : 4≤z) :
    (mult 2 (p*z)).gcd (mult 2 (2*z)) ∣ 2 := by
  obtain ⟨_,h₁,h₂⟩ := successive_losses hv he h hb hz
  have hp := Nat.gcd_pos_of_pos_left (mult p z)
    (lt_of_lt_of_le (by decide : 0<2) (mult_lower hb.2.2.1 _))
  have hc : (mult 2 (p*z)).Coprime (mult p (2*z)) := by
    have hf := Nat.coprime_div_gcd_div_gcd hp
    have hz₁ : mult 2 z / (mult 2 z).gcd (mult p z)=mult 2 (p*z) :=
      (Nat.div_eq_of_eq_mul_right hp h₂.symm)
    have hz₂ : mult p z / (mult 2 z).gcd (mult p z)=mult p (2*z) :=
      (Nat.div_eq_of_eq_mul_right hp h₁.symm)
    rwa [hz₁,hz₂] at hf
  apply (hc.of_dvd_left (Nat.gcd_dvd_left _ (mult 2 (2*z)))).dvd_of_dvd_mul_right
  have ha : mult 2 (2*z)∣2*mult p (2*z) := by
    have hd : a (2*(2*z))∣a (2*n) := term_dvd (by
      rw [h,mul_comm 2 p,mul_assoc p]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_left ..))
    rw [mult_eq 2 (2*z),mult_eq 2 n,hv,h,mul_comm 2 p,mul_assoc p,mult_eq p (2*z),←mul_assoc] at hd
    exact Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega)) hd
  exact (Nat.gcd_dvd_right ..).trans ha

theorem overlap_three (hv : mult 2 n=2) (he : ¬OddCross (n-1))
    (h : n=2*p*p) (hp : p.Prime) (hz : 4≤p) (ht : 3∣mult 2 (2*p)) :
    3*mult 2 (p*p) ≤ mult 2 p ∧ 3∣mult p p := by
  have hb : TwoBases 2 p p := ⟨Nat.prime_two,hp,hp.pos,fun _ hr hr' =>
    .inr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hr')⟩
  have hs : ¬3∣mult 2 (p*p) := fun hd =>
    (by decide : ¬3∣2) ((Nat.dvd_gcd hd ht).trans (overlap_two hv he h hb hz))
  have hw := prime_multiple hp (by omega)
  have hx := (successive_losses hv he h hb hz).2.2
  have hu := (Nat.Prime.dvd_mul (by decide : Nat.Prime 3) |>.mp
    (show 3∣(mult 2 p).gcd (mult p p)*mult 2 (p*p) by rwa [hx])).resolve_right hs
  refine ⟨?_,hu.trans (Nat.gcd_dvd_right ..)⟩
  have hf := Nat.gcd_pos_of_pos_left (mult p p)
    (lt_of_lt_of_le (by decide : 0<2) (mult_lower hp.pos _))
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd hf hu)).trans_eq hx

theorem reset_early (hn : 7≤n) (hv : mult 2 n=2) (he : ¬OddCross (n-1)) :
    a n=M n := by
  have hl : 2*a (n-1)<a n := lt_of_not_ge fun h' => he (before_low hn hv h')
  have := greedy n (by omega)
  rcases low_multiplier (by omega) (by omega : 3*a (n-1)<2*a n) with hh|hh <;> omega

theorem common_two (hn : 7≤n) (hv : mult 2 n=2) (he : ¬OddCross (n-1))
    {g : ℕ} (h : ∀ r ∈ n.primeFactors, g∣mult 2 (n/r)) : g∣2 := by
  have h₁ := reset_early hn hv he
  have ht := (A211384Drop.common (by decide : 0<2) (by omega) h).trans
    (A211384Drop.at_step (by decide) (by omega))
  rwa [hv,h₁,Nat.div_self (modulus_pos (by omega)),mul_one] at ht

theorem triple_transfer (hm : 4 ≤ m) (hv : mult 2 (2*m)=2) (he : ¬OddCross (2*m-1))
    (h : ∀ r ∈ m.primeFactors, 3∣mult 2 (2*(m/r))) :
    ¬3∣mult 2 m ∧ ∀ p q, m=p*q → p.Prime → 3≤p → 3∣mult q p := by
  have ht : ¬3∣mult 2 m := by
    intro hd
    apply (by decide : ¬3∣2)
    apply common_two (by omega) hv he
    intro r hr
    obtain ⟨hp,hh,_⟩ := Nat.mem_primeFactors.mp hr
    rcases hp.dvd_mul.mp hh with h'|h'
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h',
        Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact hd
    rw [Nat.mul_div_assoc _ h']
    exact h r (Nat.mem_primeFactors.mpr ⟨hp,h',by omega⟩)
  refine ⟨ht,fun p q hh hp hl => ?_⟩
  have hx : a (2*p)∣a (2*m) := term_dvd (Nat.mul_dvd_mul_left _ ⟨q,hh⟩)
  rw [mult_eq 2 p,mult_eq 2 m] at hx
  have hy : a m=mult q p*a p := by rw [hh,mul_comm p q,mult_eq q p]
  rw [hy,←mul_assoc] at hx
  exact ((by decide : Nat.Prime 3).dvd_mul.mp
    ((prime_multiple hp hl).trans (Nat.dvd_of_mul_dvd_mul_right (pos _ hp.pos) hx))).resolve_left ht

theorem three_cofactors (hp : p.Prime) (hq : q.Prime) (h₁ : 3≤p) (h₂ : 3≤q)
    (hv : mult 2 (2*(p*q))=2) (he : ¬OddCross (2*(p*q)-1))
    (h₃ : 3∣mult 2 (2*p)) (h₄ : 3∣mult 2 (2*q)) :
    ¬3∣mult 2 (p*q) ∧ 3∣mult p q ∧ 3∣mult q p := by
  have hm := Nat.mul_le_mul h₁ h₂
  obtain ⟨hc,hd⟩ := triple_transfer (by omega) hv he (by
    intro r hr
    obtain ⟨hr,hw,_⟩ := Nat.mem_primeFactors.mp hr
    rcases hr.dvd_mul.mp hw with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h,Nat.mul_div_cancel_left _ hp.pos]
      exact h₄
    rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h,Nat.mul_div_cancel _ hq.pos]
    exact h₃)
  exact ⟨hc,hd q p (mul_comm p q) hq h₂,hd p q rfl hp h₁⟩

/-- The primes may coincide. -/
theorem triple_upper (hp : p.Prime) (hq : q.Prime)
    (hv : mult 2 (2*(p*q))=2) (he : ¬OddCross (2*(p*q)-1)) :
    mult 2 (p*q)∣(mult 2 p).lcm (mult 2 q) := by
  have hm := Nat.mul_le_mul hp.two_le hq.two_le
  have h₁ := reset_early (by omega) hv he
  apply Nat.dvd_of_mul_dvd_mul_right (pos (p*q) (by omega))
  rw [←mult_eq,h₁]
  apply A211384Drop.from_cofactors (by omega)
  intro r hr
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  rcases hr.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h,
        Nat.mul_div_cancel_left _ (by decide : 0<2)]
    exact dvd_mul_left ..
  rw [Nat.mul_div_assoc _ h]
  rcases hr.dvd_mul.mp h with h'|h'
  · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h',Nat.mul_div_cancel_left _ hp.pos,
      mult_eq 2 q]
    exact Nat.mul_dvd_mul (Nat.dvd_lcm_right ..) (term_dvd (dvd_mul_left ..))
  rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h',Nat.mul_div_cancel _ hq.pos,
    mult_eq 2 p]
  exact Nat.mul_dvd_mul (Nat.dvd_lcm_left ..) (term_dvd (dvd_mul_right ..))

theorem triple_gain (hp : p.Prime) (hq : q.Prime) (h₁ : 3≤p) (h₂ : 3≤q)
    (hv : mult 2 (2*(p*q))=2) (he : ¬OddCross (2*(p*q)-1))
    (h₃ : 3∣mult 2 (2*p)) (h₄ : 3∣mult 2 (2*q)) :
    3*mult 2 (p*q)∣(mult 2 p).lcm (mult 2 q) := by
  have hs := (three_cofactors hp hq h₁ h₂ hv he h₃ h₄).1
  have hc := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hs
  exact hc.mul_dvd_of_dvd_of_dvd ((prime_multiple hp h₁).trans (Nat.dvd_lcm_left ..))
    (triple_upper hp hq hv he)

/-- The factor required by a(2p) after cancellation against a(pq). -/
def residue (p q : ℕ) := missing (mult 2 p) (mult q p)

theorem residue_iff (hp : p.Prime) {t : ℕ} :
    residue p q∣t ↔ a (2*p)∣t*a (p*q) := by
  have hp₀ := lt_of_lt_of_le (by decide : 0<2) (mult_lower hp.pos 2)
  rw [residue,←lift_iff hp₀,mult_eq 2 p,mul_comm p q,mult_eq q p,←mul_assoc,
    mul_comm t (mult q p)]
  exact ⟨fun h => Nat.mul_dvd_mul_right h _,Nat.dvd_of_mul_dvd_mul_right (pos _ hp.pos)⟩

theorem triple_exact (hp : p.Prime) (hq : q.Prime)
    (hv : mult 2 (2*(p*q))=2) (he : ¬OddCross (2*(p*q)-1)) :
    mult 2 (p*q)=(residue p q).lcm (residue q p) := by
  have hm := Nat.mul_le_mul hp.two_le hq.two_le
  have h₁ := reset_early (by omega) hv he
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right (pos (p*q) (by omega))
    rw [←mult_eq,h₁]
    apply A211384Drop.from_cofactors (by omega)
    intro r hr
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    rcases hr.dvd_mul.mp hd with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h,
          Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact dvd_mul_left ..
    rw [Nat.mul_div_assoc _ h]
    rcases hr.dvd_mul.mp h with h'|h'
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h',Nat.mul_div_cancel_left _ hp.pos,
        mul_comm p q]
      exact (residue_iff hq).mp (Nat.dvd_lcm_right ..)
    rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h',Nat.mul_div_cancel _ hq.pos]
    exact (residue_iff hp).mp (Nat.dvd_lcm_left ..)
  apply Nat.lcm_dvd
  · rw [residue_iff hp,←mult_eq]
    exact term_dvd (Nat.mul_dvd_mul_left _ (dvd_mul_right ..))
  rw [residue_iff hq,mul_comm q p,←mult_eq]
  exact term_dvd (Nat.mul_dvd_mul_left _ (dvd_mul_left ..))

/-- The doubling quotient at pq forced by a reset at 2pq. -/
def forced (p q : ℕ) := (residue p q).lcm (residue q p)

/-- The test uses only terms indexed by pq, 4p, 4q and their divisors.
Its conclusion is a smaller odd-prime crossing. -/
theorem short_test (hp : p.Prime) (hq : q.Prime) (h₁ : 3≤p) (h₂ : 3≤q)
    (hv : mult 2 (2*(p*q))=2)
    (ht : forced p q < 6 ∨
      ¬(mult 2 (2*p)*mult 2 p ∣ 2*forced p q*mult q p) ∨
      ¬(mult 2 (2*q)*mult 2 q ∣ 2*forced p q*mult p q)) :
    OddCross (2*(p*q)-1) := by
  by_contra he
  have hm := Nat.mul_le_mul h₁ h₂
  have h₀ : mult 2 (p*q)=forced p q := triple_exact hp hq hv he
  have hu := odd_floor he (show 8≤p*q by omega) (show p*q≤2*(p*q)-1 by omega)
  have hw : ¬2∣p*q := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h|h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h; omega
  rw [limit,if_neg hw,h₀] at hu
  have aux (x y : ℕ) (hx : x.Prime) (h : p*q=y*x) :
      mult 2 (2*x)*mult 2 x ∣ 2*forced p q*mult y x := by
    have hd : a (2*(2*x)) ∣ a (2*(2*(p*q))) := term_dvd
      (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (by rw [h];exact dvd_mul_left ..)))
    rw [mult_eq 2 (2*x),mult_eq 2 x,mult_eq 2 (2*(p*q)),hv,mult_eq 2 (p*q),h₀] at hd
    have ha : a (p*q)=mult y x*a x := by rw [h,mult_eq y x]
    rw [ha,←mul_assoc,←mul_assoc,←mul_assoc] at hd
    exact Nat.dvd_of_mul_dvd_mul_right (pos _ hx.pos) hd
  rcases ht with h|h|h
  · omega
  · exact h (aux p q hp (mul_comm p q))
  exact h (aux q p hq rfl)

end A211384Tri
#print axioms A211384Tri.before_cross
#print axioms A211384Tri.before_low
#print axioms A211384Tri.deep_cross
#print axioms A211384Tri.reset_at_first
#print axioms A211384Tri.every_cofactor
#print axioms A211384Tri.successive_losses
#print axioms A211384Tri.overlap_two
#print axioms A211384Tri.overlap_three
#print axioms A211384Tri.reset_early
#print axioms A211384Tri.common_two
#print axioms A211384Tri.triple_transfer
#print axioms A211384Tri.three_cofactors
#print axioms A211384Tri.triple_upper
#print axioms A211384Tri.triple_gain
#print axioms A211384Tri.residue_iff
#print axioms A211384Tri.triple_exact
#print axioms A211384Tri.short_test
