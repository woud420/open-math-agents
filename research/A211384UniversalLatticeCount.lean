import A211384UniversalLatticeSquare

/-!
# Counting divisors in the equality case of the prime-power bound

For a light pair x,y and E=J(y)>1, every prime power q^j dividing
a(y) has a complementary factor c≥E. Equality gives q^j=J(x)Q_y(x),
and all multipliers Q_i(x) for i|y must be distinct powers of q.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y n q j c : ℕ}

theorem LightPair.small_cofactor (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) :
    incrementAt y ≤ c ∧
      (incrementAt y=c → mult y x*incrementAt x=q^j) := by
  have hx := h.left
  have hy := h.right
  have hx₀ : 0<x := by omega
  have hy₀ : 0<y := by omega
  have h₀ := gap_upper (show 0<x-1 by omega) (by omega)
    (show x*y≤x*y by omega) h.small
  change mult y x*(incrementAt x*incrementAt y)≤a y at h₀
  rw [←mul_assoc] at h₀
  have h₁ := Nat.mul_pos (hy₀.trans_le (mult_lower hx₀ y)) (incrementAt_pos hx₀)
  have h₂ := gap_step (show x-1<x by omega) hy₀
    ((show mult y x*incrementAt x < mult y x*incrementAt x*incrementAt y by
      simpa using Nat.mul_lt_mul_of_pos_left hg h₁).trans_le h₀)
  have h₃ : q^j ≤ mult y x*incrementAt x := by
    rcases joint_power_split hq (show q^j∣a y by rw [ha];exact dvd_mul_right ..) x (x-1) with h|h
    · exact Nat.le_of_dvd h₁ h
    exact (Nat.le_of_dvd (Nat.mul_pos (hy₀.trans_le (mult_lower
      (show 0<x-1 by omega) y)) (incrementAt_pos hx₀)) h).trans (Nat.mul_le_mul_right _ h₂.le)
  rw [ha] at h₀
  refine ⟨Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ h₃).trans h₀)
    (pow_pos hq.pos _),?_⟩
  intro he
  rw [←he] at h₀
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right h₀ hg.le) h₃

theorem divisor_count_power (hx : 0<x) (hq : q.Prime) (hd : mult y x∣q^j) :
    y.divisors.card≤j+1 := by
  have h₀ : y.divisors.image (fun i => mult i x) ⊆ (q^j).divisors := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mem_divisors.mpr ⟨(multiplier_dvd hx (Nat.mem_divisors.mp hi).1).trans hd,
      (pow_pos hq.pos _).ne'⟩
  have h₁ := Finset.card_le_card h₀
  rw [Finset.card_image_of_injective _ (mult_increasing hx).injective] at h₁
  rw [Nat.divisors_prime_pow hq,Finset.card_map,Finset.card_range] at h₁
  exact h₁

theorem LightPair.power_card (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) (hc : c ≤ incrementAt y) :
    c=incrementAt y ∧ y.divisors.card ≤ j+1 ∧
      ∀ i, i∣y → ∃ k, k ≤ j ∧ mult i x=q^k := by
  obtain ⟨h₀,h₁⟩ := h.small_cofactor hg hq ha
  have hd : mult y x∣q^j := (dvd_mul_right ..).trans (dvd_of_eq (h₁ (le_antisymm h₀ hc)))
  have hx := h.left
  have hx₀ : 0<x := by omega
  exact ⟨le_antisymm hc h₀,divisor_count_power hx₀ hq hd,
    fun i hi => (Nat.dvd_prime_pow hq).mp ((multiplier_dvd hx₀ hi).trans hd)⟩

theorem LightPair.cross_power (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) (hc : c ≤ incrementAt y) :
    c=incrementAt y ∧ incrementAt x*c ∣ a x ∧
    (a (x-1)).gcd (a y) ∣ q^j ∧
    ∀ i, i∣x-1 → i∣y → ∃ k, k≤j ∧ a i=q^k := by
  obtain ⟨h₀,h₁⟩ := h.small_cofactor hg hq ha
  have he := le_antisymm h₀ hc
  have h₂ := h₁ he
  have hx := h.left
  have hy := h.right
  have h₃ := term_dvd (dvd_mul_right y x)
  rw [mult_eq y x] at h₃
  have h₄ : incrementAt x*c ∣ a x := by
    rw [ha,←h₂,mul_assoc] at h₃
    exact Nat.dvd_of_mul_dvd_mul_left
      ((show 0<y by omega).trans_le (mult_lower (by omega : 0<x) y)) h₃
  have h₅ : (a (x-1)).gcd (a y) ∣ q^j := by
    rw [←h₂,incrementAt,Nat.mul_sub]
    exact Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans h₃)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)
  exact ⟨he.symm,h₄,h₅,fun i hi hj => (Nat.dvd_prime_pow hq).mp
    ((Nat.dvd_gcd (term_dvd hi) (term_dvd hj)).trans h₅)⟩

theorem power_count_descent (hy : 26≤y) (hc : ¬y.Prime) (hx : 2≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hq : q.Prime) (ha : a y=q^j*c) (ht : c ≤ incrementAt y)
    (hb : c < incrementAt y ∨ j+1<y.divisors.card ∨ ¬incrementAt x*c ∣ a x ∨
      ¬(a (x-1)).gcd (a y) ∣ q^j ∨ (4∣x-1 ∧ 4∣y) ∨ (6∣x-1 ∧ 6∣y)) :
    Bad y ∧ Earlier n := by
  have h₀ := incrementAt_pos (show 0<x by omega)
  have h₁ : incrementAt y≤1 := by
    by_contra! hh
    have h₂ : LightPair x y :=
      ⟨hx,by omega,hh.trans_le (Nat.le_mul_of_pos_left _ h₀),
        (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    obtain ⟨he,h₃,h₄,h₅⟩ := h₂.cross_power hh hq ha ht
    rcases hb with hl|hl|hl|hl|⟨hl,hr⟩|⟨hl,hr⟩
    · omega
    · exact hl.not_ge (h₂.power_card hh hq ha ht).2.1
    · exact hl h₃
    · exact hl h₄
    · obtain ⟨k,_,hk⟩ := h₅ 4 hl hr
      have h₇ := Nat.prime_two.dvd_of_dvd_pow (show 2∣q^k by rw [←hk];decide)
      have h₈ := Nat.prime_three.dvd_of_dvd_pow (show 3∣q^k by rw [←hk];decide)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h₇
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h₈
      omega
    obtain ⟨k,_,hk⟩ := h₅ 6 hl hr
    have h₇ := Nat.prime_two.dvd_of_dvd_pow (show 2∣q^k by rw [←hk];decide)
    have h₈ := Nat.prime_three.dvd_of_dvd_pow (show 3∣q^k by rw [←hk];decide)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h₇
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h₈
    omega
  have h₂ := increasing (show y-1<y by omega)
  have h₃ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₄
  exact ⟨h₃,y,h₄.trans_le hxy,h₃⟩

theorem LightPair.power_modulus (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) (hc : c ≤ incrementAt y) :
    ∀ i, i∣y → (a i).Coprime q → a i∣a x := by
  intro i hi hd
  obtain ⟨_,_,hh⟩ := h.power_card hg hq ha hc
  obtain ⟨k,_,hk⟩ := hh i hi
  have ht := term_dvd (dvd_mul_right i x)
  rw [mult_eq i x,hk] at ht
  exact (hd.pow_right k).dvd_of_dvd_mul_left ht

theorem LightPair.power_jump (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) (hc : c ≤ incrementAt y) :
    ∀ i, i∣y → i∣x-1 → ∀ d, d∣y → d∣x-1 →
      a i∣a d ∨ a d∣a i := by
  intro i hi hi' d hd hd'
  obtain ⟨_,_,_,hh⟩ := h.cross_power hg hq ha hc
  obtain ⟨k,_,hk⟩ := hh i hi' hi
  obtain ⟨s,_,hs⟩ := hh d hd' hd
  rw [hk,hs]
  exact (le_total k s).imp (pow_dvd_pow _) (pow_dvd_pow _)

/-- At an odd column and even row, equality forces exactly one common
factor of two between x-1 and y. No odd prime factor can occur. -/
theorem LightPair.exact_two (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) (hc : c ≤ incrementAt y)
    (he : 2∣x-1) (hy : 2∣y) :
    q=3 ∧ (x-1).gcd y=2 := by
  have hx := h.left
  have hy' := h.right
  obtain ⟨_,_,_,hh⟩ := h.cross_power hg hq ha hc
  obtain ⟨k,_,hk⟩ := hh 2 he hy
  have h₀ := Nat.prime_three.dvd_of_dvd_pow (show 3∣q^k by rw [←hk];decide)
  have h₁ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h₀
  refine ⟨h₁.symm,?_⟩
  let G := (x-1).gcd y
  have h₂ : 2∣G := Nat.dvd_gcd he hy
  have h₃ : 0<G := Nat.gcd_pos_of_pos_right _ (by omega)
  have h₄ : G∣x-1 := Nat.gcd_dvd_left ..
  have h₅ : G∣y := Nat.gcd_dvd_right ..
  obtain ⟨b,hb⟩ := h₂
  change G=2
  by_cases h' : b=1
  · rw [hb,h',mul_one]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h'
  have h₆ : 2*p∣G := by rw [hb];exact Nat.mul_dvd_mul_left _ hd
  by_cases h' : p=2
  · rw [h'] at h₆
    obtain ⟨l,_,hl⟩ := hh 4 (h₆.trans h₄) (h₆.trans h₅)
    have h₇ := Nat.prime_two.dvd_of_dvd_pow (show 2∣q^l by rw [←hl];decide)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h₇
    omega
  have h₇ := (dvd_mul_left p 2).trans h₆
  obtain ⟨l,_,hl⟩ := hh p (h₇.trans h₄) (h₇.trans h₅)
  have hp₀ := hp.two_le
  have hl₀ : 1≤l := by
    have hp₁ : p ≤ a p := increasing.id_le p
    by_contra! ht
    rw [show l=0 by omega,pow_zero] at hl
    omega
  have h₈ : 3∣a p := by rw [hl,←h₁];simpa only [pow_one] using pow_dvd_pow 3 hl₀
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two h'
  have h₉ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
  have := Nat.dvd_sub h₈ h₉
  rw [OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel_left] at this
  omega

theorem even_row_descent (hy : 26≤y) (hc : ¬y.Prime) (hx : 2≤x)
    (hxy : x*y≤n) (hs : incrementAt x*incrementAt y*a n≤a x*a y)
    (hq : q.Prime) (ha : a y=q^j*c) (ht : c ≤ incrementAt y)
    (he : 2∣x-1) (hf : 2∣y) (hb : q≠3 ∨ (x-1).gcd y≠2) :
    Bad y ∧ Earlier n := by
  have h₀ := incrementAt_pos (show 0<x by omega)
  have h₁ : incrementAt y≤1 := by
    by_contra! hh
    have h₂ : LightPair x y :=
      ⟨hx,by omega,hh.trans_le (Nat.le_mul_of_pos_left _ h₀),
        (Nat.mul_le_mul_left _ (increasing.monotone hxy)).trans hs⟩
    obtain ⟨h₃,h₄⟩ := h₂.exact_two hh hq ha ht he hf
    exact hb.elim (fun h => h h₃) (fun h => h h₄)
  have h₂ := increasing (show y-1<y by omega)
  have h₃ : Bad y := ⟨by omega,hc,by omega,by omega,by unfold incrementAt at h₁;omega⟩
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₄
  exact ⟨h₃,y,h₄.trans_le hxy,h₃⟩

theorem LightPair.all_odd_terms (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) (hc : c ≤ incrementAt y)
    (he : 2∣x-1) (hy : 2∣y) :
    ∀ p : ℕ, p.Prime → p≠2 → p∣y → a p ∣ a x ∧ ¬p∣x-1 := by
  obtain ⟨h₀,h₁⟩ := h.exact_two hg hq ha hc he hy
  intro p hp hp' hd
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two hp'
  have hp₀ := hp.two_le
  have h₂ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
  have h₃ : ¬3∣a p := by
    intro hh
    have := Nat.dvd_sub hh h₂
    rw [OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel_left] at this
    omega
  refine ⟨h.power_modulus hg hq ha hc p hd
    (by rw [h₀];exact (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm),?_⟩
  intro hh
  have := Nat.le_of_dvd (show 0<2 by decide)
    ((Nat.dvd_gcd hh hd).trans (dvd_of_eq h₁))
  omega

/-- A modular exclusion at any prime divisor of y, using the whole
predecessor term at x. -/
theorem LightPair.prime_overlap (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) (hc : c ≤ incrementAt y)
    (hx : x.Prime) (hx₀ : 3≤x) (hy : 2∣y)
    {p : ℕ} (hp : p.Prime) (hp' : p≠2) (hd : p∣y) :
    (a p).Coprime (a (x-1)) := by
  obtain ⟨w,hw⟩ := hx.odd_of_ne_two (by omega)
  have he : 2∣x-1 := by omega
  have h₀ := (h.all_odd_terms hg hq ha hc he hy p hp hp' hd).1
  have h₁ : (a x).Coprime (a (x-1)) := by
    rw [OMA.A211384.prime_increment x hx₀ hx]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact Nat.Coprime.coprime_dvd_left h₀ h₁

theorem LightPair.prime_exclusions (h : LightPair x y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a y=q^j*c) (hc : c ≤ incrementAt y)
    (hx : x.Prime) (hx₀ : 3≤x) (hy : 2∣y) :
    (3∣y → ¬4∣x-1) ∧ (11∣y → ¬4∣x-1) ∧ (13∣y → ¬9∣x-1) := by
  have aux {p t r : ℕ} (hp : p.Prime) (hp' : p≠2) (hr : r.Prime)
      (h₀ : r∣a p) (h₁ : r∣a t) (hd : p∣y) (he : t∣x-1) : False := by
    have h₂ := h.prime_overlap hg hq ha hc hx hx₀ hy hp hp' hd
    exact hr.ne_one ((Nat.Coprime.coprime_dvd_left h₀ h₂).eq_one_of_dvd
      (h₁.trans (term_dvd he)))
  exact ⟨aux Nat.prime_three (by decide) Nat.prime_two (by decide) (by decide),
    aux (by decide : Nat.Prime 11) (by decide) Nat.prime_two (by decide +kernel) (by decide),
    aux (by decide : Nat.Prime 13) (by decide) (by decide : Nat.Prime 5)
      (by decide +kernel) (by decide +kernel)⟩

end A211384Global
#print axioms A211384Global.LightPair.small_cofactor
#print axioms A211384Global.divisor_count_power
#print axioms A211384Global.LightPair.power_card
#print axioms A211384Global.LightPair.cross_power
#print axioms A211384Global.power_count_descent
#print axioms A211384Global.LightPair.power_modulus
#print axioms A211384Global.LightPair.power_jump
#print axioms A211384Global.LightPair.exact_two
#print axioms A211384Global.even_row_descent
#print axioms A211384Global.LightPair.all_odd_terms
#print axioms A211384Global.LightPair.prime_overlap
#print axioms A211384Global.LightPair.prime_exclusions
