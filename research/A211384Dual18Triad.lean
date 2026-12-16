import A211384Dual18Six

/-!
# The exceptional three quotients when all common factors grow at most sixfold
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {d p q r x y u v t C K : ℕ} {S : Finset ℕ}

theorem Six.double_gain (h : Six d S) (hp : p∈S) (hq : q∈S)
    (ht : topAt d 2 S q) (he : mult 2 (d/q)=6) (hd : 4∣mult 2 (d/p)) :
    p≠q ∧ gain (d/p) (d/q)=4 := by
  have h₀ : 2∣need 2 (d/p) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    have hx : (mult 2 (d/p)).gcd 2 * need 2 (d/p) = mult 2 (d/p) :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hy := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right (mult 2 (d/p)) 2) (need 2 (d/p))
    rw [hx] at hy
    exact hd.trans hy
  have h₁ := h.toFamily.lt_top ht hp Nat.prime_two h₀
  have hx := row_pos (h.sub hp)
  have hy := row_pos (h.sub hq)
  have hu : 0 < mult 2 (d/p) := lt_of_lt_of_le (by decide : 0<2) (mult_lower hx 2)
  have hv : 0 < mult 2 (d/q) := lt_of_lt_of_le (by decide : 0<2) (mult_lower hy 2)
  have h₂ := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hu.ne').mp hd
  have h₃ := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hv.ne').mp (by rw [he];decide)
  have h₄ : 4∣gain (d/p) (d/q) := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (gain_pos hx _).ne').mpr
    rw [gcd_gain hx hy,mult_eq,mult_eq 2 (d/q),
      Nat.factorization_mul hu.ne' (pos _ hx).ne',Nat.factorization_mul hv.ne' (pos _ hy).ne',
      Finsupp.add_apply,Finsupp.add_apply]
    omega
  have hn : p≠q := by intro hh;subst p;omega
  have := h.small p hp q hq hn
  have := gain_pos hx (d/q)
  exact ⟨hn,by omega⟩

theorem Six.three_five (h : Six d S) (hp : p∈S) (ht : topAt d 3 S p) :
    mult 2 (d/p)=5 := by
  obtain ⟨q,hq,hq',he⟩ := h.two_six
  have h₀ := h.top_odd hp ht Nat.prime_three (by decide)
  have h₁ : ¬4∣mult 2 (d/p) := by
    intro hd
    have h₂ := (h.double_gain hp hq hq' he hd).2
    have h₃ := (h.odd_gain hq hp ht Nat.prime_three (by decide) (by rw [he];decide)).2
    rw [gain_symm,h₂] at h₃
    omega
  obtain ⟨ha,hb,hc⟩ := h.options hp
  have hg : ¬5∣mult 2 (d/p) ∨ ¬2∣mult 2 (d/p) := by
    by_cases h₄ : 5∣mult 2 (d/p)
    · exact .inr (h.five_absent hp h₄)
    exact .inl h₄
  have hu : ∀ i : Fin 121, 4≤ i.val → i.val∣120 → ¬3∣i.val → ¬4∣i.val →
      (¬5∣i.val ∨ ¬2∣i.val) → i.val=5 := by decide
  exact hu ⟨_,hb⟩ ha hc h₀ h₁ hg

theorem Six.three_free (h : Six d S) (hp : p∈S) (hd : 3∣mult 2 (d/p)) :
    mult 2 (d/p)=6 := by
  obtain ⟨q,hq,hq',he⟩ := h.two_six
  obtain ⟨r,hr,hr'⟩ := h.toFamily.at_top 3
  have h₀ := h.three_five hr hr'
  have h₁ : ¬4∣mult 2 (d/p) := by
    intro hh
    have h₂ := (h.double_gain hp hq hq' he hh).2
    have h₃ := common_divides _ _ (row_pos (h.sub hp)) hd (show 3∣mult 2 (d/q) by omega)
    omega
  have h₂ : ¬5∣mult 2 (d/p) := by
    intro hh
    obtain ⟨hn,hg⟩ := h.odd_gain hp hr hr' Nat.prime_three (by decide) hd
    have := common_divides _ _ (row_pos (h.sub hp)) hh (show 5∣mult 2 (d/r) by omega)
    have := h.small _ hp _ hr hn
    have := gain_pos (row_pos (h.sub hp)) (d/r)
    omega
  obtain ⟨ha,hb,hc⟩ := h.options hp
  have hu : ∀ i : Fin 121, 4≤ i.val → i.val∣120 → 3∣i.val → ¬4∣i.val →
      ¬5∣i.val → i.val=6 := by decide
  exact hu ⟨_,hb⟩ ha hc hd h₁ h₂

theorem Six.five_four (h : Six d S) (hp : p∈S) (ht : topAt d 5 S p) :
    4∣mult 2 (d/p) := by
  obtain ⟨r,hr,hr'⟩ := h.toFamily.at_top 3
  have h₀ := h.three_five hr hr'
  have h₁ := h.top_odd hp ht (by decide) (by decide)
  have h₂ : ¬3∣mult 2 (d/p) := by
    intro hh
    obtain ⟨hn,hg⟩ := h.odd_gain hp hr hr' Nat.prime_three (by decide) hh
    have h₃ := (h.odd_gain hr hp ht (by decide) (by decide) (by rw [h₀])).2
    rw [gain_symm] at h₃
    have := h.small _ hp _ hr hn
    have := gain_pos (row_pos (h.sub hp)) (d/r)
    omega
  obtain ⟨ha,hb,hc⟩ := h.options hp
  have hu : ∀ i : Fin 121, 4≤ i.val → i.val∣120 → ¬3∣i.val → ¬5∣i.val →
      4∣i.val := by decide
  exact hu ⟨_,hb⟩ ha hc h₂ h₁

end A211384Dual18
#print axioms A211384Dual18.Six.five_four
