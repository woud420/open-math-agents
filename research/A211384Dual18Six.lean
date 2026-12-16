import A211384Dual18Pass

/-!
# If every pair gain is at most six, the original binary maximum
can be attained on a row with doubling quotient six.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {d p q r x y u v t C K : ℕ} {S : Finset ℕ}

structure Six (d : ℕ) (S : Finset ℕ) : Prop extends Family d 2 S where
  low : ∀ p∈S, 4≤ mult 2 (d/p)
  small : Small d 7 S

theorem Six.quot (h : Six d S) (hp : p∈S) : mult 2 (d/p)∣120 := by
  have h₀ : (mult 2 (d/p)).gcd 2 * need 2 (d/p) = mult 2 (d/p) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rw [←h₀]
  refine Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (show need 2 (d/p)∣60 from ?_)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r k hr hd
  by_cases hk : k=0
  · simp [hk]
  obtain ⟨q,hq,hne,h₁⟩ := h.toFamily.need_share hp hr (by omega) hd
  have hx := row_pos (h.sub hp)
  have h₂ := h₁.trans (share_dvd hx 2 (d/q))
  have h₃ := (Nat.le_of_dvd (gain_pos hx _) h₂).trans_lt (h.small _ hp _ hq hne)
  have h₄ := pow_pos hr.pos k
  interval_cases r^k <;> decide

theorem Six.top_quot (h : Six d S) (hp : p∈S) (ht : topAt d r S p)
    (hr : r.Prime) : ¬(2*r ∣ mult 2 (d/p)) := by
  have h₀ := h.toFamily.top_absent hp hr ht
  intro hh
  have hx : (mult 2 (d/p)).gcd 2 * need 2 (d/p) = mult 2 (d/p) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hy := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right (mult 2 (d/p)) 2) (need 2 (d/p))
  rw [hx] at hy
  exact h₀ (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (hh.trans hy))

theorem Six.top_odd (h : Six d S) (hp : p∈S) (ht : topAt d r S p)
    (hr : r.Prime) (hr' : r≠2) : ¬(r∣mult 2 (d/p)) := by
  have h₀ := h.toFamily.top_absent hp hr ht
  intro hh
  have hx : (mult 2 (d/p)).gcd 2 * need 2 (d/p) = mult 2 (d/p) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rw [←hx] at hh
  exact hr' ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
    (((hr.dvd_mul.mp hh).resolve_right h₀).trans (Nat.gcd_dvd_right ..)))

theorem Six.odd_gain (h : Six d S) (hp : p∈S) (hq : q∈S)
    (ht : topAt d r S q) (hr : r.Prime) (hr' : r≠2) (hd : r∣mult 2 (d/p)) :
    p≠q ∧ r∣gain (d/p) (d/q) := by
  have h₀ : r∣need 2 (d/p) := by
    have hx : (mult 2 (d/p)).gcd 2 * need 2 (d/p) = mult 2 (d/p) :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    rw [←hx] at hd
    exact (hr.dvd_mul.mp hd).resolve_left (fun hx' => hr'
      ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hx'.trans (Nat.gcd_dvd_right ..))))
  have h₁ := h.toFamily.lt_top ht hp hr h₀
  exact ⟨fun hh => by subst p;omega,h.toFamily.grow hp hq hr hd h₁⟩

theorem Six.options (h : Six d S) (hp : p∈S) :
    4≤ mult 2 (d/p) ∧ mult 2 (d/p)<121 ∧ mult 2 (d/p)∣120 :=
  ⟨h.low _ hp,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) (h.quot hp)),h.quot hp⟩

theorem Six.five_even (h : Six d S) (hp : p∈S) (ht : topAt d 5 S p) :
    2∣mult 2 (d/p) := by
  obtain ⟨ha,hb,hc⟩ := h.options hp
  have hh : ∀ i : Fin 121, 4≤ i.val → i.val∣120 → ¬5∣i.val → 2∣i.val := by decide
  exact hh ⟨_,hb⟩ ha hc (h.top_odd hp ht (by decide) (by decide))

theorem Six.five_absent (h : Six d S) (hp : p∈S) (hf : 5∣mult 2 (d/p)) :
    ¬2∣mult 2 (d/p) := by
  obtain ⟨q,hq,hq'⟩ := h.toFamily.at_top 5
  obtain ⟨hn,hg⟩ := h.odd_gain hp hq hq' (by decide) (by decide) hf
  have hx := row_pos (h.sub hp)
  intro he
  have := common_divides _ _ hx he (h.five_even hq hq')
  have := h.small _ hp _ hq hn
  have := gain_pos hx (d/q)
  omega

theorem Six.two_six (h : Six d S) :
    ∃ q∈S, topAt d 2 S q ∧ mult 2 (d/q)=6 := by
  obtain ⟨q,hq,hq'⟩ := h.toFamily.at_top 2
  have hp : ∃ p∈S, topAt d 2 S p ∧ 2∣mult 2 (d/p) := by
    by_cases hh : 2∣mult 2 (d/q)
    · exact ⟨q,hq,hq',hh⟩
    obtain ⟨ha,hb,hc⟩ := h.options hq
    have hu : ∀ i : Fin 121, 4≤ i.val → i.val∣120 → ¬2∣i.val → 5∣i.val := by decide
    have hf : 5∣mult 2 (d/q) := hu ⟨_,hb⟩ ha hc hh
    obtain ⟨p,hp,hp'⟩ := h.toFamily.at_top 5
    have he := h.five_even hp hp'
    obtain ⟨hn,hg⟩ := h.odd_gain hq hp hp' (by decide) (by decide) hf
    refine ⟨p,hp,?_,he⟩
    by_contra ht
    have h₀ := lt_of_le_of_ne (h.toFamily.le_top hq' hp) (fun hh' => ht (hq'.trans hh'.symm))
    have h₁ := h.toFamily.grow hp hq Nat.prime_two he h₀
    rw [gain_symm] at h₁
    have := h.small _ hq _ hp hn
    have := gain_pos (row_pos (h.sub hq)) (d/p)
    omega
  obtain ⟨p,hp,ht,he⟩ := hp
  obtain ⟨ha,hb,hc⟩ := h.options hp
  have hu : ∀ i : Fin 121, 4≤ i.val → i.val∣120 → 2∣i.val → ¬4∣i.val → ¬5∣i.val →
      i.val=6 := by decide
  exact ⟨p,hp,ht,hu ⟨_,hb⟩ ha hc he (h.top_quot hp ht Nat.prime_two)
    (fun hh => h.five_absent hp hh he)⟩

end A211384Dual18
#print axioms A211384Dual18.Six.two_six
