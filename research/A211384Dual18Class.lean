import A211384Dual18Small

/-!
# Classification of all rows when all pair gains are below five
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {d p q r x y u v t C K : ℕ} {S : Finset ℕ}

def topAt (d r : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
  (basis d S).factorization r = (a (d/q)).factorization r

theorem Family.at_top (h : Family d t S) (r : ℕ) : ∃ q∈S, topAt d r S q := by
  unfold topAt
  rw [val_basis h.sub]
  exact Finset.exists_mem_eq_sup _ h.inhabited _

theorem Family.le_top (h : Family d t S) (hq : topAt d r S q) (hp : p∈S) :
    (a (d/p)).factorization r ≤ (a (d/q)).factorization r := by
  rw [←hq]
  exact (Nat.factorization_le_iff_dvd (pos _ (row_pos (h.sub hp))).ne'
    (basis_pos h.sub).ne').mpr (Finset.dvd_lcm hp) _

theorem Family.lt_top (h : Family d t S) (hq : topAt d r S q) (hp : p∈S)
    (hr : r.Prime) (hd : r∣need t (d/p)) :
    (a (d/p)).factorization r < (a (d/q)).factorization r := by
  apply lt_of_le_of_ne (h.le_top hq hp)
  intro hh
  exact h.top_absent hp hr (hq.trans hh.symm) hd

theorem Family.grow (h : Family d t S) (hp : p∈S) (hq : q∈S)
    (hr : r.Prime) (h₀ : r∣mult 2 (d/p))
    (h₁ : (a (d/p)).factorization r < (a (d/q)).factorization r) :
    r∣gain (d/p) (d/q) := by
  have hx := row_pos (h.sub hp)
  have hy := row_pos (h.sub hq)
  refine gain_dvd hx _ h₀ ?_
  simpa only [pow_one] using
    (hr.pow_dvd_iff_le_factorization (k:=1) (missing_pos _ (pos _ hy)).ne').mpr
      (by rw [val_missing (pos _ hy) (pos _ hx)];omega)

theorem Family.eight (h : Family d t S) (hp : p∈S) (hq : q∈S)
    (h₀ : 8∣mult 2 (d/p)) (h₁ : 4∣mult 2 (d/q))
    (h₂ : (a (d/p)).factorization 2 < (a (d/q)).factorization 2) :
    8∣gain (d/p) (d/q) := by
  have hx := row_pos (h.sub hp)
  have hy := row_pos (h.sub hq)
  have hu : 0 < mult 2 (d/p) := lt_of_lt_of_le (by decide : 0<2) (mult_lower hx 2)
  have hv : 0 < mult 2 (d/q) := lt_of_lt_of_le (by decide : 0<2) (mult_lower hy 2)
  have h₃ := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) hu.ne').mp h₀
  have h₄ := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hv.ne').mp h₁
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) (gain_pos hx _).ne').mpr
  rw [gcd_gain hx hy,mult_eq,mult_eq 2 (d/q),
    Nat.factorization_mul hu.ne' (pos _ hx).ne',Nat.factorization_mul hv.ne' (pos _ hy).ne',
    Finsupp.add_apply,Finsupp.add_apply]
  omega

theorem Family.three_top (h : Family d 4 S) (hs : Small d 5 S)
    (hu : ∀ p∈S, 3≤ mult 2 (d/p)) (he : p∈S) (he' : topAt d 3 S p) :
    4∣mult 2 (d/p) := by
  have h₀ := h.top_absent he Nat.prime_three he'
  have h₁ : ¬3∣mult 2 (d/p) := by
    have hx : (mult 2 (d/p)).gcd 4 * need 4 (d/p) = mult 2 (d/p) :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    intro hh
    rw [←hx] at hh
    exact (by decide : ¬3∣4)
      (((Nat.prime_three.dvd_mul.mp hh).resolve_right h₀).trans (Nat.gcd_dvd_right ..))
  have hd := h.small_quot hs he
  have hl := hu p he
  have hh : ∀ i : Fin 49, 3≤ i.val → i.val∣48 → ¬3∣i.val → 4∣i.val := by decide
  exact hh ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hl hd h₁

theorem Family.three_or_four_dvd (h : Family d 4 S) (hs : Small d 5 S)
    (hu : ∀ p∈S, 3≤ mult 2 (d/p)) (hp : p∈S) :
    mult 2 (d/p)=3 ∨ 4∣mult 2 (d/p) := by
  obtain ⟨q,hq,hq'⟩ := h.at_top 3
  have h₁ := h.three_top hs hu hq hq'
  have hd := h.small_quot hs hp
  have hl := hu p hp
  have hh : ∀ i : Fin 49, 3≤ i.val → i.val∣48 →
      i.val=3 ∨ 4∣i.val ∨ 6∣i.val := by decide
  rcases hh ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hl hd with h₀|h₀|h₀
  · exact .inl h₀
  · exact .inr h₀
  have hd' : 3∣need 4 (d/p) := by
    have hx : (mult 2 (d/p)).gcd 4 * need 4 (d/p) = mult 2 (d/p) :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have h₃ : 3∣mult 2 (d/p) := (by decide : 3∣6).trans h₀
    rw [←hx] at h₃
    exact (Nat.prime_three.dvd_mul.mp h₃).resolve_left
      (fun hx' => (by decide : ¬3∣4) (hx'.trans (Nat.gcd_dvd_right ..)))
  have hlt := h.lt_top hq' hp Nat.prime_three hd'
  have h₂ := h.grow hp hq Nat.prime_three ((by decide : 3∣6).trans h₀) hlt
  have hx := row_pos (h.sub hp)
  have h₃ := common_divides _ _ hx ((by decide : 2∣6).trans h₀) ((by decide : 2∣4).trans h₁)
  have h₄ := hs p hp q hq (by intro hh';subst q;omega)
  have := gain_pos hx (d/q)
  omega

theorem Family.twice_top (h : Family d 4 S) (hs : Small d 5 S)
    (hu : ∀ p∈S, 3≤ mult 2 (d/p)) :
    ∃ q∈S, topAt d 2 S q ∧ 4∣mult 2 (d/q) := by
  obtain ⟨q,hq,hq'⟩ := h.at_top 2
  rcases h.three_or_four_dvd hs hu hq with hx|hx
  · obtain ⟨p,hp,hp'⟩ := h.at_top 3
    have h₀ := h.three_top hs hu hp hp'
    have h₁ : 3∣need 4 (d/q) := by rw [need,hx];decide
    have h₂ := h.lt_top hp' hq Nat.prime_three h₁
    refine ⟨p,hp,?_,h₀⟩
    have h₃ := h.le_top hq' hp
    by_contra hh
    have h₄ := lt_of_le_of_ne h₃ (fun eq => hh (hq'.trans eq.symm))
    have h₅ := h.grow hp hq Nat.prime_two ((by decide : 2∣4).trans h₀) h₄
    have h₆ := h.grow hq hp Nat.prime_three (by rw [hx]) h₂
    rw [gain_symm] at h₆
    have h₇ := hs p hp q hq (by intro he;subst p;omega)
    have h₈ := gain_pos (row_pos (h.sub hp)) (d/q)
    omega
  exact ⟨q,hq,hq',hx⟩

theorem Family.classify (h : Family d 4 S) (hs : Small d 5 S)
    (hu : ∀ p∈S, 3≤ mult 2 (d/p)) (hp : p∈S) :
    mult 2 (d/p)=3 ∨ mult 2 (d/p)=4 := by
  rcases h.three_or_four_dvd hs hu hp with h₀|h₀
  · exact .inl h₀
  obtain ⟨q,hq,hq'⟩ := h.at_top 3
  have h₁ := h.three_top hs hu hq hq'
  have h₂ := h.small_quot hs hp
  have h₃ := hu p hp
  have h₄ : ¬3∣mult 2 (d/p) := by
    intro hh
    have hd' : 3∣need 4 (d/p) := by
      have hx : (mult 2 (d/p)).gcd 4 * need 4 (d/p) = mult 2 (d/p) :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
      rw [←hx] at hh
      exact (Nat.prime_three.dvd_mul.mp hh).resolve_left
        (fun hx' => (by decide : ¬3∣4) (hx'.trans (Nat.gcd_dvd_right ..)))
    have ht := h.lt_top hq' hp Nat.prime_three hd'
    have h₅ := h.grow hp hq Nat.prime_three hh ht
    have h₆ := common_divides _ _ (row_pos (h.sub hp)) h₀ h₁
    have h₇ := hs p hp q hq (by intro he;subst p;omega)
    have h₈ := gain_pos (row_pos (h.sub hp)) (d/q)
    omega
  obtain ⟨r,hr,hr',h₅⟩ := h.twice_top hs hu
  have h₆ : ¬8∣mult 2 (d/p) := by
    intro hh
    have hx : 2∣need 4 (d/p) := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4)
      have hy : (mult 2 (d/p)).gcd 4 * need 4 (d/p) = mult 2 (d/p) :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
      have hz := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right (mult 2 (d/p)) 4) (need 4 (d/p))
      rw [hy] at hz
      exact hh.trans hz
    have ht := h.lt_top hr' hp Nat.prime_two hx
    have h₇ := h.eight hp hr hh h₅ ht
    have h₈ := hs p hp r hr (by intro he;subst p;omega)
    have h₉ := gain_pos (row_pos (h.sub hp)) (d/r)
    omega
  have ht : ∀ i : Fin 49, 3≤ i.val → i.val∣48 → 4∣i.val → ¬3∣i.val → ¬8∣i.val →
      i.val=4 := by decide
  exact .inr (ht ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h₂)⟩ h₃ h₂ h₀ h₄ h₆)

end A211384Dual18
#print axioms A211384Dual18.Family.classify
