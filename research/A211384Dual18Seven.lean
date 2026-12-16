import A211384Dual18Triad

/-!
# Sevenfold pair growth unless the maximum rows have quotients 4, 5, 6
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {d p q r x y u v t C K : ℕ} {S : Finset ℕ}

theorem Six.no_eight (h : Six d S) (hp : p∈S) : ¬8∣mult 2 (d/p) := by
  intro hd
  obtain ⟨q,hq,hq',he⟩ := h.two_six
  have hg := (h.double_gain hp hq hq' he ((by decide : 4∣8).trans hd)).2
  have hx := row_pos (h.sub hp)
  have hy := row_pos (h.sub hq)
  have hu : 0 < mult 2 (d/p) := lt_of_lt_of_le (by decide : 0<2) (mult_lower hx 2)
  have hv : 0 < mult 2 (d/q) := lt_of_lt_of_le (by decide : 0<2) (mult_lower hy 2)
  have h₁ := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) hu.ne').mp hd
  have h₂ := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hv.ne').mp (by rw [he];decide)
  have h₃ := (Nat.factorization_le_iff_dvd (pos _ (Nat.mul_pos (by decide) hx)).ne'
    (Nat.mul_pos (by decide : 0<2) (basis_pos h.sub)).ne').mpr (h.cover p hp) 2
  rw [mult_eq,Nat.factorization_mul hu.ne' (pos _ hx).ne',
    Nat.factorization_mul (by decide : 2≠0) (basis_pos h.sub).ne',Finsupp.add_apply,
    Finsupp.add_apply,hq',show (2:ℕ).factorization 2=1 from Nat.factorization_pow_self (n:=1) Nat.prime_two] at h₃
  have h₄ := gcd_gain hx hy 2
  rw [hg,show (4:ℕ).factorization 2=2 from Nat.factorization_pow_self (n:=2) Nat.prime_two,mult_eq,mult_eq 2 (d/q),
    Nat.factorization_mul hu.ne' (pos _ hx).ne',Nat.factorization_mul hv.ne' (pos _ hy).ne',
    Finsupp.add_apply,Finsupp.add_apply] at h₄
  omega

theorem Six.all_rows (h : Six d S) (hp : p∈S) :
    mult 2 (d/p)=4 ∨ mult 2 (d/p)=5 ∨ mult 2 (d/p)=6 := by
  by_cases h₀ : 3∣mult 2 (d/p)
  · exact .inr (.inr (h.three_free hp h₀))
  have h₁ := h.no_eight hp
  have h₂ := h.five_absent hp
  obtain ⟨ha,hb,hc⟩ := h.options hp
  have hh : ∀ i : Fin 121, 4≤ i.val → i.val∣120 → ¬3∣i.val → ¬8∣i.val →
      (5∣i.val → ¬2∣i.val) → i.val=4 ∨ i.val=5 := by decide
  exact (hh ⟨_,hb⟩ ha hc h₀ h₁ h₂).imp_right Or.inl

theorem Six.five_six_gain (h : Six d S) (hq : q∈S) (hq' : topAt d 3 S q)
    (hr : r∈S) (hr' : topAt d 2 S r) (hr₀ : mult 2 (d/r)=6) :
    gain (d/q) (d/r)=3 := by
  have hq₀ := h.three_five hq hq'
  obtain ⟨hn,hg⟩ := h.odd_gain hr hq hq' Nat.prime_three (by decide) (by rw [hr₀];decide)
  rw [gain_symm] at hg
  have hx := row_pos (h.sub hq)
  have hy := row_pos (h.sub hr)
  have hu : 0 < mult 2 (d/q) := by omega
  have hv : 0 < mult 2 (d/r) := by omega
  have h₁ := h.toFamily.le_top hr' hq
  have h₂ := gcd_gain hx hy 2
  rw [mult_eq,mult_eq 2 (d/r),
    Nat.factorization_mul hu.ne' (pos _ hx).ne',Nat.factorization_mul hv.ne' (pos _ hy).ne',
    Finsupp.add_apply,Finsupp.add_apply,hq₀,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣5)] at h₂
  have := h.small _ hq _ hr (Ne.symm hn)
  have := gain_pos hx (d/r)
  by_contra! hh
  rw [show gain (d/q) (d/r)=6 by omega] at h₂
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) (n:=6) (by decide)).mp (by decide)
  omega

def Triad (d : ℕ) (S : Finset ℕ) : Prop :=
  ∃ p∈S, ∃ q∈S, ∃ r∈S, p≠q ∧ p≠r ∧ q≠r ∧
    mult 2 (d/p)=4 ∧ mult 2 (d/q)=5 ∧ mult 2 (d/r)=6 ∧
    topAt d 5 S p ∧ topAt d 3 S q ∧ topAt d 2 S r ∧
    gain (d/p) (d/q)=5 ∧ gain (d/p) (d/r)=4 ∧ gain (d/q) (d/r)=3

theorem Six.mandatory (h : Six d S) : Triad d S := by
  obtain ⟨p,hp,hp'⟩ := h.toFamily.at_top 5
  obtain ⟨q,hq,hq'⟩ := h.toFamily.at_top 3
  obtain ⟨r,hr,hr',hr₀⟩ := h.two_six
  have h₀ := h.five_four hp hp'
  have h₁ := h.all_rows hp
  have h₂ := h.three_five hq hq'
  obtain ⟨hpr,hg⟩ := h.double_gain hp hr hr' hr₀ h₀
  obtain ⟨hqp,hg'⟩ := h.odd_gain hq hp hp' (by decide) (by decide) (by rw [h₂])
  rw [gain_symm] at hg'
  have := gain_pos (row_pos (h.sub hp)) (d/q)
  have := h.small _ hp _ hq (Ne.symm hqp)
  exact ⟨p,hp,q,hq,r,hr,Ne.symm hqp,hpr,by intro hh;subst r;omega,by omega,h₂,hr₀,
    hp',hq',hr',by omega,hg,h.five_six_gain hq hq' hr hr' hr₀⟩

end A211384Dual18
#print axioms A211384Dual18.Six.all_rows
#print axioms A211384Dual18.Six.mandatory
