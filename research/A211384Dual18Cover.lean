import A211384Dual18Base

/-!
# A minimal family of prime deletions supplies its own doubling losses
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {d p q r x y u v t k : ℕ} {S : Finset ℕ}

def basis (d : ℕ) (S : Finset ℕ) := S.lcm (fun p => a (d/p))

structure Family (d t : ℕ) (S : Finset ℕ) : Prop where
  sub : S ⊆ d.primeFactors
  inhabited : S.Nonempty
  cover : ∀ p∈S, a (2*(d/p)) ∣ t * basis d S

structure MinimalFamily (d t : ℕ) (S : Finset ℕ) : Prop extends Family d t S where
  minimal : ∀ T ⊂ S, ¬Family d t T

theorem MinimalFamily.irreducible (h : MinimalFamily d t S) (p : ℕ) (hp : p∈S) :
    ¬Family d t (S.erase p) := h.minimal _ (Finset.erase_ssubset hp)

theorem row_pos (hp : p∈d.primeFactors) : 0<d/p := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos

theorem basis_pos (hs : S ⊆ d.primeFactors) : 0<basis d S :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun _ hp => (pos _ (row_pos (hs hp))).ne'))

theorem basis_eq (hd : 0<d) : basis d d.primeFactors = M d := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro p hp
    exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp),
        Nat.div_lt_self hd (Nat.prime_of_mem_primeFactors hp).one_lt⟩)
  exact from_cofactors hd (fun p hp => Finset.dvd_lcm hp)

theorem full (hd : 1<d) (h : a (2*d)∣t*M d) : Family d t d.primeFactors := by
  obtain ⟨p,hp,hd'⟩ := Nat.exists_prime_and_dvd hd.ne'
  refine ⟨Finset.Subset.refl _,⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩⟩,?_⟩
  intro q hq
  rw [basis_eq (by omega)]
  exact (term_dvd (Nat.mul_dvd_mul_left 2
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)))).trans h

theorem Family.minimal (h : Family d t S) : ∃ T ⊆ S, MinimalFamily d t T := by
  classical
  let U := S.powerset.filter (Family d t)
  have hu : U.Nonempty :=
    ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image U Finset.card hu
  obtain ⟨hs,hf⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp hs
  refine ⟨T,hsub,hf,?_⟩
  intro V hv he
  exact (Finset.card_lt_card hv).not_ge (hmin _
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hv.1.trans hsub),he⟩))

theorem Family.row (h : Family d t S) (hp : p∈S) :
    need t (d/p) * a (d/p) ∣ basis d S := by
  obtain ⟨b,hb⟩ : a (d/p) ∣ basis d S := Finset.dvd_lcm hp
  have h₁ := h.cover p hp
  rw [mult_eq,hb,mul_left_comm t,mul_comm _ (a (d/p))] at h₁
  have hp₀ := row_pos (h.sub hp)
  have hu := (lt_of_lt_of_le (by decide : 0<2) (mult_lower hp₀ 2))
  have hx := (lift_iff hu).mp (Nat.dvd_of_mul_dvd_mul_left (pos _ hp₀) h₁)
  rw [hb,mul_comm]
  exact Nat.mul_dvd_mul_left _ hx

theorem Family.nontrivial (h : Family d t S)
    (hl : ∀ p∈S, 1 < need t (d/p)) : 1<S.card := by
  obtain ⟨p,hp⟩ := h.inhabited
  by_contra! he
  have hs := Finset.card_eq_one.mp (show S.card=1 by have := Finset.card_pos.mpr h.inhabited;omega)
  obtain ⟨q,hq⟩ := hs
  have h₁ := h.row hp
  have h₂ := pos _ (row_pos (h.sub hp))
  have h₃ := hl p hp
  rw [hq] at hp h₁
  simp only [Finset.mem_singleton] at hp
  subst q
  simp only [basis,Finset.lcm_singleton,normalize_eq] at h₁
  exact h₃.not_ge (Nat.le_of_mul_le_mul_right
    (by rw [one_mul];exact Nat.le_of_dvd h₂ h₁) h₂)

theorem val_missing (hx : 0<x) (hy : 0<y) (r : ℕ) :
    (missing x y).factorization r = x.factorization r - y.factorization r := by
  rw [missing,Nat.factorization_div (Nat.gcd_dvd_left ..),Nat.factorization_gcd hx.ne' hy.ne',
    Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

theorem val_need (hx : 0<x) (ht : 0<t) (r : ℕ) :
    (need t x).factorization r + (a x).factorization r =
      max ((a (2*x)).factorization r - t.factorization r) ((a x).factorization r) := by
  have hu : 0 < mult 2 x := lt_of_lt_of_le (by decide : 0<2) (mult_lower hx 2)
  rw [need,val_missing hu ht,mult_eq,Nat.factorization_mul hu.ne' (pos _ hx).ne',
    Finsupp.add_apply]
  omega

theorem val_basis (hs : S ⊆ d.primeFactors) (r : ℕ) :
    (basis d S).factorization r = S.sup (fun p => (a (d/p)).factorization r) :=
  Finset.factorization_lcm (fun _ hp => (pos _ (row_pos (hs hp))).ne') _

/-- One row supplies a prime in another row's loss. No other row
in this family attains the supplier's valuation at this prime. -/
structure Source (d t : ℕ) (S : Finset ℕ) (p q r : ℕ) : Prop where
  recipient : p∈S
  donor : q∈S
  different : p≠q
  prime : r.Prime
  privateMax : ∀ j∈S, j≠q → (a (d/j)).factorization r < (a (d/q)).factorization r
  needed : r∣share t (d/p) (d/q)
  absent : ¬r∣need t (d/q)

theorem Family.top_absent (h : Family d t S) (hq : q∈S) (hr : r.Prime)
    (he : (basis d S).factorization r = (a (d/q)).factorization r) :
    ¬r∣need t (d/q) := by
  have hx := row_pos (h.sub hq)
  have hv := (Nat.factorization_le_iff_dvd (Nat.mul_pos (need_pos hx t) (pos _ hx)).ne'
    (basis_pos h.sub).ne').mpr (h.row hq) r
  rw [Nat.factorization_mul (need_pos hx t).ne' (pos _ hx).ne',Finsupp.add_apply,he] at hv
  intro hd
  have := (hr.pow_dvd_iff_le_factorization (k:=1) (need_pos hx t).ne').mp (by simpa)
  omega

theorem MinimalFamily.source (h : MinimalFamily d t S) (ht : 0<t) (hc : 1<S.card)
    (hq : q∈S) : ∃ p r, Source d t S p q r := by
  have hs := (Finset.erase_subset q S).trans h.sub
  have hn : (S.erase q).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq];omega)
  have hb : ¬∀ p ∈ S.erase q, a (2*(d/p)) ∣ t * basis d (S.erase q) :=
    fun h' => h.irreducible q hq ⟨hs,hn,h'⟩
  push Not at hb
  obtain ⟨p,hp,hp'⟩ := hb
  have h₀ := row_pos (hs hp)
  have h₁ := pos _ (by omega : 0<2*(d/p))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hp'
  push Not at hp'
  obtain ⟨r,k,hr,hd,hd'⟩ := hp'
  have h₂ := hr.pow_dvd_iff_le_factorization (k:=k) h₁.ne' |>.mp hd
  have h₃ := (hr.pow_dvd_iff_le_factorization
    (Nat.mul_pos ht (basis_pos hs)).ne').not.mp hd'
  have h₄ := (hr.pow_dvd_iff_le_factorization (Nat.mul_pos ht (basis_pos h.sub)).ne').mp
    (hd.trans (h.cover p (Finset.mem_erase.mp hp).2))
  rw [Nat.factorization_mul ht.ne' (basis_pos hs).ne',Finsupp.add_apply,val_basis hs] at h₃
  rw [Nat.factorization_mul ht.ne' (basis_pos h.sub).ne',Finsupp.add_apply] at h₄
  have h₅ (j : ℕ) (hj : j∈S.erase q) :
      t.factorization r + (a (d/j)).factorization r < k :=
    (Nat.add_le_add_left (Finset.le_sup (f:=fun i => (a (d/i)).factorization r) hj) _).trans_lt
      (Nat.lt_of_not_ge h₃)
  have hmax : (basis d S).factorization r = (a (d/q)).factorization r := by
    rw [val_basis h.sub]
    obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_eq_sup S h.inhabited
      (fun i => (a (d/i)).factorization r)
    rw [val_basis h.sub,hj'] at h₄
    by_cases he : j=q
    · rwa [he] at hj'
    have := h₅ j (Finset.mem_erase.mpr ⟨he,hj⟩)
    omega
  rw [hmax] at h₄
  obtain ⟨hne,hp₀⟩ := Finset.mem_erase.mp hp
  refine ⟨p,r,hp₀,hq,hne,hr,?_,?_,h.toFamily.top_absent hq hr hmax⟩
  · intro j hj hj'
    have := h₅ j (Finset.mem_erase.mpr ⟨hj',hj⟩)
    omega
  have h₆ := h₅ p hp
  have h₇ := val_need h₀ ht r
  have h₈ := pos _ (row_pos (h.sub hq))
  have h₉ := pos _ h₀
  apply Nat.dvd_gcd
  · simpa only [pow_one] using
      (hr.pow_dvd_iff_le_factorization (k:=1) (need_pos h₀ t).ne').mpr (by omega)
  simpa only [pow_one] using
    (hr.pow_dvd_iff_le_factorization (k:=1) (missing_pos _ h₈).ne').mpr
      (by rw [val_missing h₈ h₉];omega)

end A211384Dual18
#print axioms A211384Dual18.MinimalFamily.source
