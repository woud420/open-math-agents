import A211384Track22RecoverCatalog

/-!
# Uniform decay of a modulus with two odd prime divisors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem Twin.side (h : Twin x s r) :
    1 < x/r ∧ 1 < x/s ∧ 5*(x/r) ≤ x ∧ 2*(x/s) ≤ x := by
  obtain ⟨hr,hs,hg⟩ := h.contains
  obtain ⟨hl,hh,_⟩ := h
  obtain ⟨hp,hd,ho⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hq,he,_⟩ := Nat.mem_primeFactors.mp hs
  have h₁ := Nat.mul_div_cancel' hd
  have h₂ := Nat.mul_div_cancel' he
  have h₃ := (Nat.mul_le_mul_right (x/r) hg).trans h₁.le
  have h₄ := (Nat.mul_le_mul_right (x/s) (show 2 ≤ s by omega)).trans h₂.le
  have hh' : 1 < x/r := by
    have hh₁ := (tie_mass_div hr).1
    by_contra! hi
    rw [show x/r = 1 by omega,Nat.mul_one] at h₁
    rw [←h₁] at he
    have := hp.eq_one_or_self_of_dvd s he
    omega
  have hv : 1 < x/s := by
    have hh₂ := (tie_mass_div hs).1
    by_contra! hi
    rw [show x/s = 1 by omega,Nat.mul_one] at h₂
    rw [←h₂] at hd
    have := Nat.le_of_dvd hq.pos hd
    omega
  exact ⟨hh',hv,h₃,h₄⟩

theorem HighRatio.twin_mod (h : HighRatio w) (ha : Prior n) (hn : w < n)
    (hk : 18 ≤ k) (hw : 2^(k-1) ≤ w.log2) (hx : x ≤ w) (ht : Twin x s r) :
    8*(2^k)^3*r^3*modulus (2*x) ≤ a (2*w) := by
  obtain ⟨hr,hs,h₁,h₂⟩ := ht.side
  have he := (Nat.mem_primeFactors.mp ht.contains.1).2.1
  have hl := ratio_share ha hn hk hw (by omega : 0 < x/r) (h₁.trans hx)
    ((Nat.mul_div_cancel' he).le.trans hx)
  have hb := h.two (by omega) hr hs (h₂.trans hx) (by omega) hl
  have hg := orbit_shares_bound twoPrime (by omega : 0 < x)
  have hs' := ht.2.1
  rw [orbitShares,ht.2.2,Finset.prod_insert (by simp;omega),prod_singleton] at hg
  apply (Nat.mul_le_mul_left _ hg).trans
  rw [←Nat.mul_assoc,←quot 2 w]
  exact Nat.mul_le_mul hb (term_mono hx)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Twin.side
#print axioms A211384Rounding.LastFall.HighRatio.twin_mod
