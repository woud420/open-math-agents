import A211384Track22RecoverOutside

/-!
# A large jump with either an odd least prime or at least three odd factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem large_log_base (hw : 2^17 ≤ w.log2) : 2^37 ≤ w := by
  have hs : w ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ 2^17 ≤ Nat.log2 0) hw
  exact (Nat.le_log2 hs).mp (by omega)

theorem HighRatio.exceptional (g : HighRatio w) (h : Prior n)
    (hl : 2^17 ≤ w.log2) (hn : w < n) (hi : a w*a w < a (2*w)) :
    ∃ p x r s, w < p*x ∧ p*x ≤ 2*w ∧ TieLeast p (p*x) ∧
      Factor x r ∧ Factor x s ∧ p < s ∧ s < r ∧ r < p*s ∧
      (p=2 → 3 ≤ (x.primeFactors.erase 2).card) ∧
      a (2*w) < 2*w*(a (p*x)-a (p*x-1)) := by
  have hw := large_log_base hl
  let S := (Icc 1 w).filter (fun x => (x.primeFactors.erase 2).card=2)
  have hc := g.dual (S:=S) h hn hl fun x hx =>
    ⟨(mem_Icc.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  obtain ⟨j,hh,ht,hb,hg⟩ := outside_pigeon (by omega : 1 < w) hc
    (by have := above (by omega : 1<w);omega) hi
  obtain ⟨p,x,rfl,hp⟩ := tie_least_exists (show 1 < j by omega)
  have hx := Nat.pos_of_mul_pos_left (by omega : 0 < p*x)
  have hs : ¬Apart p x := by
    intro ha
    have he := step_le (show 3 ≤ p*x by omega)
    have h₁ := apart_bound h hp hx ht hw hn ha
    exact (hi.trans hg).not_ge ((Nat.mul_le_mul_left _ (by omega :
      a (p*x)-a (p*x-1) ≤ modulus (p*x))).trans h₁)
  unfold Apart at hs
  push Not at hs
  obtain ⟨r,s,hr,hs,h₁,h₂,h₃⟩ := hs
  refine ⟨p,x,r,s,hh,ht,hp,hr,hs,h₁,h₂,h₃,?_,hg⟩
  rintro rfl
  have hm : ({r,s} : Finset ℕ) ⊆ x.primeFactors.erase 2 := by
    intro t ht
    rw [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr.1,hr.2,hx.ne'⟩⟩
    exact mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hs.1,hs.2,hx.ne'⟩⟩
  have hv := card_le_card hm
  rw [card_pair (by omega : r ≠ s)] at hv
  by_contra! he
  exact hb x (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩) rfl

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.large_log_base
#print axioms A211384Rounding.LastFall.HighRatio.exceptional
