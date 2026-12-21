import A211384Track22FiniteOrbitSpanUniform
import A211384Track22FiniteRungGap
import A211384Track22FiniteCofaceTailCount

/-!
# The large-prime alternative becomes empty at a square-root logarithmic cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_span_panel_limit (hx : 0<x) (hk : Nat.log 2 x<k*k)
    (t : Nat) : ¬RungPanel x (2^k) t k := by
  rintro ⟨l,⟨hl,_⟩,he⟩
  have ha : l⊆x.primeFactors := by
    intro r hr
    obtain ⟨⟨hp,hd⟩,_⟩ := hl r hr
    exact Nat.mem_primeFactors.mpr ⟨prime_iff.mp hp,hd,by omega⟩
  have h₁ := tail_count (by decide : 1<2) hx ha (k:=k) (fun _ hr=>(hl _ hr).2)
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ he.le) h₁) hk

theorem orbit_span_near (h : ¬ScaleWidth 2 (rungFront 2 x k) 1) :
    ∃ r s, Factor x r ∧ Factor x s ∧ 2<s ∧ s<r ∧ r<2*s ∧ r≤2^k := by
  unfold ScaleWidth at h
  push Not at h
  obtain ⟨s,hs,ht⟩ := h
  let l := (rungFront 2 x k).filter fun r=>s≤r ∧ r<2*s
  have hb : ∀ r∈rungFront 2 x k, Factor x r ∧ 2<r ∧ r≤2^k := by
    intro r hr
    obtain ⟨hr,h₁,h₂⟩ := Finset.mem_filter.mp hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have := hp.two_le
    exact ⟨⟨prime_iff.mpr hp,hd⟩,by omega,h₁⟩
  obtain ⟨r,hr,hh⟩ : ∃ r∈l,r≠s := by
    by_contra! h₁
    have h₂ : l⊆{s} := fun r hr=>Finset.mem_singleton.mpr (h₁ r hr)
    exact not_lt_of_ge (le_trans (Finset.card_le_card h₂) (by simp)) ht
  obtain ⟨hr,h₁,h₂⟩ := Finset.mem_filter.mp hr
  exact ⟨r,s,(hb r hr).1,(hb s hs).1,(hb s hs).2.1,by omega,h₂,(hb r hr).2.2⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_span_panel_limit
#print axioms A211384Rounding.orbit_span_near
