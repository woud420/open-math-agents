import A211384Track22FiniteSpanGridRich
import A211384Track22FiniteTieTotientGlobal

/-!
# Few prime factors below the square of the binary length
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {e : Finset Nat}

def spanGridDepth (z : Nat) := (z.log2+1).log2+6
def spanGridStart (z : Nat) := 24*((z.log2+1)^spanGridDepth z)^4

theorem span_grid_depth (z : Nat) :
    21*(Nat.log 2 z+1)+1<2^spanGridDepth z := by
  have h₀ := Nat.lt_log2_self (n:=z.log2+1)
  rw [Nat.pow_succ] at h₀
  rw [←Nat.log2_eq_log_two,spanGridDepth,Nat.pow_add]
  omega

theorem Peak.span_grid_medium (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q) (hb : 2≤B)
    (he : ∀ r∈e, Factor z r ∧ 2<r ∧ r≤t)
    (ht : t^spanGridDepth z≤B^2) :
    e.card<spanGridDepth z := by
  by_contra! hl
  obtain ⟨f,hf',h₀⟩ := Finset.exists_subset_card_eq hl
  have h₁ : spanRoot f≤B^2 := by
    have h₂ : spanRoot f≤ ∏ _∈f,t := Finset.prod_le_prod'
      (fun r hr=>(he r (hf' hr)).2.2)
    rw [Finset.prod_const,h₀] at h₂
    exact Nat.le_trans h₂ ht
  have h₃ := h.span_grid_subset hz hs hf hh hd hq hb
    (fun r hr=>⟨(he r (hf' hr)).1,(he r (hf' hr)).2.1⟩) h₁
  rw [h₀] at h₃
  exact Nat.not_lt_of_ge h₃ (span_grid_depth z)

theorem Peak.span_grid_sparse (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : spanGridStart z≤q) (hx : x∣z) :
    (x.primeFactors.filter (fun r=>2<r ∧ r≤(z.log2+1)^2)).card<spanGridDepth z := by
  have h₀ : 0<z.log2 := by rw [Nat.log2_eq_log_two];exact Nat.log_pos (by decide) (by omega)
  have h₁ : 0<spanGridDepth z := by unfold spanGridDepth;omega
  apply h.span_grid_medium hz hs hf hh hd (B:=(z.log2+1)^spanGridDepth z)
    hq (Nat.le_trans (by omega) (Nat.le_self_pow h₁.ne' _)) (t:=(z.log2+1)^2)
  · intro r hr
    obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp hr
    have h₂ := Nat.mem_primeFactors.mp hr
    exact ⟨⟨prime_iff.mpr h₂.1,Nat.dvd_trans h₂.2.1 hx⟩,hr'⟩
  rw [← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul]

end A211384Rounding
#print axioms A211384Rounding.span_grid_depth
#print axioms A211384Rounding.Peak.span_grid_medium
#print axioms A211384Rounding.Peak.span_grid_sparse
