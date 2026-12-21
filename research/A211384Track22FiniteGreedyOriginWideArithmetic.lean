import A211384Track22FiniteGreedyOriginWideGlobal

/-!
# An arithmetic lower bound on prime counts, even at many short exceptional divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originWideFactor (p z : Nat) := ∏ r∈originBelow p z,(p/r+1)

theorem Peak.origin_wide_arithmetic (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hi : 0< i) (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (he : originWideFactor p z*2^j*(p+3*i)≤p*p) :
    2*(i*j)+3<z.primeFactors.card := by
  let f := fun i=>if i<p then p/i+1 else 1
  have h₁ : (∏ i∈z.primeFactors,f i)=originWideFactor p z := by
    unfold originWideFactor originBelow f
    rw [Finset.prod_filter]
  have h₂ : p<z := by
    by_contra! hl
    have hc := h.root_equal hz hs hf hh (k:=0) (by
      intro r hr
      rw [Nat.pow_zero]
      exact (Nat.mem_primeFactors.mp hr).1.one_lt)
    obtain ⟨r,hr,s,hs',hn⟩ := Finset.one_lt_card.mp (show 1<z.primeFactors.card by omega)
    obtain ⟨hr',hr₀,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨hs',hs₀,_⟩ := Nat.mem_primeFactors.mp hs'
    have h₃ := Nat.le_of_dvd (by omega : 0<z)
      (((Nat.coprime_primes hr' hs').mpr hn).mul_dvd_of_dvd_of_dvd hr₀ hs₀)
    have hr₁ := lt_mul_of_one_lt_right hr'.pos hs'.one_lt
    have hs₁ := lt_mul_of_one_lt_left hs'.pos hr'.one_lt
    have h₄ : (p/r+1)*(p/s+1)≤originWideFactor p z := by
      have h₅ : ({r,s} : Finset Nat)⊆originBelow p z := by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact Finset.mem_filter.mpr ⟨hr,by omega⟩
        exact Finset.mem_filter.mpr ⟨by exact Nat.mem_primeFactors.mpr ⟨hs',hs₀,by omega⟩,by omega⟩
      simpa only [Finset.prod_pair hn,originWideFactor] using Finset.prod_le_prod_of_subset_of_one_le'
        (f:=fun x=>p/x+1) h₅ (fun _ _ _=>Nat.succ_pos _)
    have h₅ := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_mul_div_succ p hr'.pos)
      (Nat.lt_mul_div_succ p hs'.pos)
    rw [Nat.mul_mul_mul_comm] at h₅
    have h₆ := le_trans (Nat.mul_le_mul (le_trans h₃ hl) h₄)
      (Nat.mul_le_mul (Nat.le_add_right p (3*i)) (Nat.le_mul_of_pos_right _
        (Nat.pow_pos (by decide : 0<2) (n:=j))))
    rw [Nat.mul_comm (p+3*i)] at h₆
    exact Nat.not_le_of_gt h₅ (le_trans h₆ he)
  apply h.origin_wide_global hz hs hf hh hi hw hp j f _ (h₁ ▸ he)
  intro i hi
  by_cases hi' : i<p
  · rw [show f i=p/i+1 by simp only [f,if_pos hi']]
    refine ⟨Nat.succ_pos _,?_⟩
    unfold originShortTerm
    rw [if_neg (by omega)]
    exact term_mono (origin_wide_ceiling h₂ hi)
  rw [show f i=1 by simp only [f,if_neg hi'],Nat.one_mul]
  exact ⟨Nat.one_pos,origin_short_last hi (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_arithmetic
