import A211384Track22MixedFull

/-!
# Isolation between all distinct divisors of a low odd index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Either the smaller divisor is already large or we can multiply
both divisors by a common large prime. -/
theorem AboveTwo.mixed_spread (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y →
      ∀ i j, i∣y → j∣y → 1<i → i+4≤j → 2*i<j := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨w,hw⟩ := hg.triples.large_factor b (2*u+4)
  refine ⟨w,?_⟩
  intro n y h hy i j hi hj ht hl
  apply Nat.lt_of_not_ge
  intro he
  by_cases hh : u≤i
  · have hd := h.part hj (by omega)
    exact hu n _ _ h.before hh hl he hd.2.1 (h.part hi ht).2.2 hd.2.2
  obtain ⟨p,hp,hp',hv⟩ := hw n y h.before hy h.low.2.1 h.odd h.low.2.2
  have part (d) (hd : d∣y) (hk : 1<d) (hz : d<p) : Band n b (p*d) := by
    have ho := hp.coprime_of_not_dvd (fun hw => by
      have := Nat.le_of_dvd (by omega : 0<d) hw
      omega : ¬p∣d)
    exact h.part (ho.mul_dvd_of_dvd_of_dvd hp' hd)
      (Nat.lt_of_lt_of_le hp.large (Nat.le_mul_of_pos_right _ (by omega)))
  have h₁ := part i hi ht (by omega)
  have h₂ := part j hj (by omega) (by omega)
  have := Nat.le_mul_of_pos_right p (by omega : 0<i)
  have hv' := Nat.mul_le_mul_left p hl
  rw [Nat.mul_add,Nat.mul_comm p 4] at hv'
  exact hu n _ _ h.before (by omega) (by omega)
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ he)
    h₂.2.1 h₁.2.2 h₂.2.2

def DivSpread (y : Nat) :=
  ∀ i j, i∣y → j∣y → 1<i → i+4≤j → 2*i<j

theorem DivSpread.cancel (h : DivSpread y) (hy : 0<i)
    (hi : i∣d) (hj : j∣d) (hl : i<j) (hk : 4≤k) (hh : k*d∣y) : 2*i<j := by
  have h₁ := Nat.mul_le_mul_left k (by omega : i+1≤j)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have := Nat.le_mul_of_pos_right k hy
  have h₂ := h _ _ (Nat.dvd_trans (Nat.mul_dvd_mul_left k hi) hh)
    (Nat.dvd_trans (Nat.mul_dvd_mul_left k hj) hh) (by omega) (by omega)
  rw [Nat.mul_left_comm] at h₂
  exact Nat.lt_of_mul_lt_mul_left h₂

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mixed_spread
#print axioms A211384Rounding.DivSpread.cancel
