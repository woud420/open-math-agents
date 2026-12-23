import A211384Track22RecoverTrace

/-!
# Residues at a simultaneous prime start and prime half successor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem prime_exclude (hp : x.Prime) (hd : 1 < d) (hx : d < x) : ¬ d ∣ x := by
  intro hi
  have := (prime_iff.mpr hp).factors _ hi
  omega

theorem half_start (hp : x.Prime) (hq : (r+1).Prime) (hr : 2*r+1=x)
    (hx : 13 ≤ x) :
    12 ∣ x-1 ∧ (x-1)%60 ∈ ({0,12,36} : Finset ℕ) := by
  have h₂ := prime_exclude hq (by decide : 1 < 2) (by omega)
  have h₃ := prime_exclude hq (by decide : 1 < 3) (by omega)
  have h₅ := prime_exclude hq (by decide : 1 < 5) (by omega)
  have ht := prime_exclude hp (by decide : 1 < 3) (by omega)
  have hv := prime_exclude hp (by decide : 1 < 5) (by omega)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  have hr' : r%3=0 := by
    have he : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
    rcases he with h|h|h <;> omega
  have hu : 12 ∣ x-1 := by
    have ht : 2 ∣ r/3 := by omega
    omega
  refine ⟨hu,?_⟩
  have hh : (x-1)%60 = 0 ∨ (x-1)%60 = 12 ∨ (x-1)%60 = 24 ∨
      (x-1)%60 = 36 ∨ (x-1)%60 = 48 := by omega
  rcases hh with h|h|h|h|h <;> omega

theorem triple_gap (h : Miss n p x w b) (hp : x.Prime) (hx : 5 ≤ x)
    (hv : x-1=y) :
    a (y+(w+1)) ≤ a y+2*w := by
  have hu := h.shortfall
  have he := fees_at_most_two n x w
  have hs := prime_step (prime_iff.mpr hp) (by omega)
  rw [hv] at hs
  rw [show y+(w+1)=x+w by omega]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prime_exclude
#print axioms A211384Rounding.LastFall.half_start
#print axioms A211384Rounding.LastFall.triple_gap
