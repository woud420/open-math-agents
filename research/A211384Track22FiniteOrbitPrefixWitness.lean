import A211384Track22FiniteOrbitPrefixSeparate
import A211384Track22OrbitReversePredecessor

/-!
# An earlier small relative jump forced by each failed deletion cap at a repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_prefix_witness (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    {f : Nat → Nat} (hp : ∀ d,1≤d → d≤p*z/2 → f d=a d)
    (hi : i∈primeRows z) (hu : ¬z/i∣i) (ht : ¬OrbitPrefixAllows f p z i t) :
    t<multiplier (p*i) ∧ t*a (p*i)≤(t+1)*a (p*i-1) := by
  have ha := (h.tall_either hz hs hf hh).elim id id
  obtain ⟨he,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hd := orbit_unique_divides h.pair.left h.base hi hu he hb
  have hl := orbit_prefix_tall h.pair.left h.base hp hi he hb ha ht
  rw [(orbit_prefix_cost h.pair.left h.base hp hi).2.2] at hl
  have h₁ := ((prime_rows_iff (by omega : 0<z)).mp hi).1.1
  have h₂ := Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) h₁
  have h₃ := hl.trans_le (Nat.le_of_dvd (mul_pos_of_step h₂) hd)
  refine ⟨h₃,?_⟩
  by_cases hv : 3≤p*i
  · exact orbit_reverse_predecessor hv (k:=t+1) h₃
  have h₄ := Nat.le_mul_of_pos_right p h₁
  have h₅ := h.pair.odd
  have h₆ := h.pair.left.large
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_prefix_witness
