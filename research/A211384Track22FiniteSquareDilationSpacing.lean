import A211384Track22FiniteSquareDilationRate

/-!
# Four consecutive places for every low doubling quotient
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z c : ℕ}

/-- At two indexes a fixed distance apart, a short window of three
and five multiples suffices. No power of the index is lost to the gap. -/
theorem Prior.dilation_spacing (h : Prior n)
    (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k)
    (hx : 2^(k+20*H+6)≤x) (hl : x+4≤y) (hy : y≤2*x) (hn : 2*y<n)
    (hb : Q 2 x≤b) (hc : Q 2 y≤c) :
    2^(k-24*H)<(c*b)^(2*(20*H+1)) := by
  rw [show k+20*H+6=k+20*H+3+3 by omega,Nat.pow_add] at hx
  have he : 8≤2^(k+20*H+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k+20*H+3)
  obtain ⟨v,hv,hv',h₁⟩ := h.spacing (by omega) hl hy hn hb hc
  have h₂ := h.dilation_quot (by decide : 3≤3) (by omega : 3*v≤n) hh hk hu (by omega)
  rw [Nat.pow_mul,Nat.pow_two]
  exact Nat.lt_of_lt_of_le h₂ (Nat.pow_le_pow_left h₁ _)

/-- An inclusive first boundary can contribute one further place. -/
theorem Prior.dilation_edge (h : Prior n)
    (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k)
    (hx : 2^(k+20*H+6)≤x) (hl : x+5≤y) (hy : y≤2*x) (hn : 2*y≤n)
    (hb : Q 2 x≤b) (hc : Q 2 y≤c) :
    2^(k-24*H)<(c*b*b)^(2*(20*H+1)) := by
  have hp := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hx
  have h₁ := low_middle hp hy (by omega : x≤y-1) (by omega) hb hc
  exact h.dilation_spacing hh hk hu hx (by omega) (by omega) (by omega) hb h₁

/-- Applied directly to an odd primary multiplier at a passing boundary. -/
theorem Peak.dilation_volume (h : Peak 2 q z) (hz : 26≤z) (hq : 5≤q) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k) (hx : 2^(k+20*H+6)≤q*z-q) :
    2^(k-24*H)<packCeiling z^(4*(20*H+1)) := by
  have h₀ := Nat.mul_le_mul_left q hz
  have h₁ : ∀ i, q*z-q ≤ i → i < q*z → Q 2 i≤packCeiling z := by
    intro i hi hi'
    have h₂ := h.pack_inside hz hb hs hf (by rw [Nat.mul_sub,Nat.mul_one];exact hi) hi'
    have hp := positive (by omega : 0<z-1)
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*a (z-1))).mpr
    rw [Nat.mul_left_comm,←Nat.mul_assoc]
    omega
  rw [show 4*(20*H+1)=2*(2*(20*H+1)) by omega,Nat.pow_mul,Nat.pow_two]
  exact h.before.dilation_spacing hh hk hu hx (by omega) (by omega)
    (by rw [Nat.mul_assoc];omega) (h₁ _ (Nat.le_refl _) (by omega))
    (h₁ (q*z-1) (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.dilation_spacing
#print axioms A211384Rounding.Prior.dilation_edge
#print axioms A211384Rounding.Peak.dilation_volume
