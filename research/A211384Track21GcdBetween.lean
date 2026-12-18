import A211384Track21GcdFifth

/-!
# An odd point of a constant row forces a binary loss

Whenever rl+j is twice an odd number and 2 ≤ j ≤ r−2,
the next odd point bounds the doubling quotient there.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem aligned_flat_between (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hy : r*l+1<2*y) (hy' : 2*y+1<r*(l+1)) (ho : ¬2∣y) :
    2500000<d ∧ mult 2 (2*d)≤ mult 2 d := by
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hx := h.limits.2.1
  have hd' := (aligned_flat_size h f he hb hd hr ht h₀).1
  have hy₀ : 0<y := by omega
  have ht₀ : 0<d := by omega
  have hi : p-1≤ y*(2*d) := by
    rw [h.cofactor.1, ht,mul_left_comm l r,←mul_assoc r,←mul_assoc y,mul_comm y 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have hj : y*(2*d)≤(2*y+1)*d := by
    rw [←mul_assoc y,mul_comm y 2];exact Nat.mul_le_mul_right _ (by omega)
  have hk : (2*y+1)*d<(l+1)*(q-p) := by
    rw [ht,mul_left_comm (l+1) r,←mul_assoc r]
    exact Nat.mul_lt_mul_of_pos_right hy' ht₀
  have hu : 2*y*(2*d)<l*(l+1)*(q-p) := by
    rw [mul_assoc,mul_assoc l]
    apply (Nat.mul_lt_mul_of_pos_left (hj.trans_lt hk) (by decide : 0<2)).trans_le
    exact Nat.mul_le_mul_right _ hx
  rw [←h.cofactor.2.1] at hk
  have hm := mono_product he (by decide : 0<2) (by omega : 1<2*d) hy₀ (.inr ho) hu
  have hn := h.monotone hx hi hj (by omega)
  rw [(aligned_plateau h f he hb hd hr ht h₀ (by omega) hy' (by omega) hl).1] at hn
  have hh := hm.trans hn
  exact ⟨lt_of_not_ge (fun hg => (strict_two_twice (by omega) hg).not_ge hh),hh⟩

theorem aligned_flat_deep (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 4≤r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (ho : l≠2 ∨ r≠5) :
    2500000<d ∧ mult 2 (2*d)≤ mult 2 d := by
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have h₁ := (aligned_flat_size h f he hb hd (by omega) ht h₀).2
  by_cases hx : 4∣r*l
  · exact aligned_flat_between h f he hb hd (by omega) ht h₀ (y:=r*l/2+1)
      (by omega) (by rw [Nat.mul_succ r l];omega) (by omega)
  have hl₀ : l=2 := h₁.resolve_right (fun hh => hx (dvd_mul_of_dvd_right hh.1 _))
  rw [hl₀] at hx
  exact aligned_flat_between h f he hb hd (by omega) ht h₀ (y:=r+2)
    (by rw [hl₀];omega) (by rw [hl₀];omega) (by omega)

end A211384Track20
#print axioms A211384Track20.aligned_flat_between
#print axioms A211384Track20.aligned_flat_deep
