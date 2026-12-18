import A211384Track21GcdEndpoint

/-!
# Subrows below a constant reduced interval

Every odd multiple of d whose odd multiple reaches the interior
has the identical l-row there. This includes proper odd divisors
of r and, for sufficiently large r, the opposite side l+1.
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

theorem aligned_flat_subrow (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hy : r*l<y) (hy' : y<r*(l+1)) (ho : ¬2∣y) (hc : c∣l) (hs : s∣y) :
    mult c (s*d)=mult c d := by
  have hl := h.size
  have hc₀ := Nat.pos_of_dvd_of_pos hc hl
  have hc₁ := Nat.le_of_dvd hl hc
  have hy₀ : 0<y := by omega
  have hk : y*d<(l+1)*(q-p) := by
    rw [ht,←mul_assoc,mul_comm (l+1) r]
    exact Nat.mul_lt_mul_of_pos_right hy' (by omega)
  have hu : c*y*d<l*(l+1)*(q-p) := by
    rw [mul_assoc,mul_assoc l]
    exact (Nat.mul_le_mul_right _ hc₁).trans_lt (Nat.mul_lt_mul_of_pos_left hk hl)
  obtain ⟨x,hx⟩ := hs
  have hs₀ := Nat.pos_of_mul_pos_right (show 0<s*x by omega)
  have hx₀ := Nat.pos_of_mul_pos_left (show 0<s*x by omega)
  have ht₀ : ¬2∣s := fun hv => ho (hx ▸ dvd_mul_of_dvd_left hv x)
  have hx₁ : ¬2∣x := fun hv => ho (hx ▸ dvd_mul_of_dvd_right hv s)
  have hs₁ := Nat.le_mul_of_pos_right s hx₀
  have h₁ := mono_product he hc₀ hd hs₀ (.inr ht₀)
    ((Nat.mul_le_mul_right d (Nat.mul_le_mul_left c (show s≤y by omega))).trans_lt hu)
  have h₂ := mono_product he hc₀ (hd.trans_le (Nat.le_mul_of_pos_left d hs₀)) hx₀
    (.inr hx₁) (by rw [hx] at hu;convert hu using 1;ring)
  rw [mul_left_comm x s,←mul_assoc s x,←hx,(aligned_plateau h f he hb hd hr ht h₀ hy hy' ho hc).1] at h₂
  exact le_antisymm h₂ h₁

theorem aligned_flat_divisor (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hc : c∣l) (hs : s∣r) (hs' : s<r) (ho : ¬2∣s) :
    mult c (s*d)=mult c d := by
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hx := dvd_mul_of_dvd_right hl r
  exact aligned_flat_subrow h f he hb hd hr ht h₀ (y:=r*l+s)
    (by omega) (by rw [Nat.mul_succ];omega) (by omega) hc
    (dvd_add (dvd_mul_of_dvd_left hs _) dvd_rfl)

end A211384Track20
#print axioms A211384Track20.aligned_flat_subrow
#print axioms A211384Track20.aligned_flat_divisor
