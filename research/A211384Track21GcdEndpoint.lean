import A211384Track21GcdBetween

/-!
# The left endpoint of the plateau controls every earlier factor

The first odd multiple (rl+1)d determines Q_c on its left.
In particular the same upper bound holds at the even endpoint rld.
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

theorem aligned_flat_endpoint (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hc : c∣l) (hy : ¬2∣y) (hs : r*l=y*s) :
    mult c (s*d)≤ mult c (p-1) ∧ mult c (p-1)≤ mult c d := by
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hl₀ := h.size
  have hc₀ := Nat.pos_of_dvd_of_pos hc hl₀
  have hc₁ := Nat.le_of_dvd hl₀ hc
  have ht₀ : 0<d := by omega
  have hs₀ := Nat.pos_of_mul_pos_left (by rw [←hs];exact Nat.mul_pos (by omega) hl₀ : 0<y*s)
  have hy₀ : 0<y := by omega
  have hi : p-1=y*(s*d) := by rw [h.cofactor.1,ht,mul_left_comm,←mul_assoc r,hs,mul_assoc]
  have hj : p-1≤(r*l+1)*d := by rw [hi,←mul_assoc,←hs,Nat.succ_mul];omega
  have hj₀ : r*l+1<r*(l+1) := by rw [Nat.mul_succ];omega
  have hj₁ : (r*l+1)*d<(l+1)*(q-p) := by
    rw [ht,mul_left_comm (l+1) r,←mul_assoc r]
    exact Nat.mul_lt_mul_of_pos_right hj₀ ht₀
  have hu : c*y*(s*d)<l*(l+1)*(q-p) := by
    rw [mul_assoc,←hi,mul_assoc l]
    exact (Nat.mul_le_mul_right _ hc₁).trans_lt (Nat.mul_lt_mul_of_pos_left
      (hj.trans_lt hj₁) hl₀)
  rw [←h.cofactor.2.1] at hj₁
  have hm := mono_product he hc₀ (hd.trans_le (Nat.le_mul_of_pos_left _ hs₀)) hy₀ (.inr hy) hu
  have hn := h.monotone hc₁ le_rfl hj (by omega)
  have hh : ¬2∣r*l+1 := by have := dvd_mul_of_dvd_right hl r;omega
  rw [←hi] at hm
  rw [(aligned_plateau h f he hb hd hr ht h₀ (by omega) hj₀ hh hc).1] at hn
  exact ⟨hm,hn⟩

theorem aligned_flat_odd (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (ho : ¬2∣r) (hc : c∣l) :
    mult c (l*d)≤ mult c d :=
  let hh := aligned_flat_endpoint h f he hb hd hr ht h₀ hc ho (rfl : r*l=r*l)
  hh.1.trans hh.2

theorem aligned_flat_full (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (ho : (4≤r) ∨ (l=2 ∧ ¬2∣r)) :
    2500000<d ∧ mult 2 (2*d)≤ mult 2 d := by
  by_cases h₁ : l=2 ∧ ¬2∣r
  · have h₂ := aligned_flat_odd h f he hb hd hr ht h₀ h₁.2 (show 2∣l by omega)
    rw [h₁.1] at h₂
    have h₃ := (aligned_flat_size h f he hb hd hr ht h₀).1
    exact ⟨lt_of_not_ge (fun hg => (strict_two_twice (by omega) hg).not_ge h₂),h₂⟩
  exact aligned_flat_deep h f he hb hd (by omega) ht h₀ (by omega)

end A211384Track20
#print axioms A211384Track20.aligned_flat_endpoint
#print axioms A211384Track20.aligned_flat_odd
#print axioms A211384Track20.aligned_flat_full
