import A211384Track21GcdInside

/-!
# Every earlier record inside a wide constant reduction

An odd multiple of each x with 2x+2d ≤ t reaches the band before
its last odd multiple of d. The constant there bounds every divisor row.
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

theorem aligned_flat_earlier (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hc : c∣l) (hx : 1<x) (hi : 2*x+2*d≤q-p) :
    mult c x ≤ mult c d := by
  have hl := h.size
  have hc₀ := Nat.pos_of_dvd_of_pos hc hl
  have hc₁ := Nat.le_of_dvd hl hc
  have hp := h.odd
  have ht₀ := h.grid_gap.1
  have hr₀ : 2<r := by
    by_contra! hh
    have := Nat.mul_le_mul_right d hh
    omega
  obtain ⟨y,hy₀,hy₁,ho,hy₂⟩ : ∃ y, r*l<y ∧ y<r*(l+1) ∧ ¬2∣y ∧ r*(l+1)≤y+2 := by
    rw [Nat.mul_succ]
    by_cases h₂ : 2∣r*l+r
    · exact ⟨r*l+r-1,by omega,by omega,by omega,by omega⟩
    exact ⟨r*l+r-2,by omega,by omega,by omega,by omega⟩
  have hk : y*d<(l+1)*(q-p) := by
    rw [ht,←mul_assoc,mul_comm (l+1) r]
    exact Nat.mul_lt_mul_of_pos_right hy₁ (by omega)
  have hf : p-1+2*x≤y*d := by
    have ht' := Nat.mul_le_mul_right d hy₂
    rw [mul_comm r (l+1),mul_assoc,←ht,Nat.succ_mul,add_mul] at ht'
    rw [h.cofactor.1]
    omega
  let m := (p-1)/x
  have hm : m*x≤p-1 := Nat.div_mul_le_self _ _
  have hn : p-1< m*x+x := by
    have := Nat.mod_lt (p-1) (show 0<x by omega)
    have hh := Nat.div_add_mod (p-1) x
    unfold m
    rw [mul_comm x] at hh
    omega
  obtain ⟨j,hj,hj₀,hj₁,hj₂⟩ : ∃ j, 0<j ∧ ¬2∣j ∧ p-1≤j*x ∧ j*x≤y*d := by
    by_cases h₂ : 2∣m
    · exact ⟨m+1,Nat.succ_pos _,by omega,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega⟩
    exact ⟨m+2,Nat.succ_pos _,by omega,by rw [add_mul];omega,by rw [add_mul];omega⟩
  have hu : c*j*x<l*(l+1)*(q-p) := by
    rw [mul_assoc,mul_assoc l]
    exact (Nat.mul_le_mul_right _ hc₁).trans_lt (Nat.mul_lt_mul_of_pos_left
      (hj₂.trans_lt hk) hl)
  rw [←h.cofactor.2.1] at hk
  have hh := h.monotone hc₁ hj₁ hj₂ (by omega)
  rw [(aligned_plateau h f he hb hd hr ht h₀ hy₀ hy₁ ho hc).1] at hh
  exact (mono_product he hc₀ hx hj (.inr hj₀) hu).trans hh

end A211384Track20
#print axioms A211384Track20.aligned_flat_earlier
