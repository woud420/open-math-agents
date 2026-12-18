import A211384Track21GcdTwin

/-!
# The first multiple after the left endpoint

For r a proper divisor of l+1, the first multiple of r in
[lt,(l+1)t] is j=lt+(t mod r). Thus the r-row at j dominates
the minimum of the antitone r-row on the rescaled band.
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

theorem aligned_odd_reach (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 1<r) (hs : 1<s) (hk : r*s=l+1) :
    let j := l*(q-p)+(q-p)%r
    (q-p)%r≠1 ∧ ∀ x, l*(q-p)≤r*x → x≤ s*(q-p) →
      mult r (s*(l*(q-p)))*B≤ mult r (s*(q-p)) ∧
      mult r (s*(q-p))≤ mult r x ∧ mult r x≤ mult r (r*x) ∧
      (r*x=j → mult r x≤ mult r j) := by
  intro j
  have hl := h.limits.2.1
  have ht := h.grid_gap.1
  have he₀ : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have ho : ¬2∣r := by intro hh;have := dvd_mul_of_dvd_left hh s;omega
  have hr₀ : 0<r := by omega
  have hs₀ : 0<s := by omega
  have hr₁ : r<l := by have := Nat.mul_le_mul_left r (show 2≤ s from hs);rw [mul_two] at this;omega
  have hh := grid_corner_ratio (show ¬Decrease ((l+1)*l*(q-p)) by rwa [mul_comm (l+1)])
    ht hk (mul_one l) hr (show 1<l by omega) hs₀ (by decide)
    (.inl (by omega)) (by rw [f.right,f.back])
  rw [one_mul,mul_left_comm l s] at hh
  constructor
  · intro hu
    have hx := Nat.div_add_mod (q-p) r
    have hy : r∣(l+1)*(q-p) := by rw [←hk];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    have hz : (l+1)*(q-p)=p+r*((q-p)/r) := by
      rw [Nat.succ_mul,←h.cofactor.1]
      have := h.odd
      omega
    rw [hz] at hy
    have hp := (Nat.dvd_add_left (dvd_mul_right ..)).mp hy
    have := h.cofactor.2.2
    exact (h.left.eq_one_or_self_of_dvd _ hp).elim (by omega) (by omega)
  intro x hi hj
  have hx : 1<x := by
    by_contra! hh
    have h₀ := Nat.mul_le_mul_left r hh
    have h₁ := Nat.le_mul_of_pos_right l (show 0<q-p by omega)
    rw [mul_one] at h₀
    omega
  have hy : r*x≤(l+1)*(q-p) := by rw [←hk,mul_assoc];exact Nat.mul_le_mul_left _ hj
  have hu : r*r*x<l*(l+1)*(q-p) := by
    rw [mul_assoc,mul_assoc l]
    exact (Nat.mul_le_mul_left _ hy).trans_lt (Nat.mul_lt_mul_of_pos_right hr₁
      (Nat.mul_pos (Nat.succ_pos _) (by omega)))
  have h₁ := aligned_all_antitone h f he hb hr₀ hr₁ hi (by rw [←mul_assoc,hk]) hj
  have h₂ := mono_product he hr₀ hx hr₀ (.inl ho) hu
  exact ⟨hh,h₁,h₂,fun h₀ => h₀ ▸ h₂⟩

theorem aligned_odd_remainder (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 1<r) (hs : 1<s) (hk : r*s=l+1) :
    (q-p)%r≠1 ∧ mult r (s*(l*(q-p)))*B≤ mult r (l*(q-p)+(q-p)%r) := by
  obtain ⟨hm,hh⟩ := aligned_odd_reach h f he hb hr hs hk
  let x := s*(q-p)-(q-p)/r
  have hx : x≤ s*(q-p) := Nat.sub_le ..
  have hx' : r*x=l*(q-p)+(q-p)%r := by
    unfold x
    rw [Nat.mul_sub,←mul_assoc,hk,Nat.succ_mul]
    have := Nat.div_add_mod (q-p) r
    omega
  obtain ⟨ha,hb',_,hc⟩ := hh x (by omega) hx
  exact ⟨hm,ha.trans (hb'.trans (hc hx'))⟩

end A211384Track20
#print axioms A211384Track20.aligned_odd_reach
#print axioms A211384Track20.aligned_odd_remainder
