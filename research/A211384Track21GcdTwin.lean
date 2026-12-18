import A211384Track21GcdRidge

/-!
# Jumps on both sides at each proper divisor m of l+1

The last point just before m t is visible by the odd multiplier
(l+1)/m as soon as t exceeds that multiplier. The same upper
bound on the l-row applies throughout the preceding visible interval.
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
variable {m : ℕ}

theorem aligned_divisor_jump (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 1<r) (hk : r*m=l+1) (hw : r≤q-p) :
    mult l (m*(q-p)-1)≤V ∧
    B*a (l*(m*(q-p)-1))<a (l*(m*(q-p))) := by
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hm : ¬2∣m := by intro hh;have := dvd_mul_of_dvd_right hh r;omega
  have ho : ¬2∣r := by intro hh;have := dvd_mul_of_dvd_left hh m;omega
  have hm₀ : 0< m := by omega
  have h₀ : m≤l := by
    have := Nat.mul_le_mul_right m (show 2≤r from hr)
    omega
  have ht₀ := Nat.le_mul_of_pos_left (q-p) hm₀
  have hi : r*(m*(q-p)-1)=l*(q-p)+(q-p)-r := by
    rw [Nat.mul_sub,←mul_assoc,hk,Nat.succ_mul,mul_one]
  have hj : 1< m*(q-p)-1 := by omega
  have hh := aligned_oscillation h f he hm h₀ hj ho (by omega)
    (by rw [Nat.succ_mul];omega)
  exact ⟨hh.1,hh.2.2.1 (by omega)⟩

theorem aligned_divisor_two_jumps (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hr : 1<r) (hk : r*m=l+1)
    (hu : (r-2)≤2*m*(q-p)) (hw : (2*m-1)*(q-p)≤r-2) :
    let i := m*(q-p)+1
    B*a (m*(q-p))<a i ∧ 5000000< i ∧ a i=M i ∧
      (∀ x y : ℕ, x.Prime → y.Prime → i≠x*y) := by
  intro i
  have hp := h.size
  have hl : 2∣l := by by_contra hh;have := aligned_odd_one h he f hh;omega
  have hm : ¬2∣m := by intro hh;have := dvd_mul_of_dvd_right hh r;omega
  have ho : ¬2∣r := by intro hh;have := dvd_mul_of_dvd_left hh m;omega
  have hm₀ : 0< m := by omega
  have h₀ : m≤l := by
    have := Nat.mul_le_mul_right m (show 2≤r from hr)
    omega
  have ht₀ := Nat.le_mul_of_pos_left (q-p) hm₀
  have ht := h.grid_gap.1
  have hi : (r-2)*i=(l+1)*(q-p)-2*m*(q-p)+(r-2) := by
    unfold i
    rw [Nat.mul_succ,Nat.sub_mul,←mul_assoc,←mul_assoc,hk]
  have hj : 2< i := by unfold i;omega
  rw [Nat.sub_mul,one_mul] at hw
  rw [mul_assoc 2] at hu
  have hh : r-2<2*m*(q-p) := by rw [mul_assoc];omega
  have hk' : 2*m*(q-p)≤(l+1)*(q-p) := by
    apply Nat.mul_le_mul_right
    rw [←hk]
    exact Nat.mul_le_mul_right m hr
  have h₁ := aligned_oscillation h f he hm h₀ (show 1< i by omega) (y:=r-2) (by omega)
    (by rw [Nat.succ_mul] at hi;rw [Nat.succ_mul] at hk';omega) (by omega)
  have h₂ := h₁.2.2.2 (by unfold i;omega)
  have h₃ : i<l*(l+1)*(q-p) := by
    have h₃ := Nat.mul_le_mul_right (q-p) h₀
    have h₄ := Nat.mul_le_mul_right (q-p) (Nat.le_mul_of_pos_left (l+1) hp)
    rw [Nat.succ_mul] at h₄
    unfold i
    omega
  have hi' : ¬2∣i := by
    have := h.odd
    have := h.order
    have := h.left.eq_two_or_odd
    have := h.right.eq_two_or_odd
    have := dvd_mul_of_dvd_right (show 2∣q-p by omega) m
    unfold i
    omega
  obtain ⟨h₄,h₅,_,h₆⟩ := odd_jump_price he h₃ hj hi'
    (by rw [show i-1=m*(q-p) from Nat.add_sub_cancel ..]
        exact (Nat.mul_le_mul_right _ hb).trans_lt h₂)
  exact ⟨h₂,h₄,h₅,h₆⟩

end A211384Track20
#print axioms A211384Track20.aligned_divisor_jump
#print axioms A211384Track20.aligned_divisor_two_jumps
