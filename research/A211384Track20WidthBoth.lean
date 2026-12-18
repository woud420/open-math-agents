import A211384Track20WidthKeep
import A211384Aligned20Factors

/-!
# A necessary equality for factors on the lower side
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19 A211384Direct20
variable {l V s : ℕ}

structure RigidWidth (n l V t : ℕ) : Prop extends ExactWidth n l V t where
  rigid : ∀ r, r∣l → ¬2∣r → mult r (l*t)=mult r t

theorem rigid_start (h : Aligned n p q l V) (he : ¬Decrease n) :
    RigidWidth n l V (q-p) :=
  ⟨width_start h he,fun _ hr ho => h.odd_factor he hr ho dvd_rfl⟩

theorem RigidWidth.compare (f : RigidWidth n l V (r*d)) (he : ¬Decrease n)
    (hr : r∣l) (ho : ¬2∣r) (hd : 2≤d) :
    mult r (l*d)=mult r (r*d) ∧
    (mult r ((l+1)*d)< mult r (r*d) ∨ (mult l d=V ∧ mult (l+1) d=V+1)) := by
  have hl := f.height
  have hp := Nat.pos_of_dvd_of_pos hr (by omega : 0<l)
  have ht := f.top
  have hs := (Nat.mul_le_mul_right (r*d)
    (Nat.le_mul_of_pos_left (l+1) (by omega : 0<l))).trans_lt ht
  have h₀ : mult r (l*d)≤ mult r (r*d) := by
    rw [←f.rigid r hr ho,mul_left_comm l r]
    refine mono_product he hp (hd.trans (Nat.le_mul_of_pos_left d (by omega : 0<l))) hp (.inl ho) ?_
    rw [show r*r*(l*d)=l*r*(r*d) by ring]
    exact (Nat.mul_le_mul_right (r*d) (Nat.mul_le_mul_left l
      ((Nat.le_of_dvd (by omega : 0<l) hr).trans (Nat.le_succ l)))).trans_lt ht
  have h₁ : mult r (r*d)≤ mult r (l*d) := by
    obtain ⟨s,hs'⟩ := hr
    have hsp : 0< s := Nat.pos_of_mul_pos_left (by omega : 0<r*s)
    rw [hs',mul_comm r s,mul_assoc]
    apply mono_product he hp f.width hsp (.inl ho)
    rw [←hs']
    exact (Nat.mul_le_mul_right (r*d) (Nat.le_succ l)).trans_lt hs
  refine ⟨le_antisymm h₀ h₁,?_⟩
  rcases (row_compare he (by omega) hd hp hs f.low f.high).2.2 with hh|hh
  · exact .inl (hh.trans_le h₀)
  exact .inr ⟨hh.1,hh.2.1⟩

end A211384Track20
#print axioms A211384Track20.rigid_start
#print axioms A211384Track20.RigidWidth.compare
