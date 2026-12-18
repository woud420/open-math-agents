import A211384Track21InteriorWideBound
import A211384Track21Compare

/-!
# A comparison between early doubling and tripling at five million
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

open A211384GreedyTable.Fifth A211384Bit19
set_option exponentiation.threshold 3000
set_option maxHeartbeats 200000000

theorem wide_binary_cap (ht : 1250000≤t) (hu : t≤2500000) :
    mult 2 t≤2^640 := by
  have hh : a (2*t)≤2^640*a t := ceilRows_sound
    (xs:=[1713074,2065244,2297294,2344979,2500000]) (by decide +kernel) ht hu
  rw [mult_eq] at hh
  exact Nat.le_of_mul_le_mul_right hh (pos _ (by omega))

theorem wide_three_anchor : 2^1280< mult 3 5000000 := by
  let ds := [4991000,3743250,2994600,2139000]
  have hb : 0<readTerm 5000000 ∧ 2^1280*readTerm 5000000<jointRead ds := by
    unfold ds
    decide +kernel
  have hc : ∀ i ∈ ds, 0< i ∧ i≤5000000 ∧ i∣14973000 := by
    unfold ds
    decide
  apply Nat.lt_of_mul_lt_mul_right (a:=a 5000000)
  rw [←mult_eq,←readTerm_eq (by decide) (by decide) hb.1.ne']
  exact hb.2.trans_le ((Nat.le_of_dvd (pos _ (by decide : 0<14973000))
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans
      (increasing.monotone (by decide)))

theorem wide_three_jump (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) (hl : 3*s=l) (hs : 4≤ s) :
    mult 2 (q-p)^2< mult 3 (q-p) := by
  obtain ⟨hx,ho,_⟩ := wide_both h he ht
  have hi := h.upper_prefix he ho hl (by omega) (by decide : 1<5000000)
    ((by decide : 5000000≤4*1250000).trans (Nat.mul_le_mul hs hx.le))
  have hu := Nat.pow_le_pow_left (wide_binary_cap hx.le ht) 2
  rw [←pow_mul,show 640*2=1280 by decide] at hu
  exact hu.trans_lt (wide_three_anchor.trans_le hi)

end A211384Track20
#print axioms A211384Track20.wide_binary_cap
#print axioms A211384Track20.wide_three_anchor
#print axioms A211384Track20.wide_three_jump
