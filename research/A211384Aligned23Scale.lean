import A211384Aligned23Split

/-!
# Two additional ranges for strict multiplication
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth A211384Bit19

theorem four_squared (hp : 600≤p) : 900*a p≤a (16*p) := by
  have := thirty (by omega : 10≤p)
  have := thirty (by omega : 10≤4*p)
  rw [show 4*(4*p)=16*p by omega] at this
  omega

theorem four_cubed (hp : 600≤p) : 27000*a p≤a (64*p) := by
  have := four_squared hp
  have := thirty (by omega : 10≤16*p)
  rw [show 4*(16*p)=64*p by omega] at this
  omega

theorem scale_104 (hp : 600≤p) : 60000*a p<a (104*p) := by
  have := eightfold hp
  have := over400 (by omega : 600≤8*p) (by omega : 13*(8*p)≤104*p)
  omega

theorem scale_128 (hp : 600≤p) : 135000*a p≤a (128*p) := by
  have := four_squared hp
  have := eightfold (by omega : 600≤16*p)
  rw [show 8*(16*p)=128*p by omega] at this
  omega

/-- The doubling quotient at 128 is prime. It cannot split as
Q₁₂₈(p)/a(128) times Q₂(128p). -/
theorem no_256 (h : Aligned n p q l V) (he : V=a l) : l≠256 := by
  intro hi
  subst l
  have ha : a 128 = 90720 := by
    rw [←table_eq 128 (by decide) (by decide)]
    decide +kernel
  have hb : a 256 = 5352480 := by
    rw [←table_eq 256 (by decide) (by decide)]
    decide +kernel
  refine h.split_surplus he (by decide : 256=2*128) (by decide) (by decide) ?_ ?_
  · intro hp
    exact (Nat.mul_lt_mul_of_pos_right (by omega : a 128<135000)
      (pos _ h.left.pos)).trans_le (scale_128 hp)
  rw [mult,show 2*128=256 by decide,hb,ha]
  decide +kernel

theorem no_108 (h : Aligned n p q l V) (he : V=a l) : l≠108 := by
  intro hi
  subst l
  have ha : a 108 = 49920 := by
    rw [←table_eq 108 (by decide) (by decide)]
    decide +kernel
  have hc := Nat.le_of_dvd (pos _ h.size) (h.saturated_divisor he (dvd_refl 108)).2
  have hp := h.limits.1
  have h₀ := (scale_104 (by omega : 600≤p)).trans_le
    (increasing.monotone (by omega : 104*p≤108*p))
  rw [mult_eq] at h₀
  have := Nat.lt_of_mul_lt_mul_right h₀
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.four_squared
#print axioms A211384Reflect19.Aligned.four_cubed
#print axioms A211384Reflect19.Aligned.scale_104
#print axioms A211384Reflect19.Aligned.scale_128
#print axioms A211384Reflect19.Aligned.no_256
#print axioms A211384Reflect19.Aligned.no_108
