import A211384Track21TripleMixed

/-!
# A shorter range remaining at a first odd decrease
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


set_option exponentiation.threshold 5000 in
theorem First.mixed_floor (h : First p q z) (hp : 5≤p) (hq : p≤q) (ht : 1877990400≤q*z) :
    625000<z := by
  have hz := h.hz
  by_contra! hh
  have hcap := ((increasing.monotone (by omega : 8*z≤5000000)).trans cap_five_million).trans
    (Nat.le_mul_of_pos_right _ (pos _ (by omega : 0<z)))
  by_cases hl : p≤8
  · have hg := Nat.mul_le_mul_right (q*z) (show 4≤p by omega)
    have h₀ := triple_mixed h.prior (by rwa [mul_assoc]) ht
    have h₁ := increasing.monotone hg
    rw [mult_eq,mult_eq p] at h₁
    have hi := (by decide +kernel : 2^2378≤2^2676).trans (h₀.le.trans (Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega))))
    have h₂ := Nat.mul_lt_mul_of_pos_right (hi.trans_lt h.hd) (pos z (by omega))
    rw [←mult_eq] at h₂
    exact h₂.not_ge ((increasing.monotone (Nat.mul_le_mul_right z hl)).trans (hcap))
  obtain ⟨i,y,hi,ho,hy,ha,hb,hc⟩ := fit_eight h.hp (by omega) hq
  have hu : i*y*(4*(2*z))<q*p*z := by
    rw [←mul_assoc 4 2,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by omega)
  have ha' : q*z≤ i*(2*z) := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ha
  have hb' : p*z≤y*(4*(2*z)) := by rw [←mul_assoc 4 2,←mul_assoc];exact Nat.mul_le_mul_right _ hb
  have h₁ := (h.swap.dilate (by omega) hi hy (.inl ho) hu ha' hb' rfl).1
  have h₂ : 4*(i*(2*z))<q*p*z := by
    apply lt_of_le_of_lt _ hu
    rw [show i*y*(4*(2*z))=y*(4*(i*(2*z))) by ring]
    exact Nat.le_mul_of_pos_left _ hy
  have h₃ := Nat.mul_le_mul_right (a z) ((by decide +kernel : 2^2378≤2^2676).trans (triple_mixed h.swap.prior h₂.le (by omega)).le)
  rw [←mul_assoc 4 2] at h₁
  exact (h₃.trans_lt h₁).not_ge (hcap)



theorem First.mixed_threshold (h : First p q z) (hp : 5≤p) (hq : p≤q) (hl : 13166≤q) :
    625000<z := by
  have hz := h.five_floor hp hq
  exact h.mixed_floor hp hq ((by decide : 1877990400≤13166*142643).trans
    (Nat.mul_le_mul hl hz))

theorem First.mixed_repeat (h : First p q q) (hp : 3005≤p) (hq : p≤q)
    (hu : q≤1250000) :
    q%4=3 := by
  have hz := h.five_floor (by omega) hq
  have ho := h.hq.eq_two_or_odd
  have he : q*q-1=(q-1)*(q+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have h₀ := h.mixed_excluded h.hq hp hq (by omega) (t:=4*(q+1)) (by omega) (by omega)
  have h₁ : ¬4∣q-1 := fun hh => h₀ (by rw [he];exact Nat.mul_dvd_mul_right hh _)
  omega

end A211384Track20
#print axioms A211384Track20.First.mixed_floor
#print axioms A211384Track20.First.mixed_threshold
#print axioms A211384Track20.First.mixed_repeat
