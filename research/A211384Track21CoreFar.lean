import A211384Track21InteriorDyadic
import A211384Track21Range2
import A211384Track21Scale

/-!
# Bounds for the binary part of a forced loss
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem strict_two_large (hz : 8645≤z) (hf : 3*z≤y) (hu : y≤5000000) :
    mult 2 z< mult 2 y := by
  by_cases hl : 5000000≤2*y
  · exact range_2 (by omega) hf hl hu
  exact strict_row_2 hz hf (by omega)

theorem stripped_scale (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=u*d) (ho : ¬2∣u) (hf : ∀ r, r.Prime → r∣u → r∣l+1)
    (hs : 3≤ s) (hm : (2∣l ∧ s∣l+1) ∨ (2∣l+1 ∧ s∣l)) :
    5000000< s*d ∧ mult 2 (s*d)=mult 2 (q-p) := by
  obtain ⟨hd,_,f,hh,_⟩ := reduced_width h he ht ho hf
  have hv := f.binary he hm
  refine ⟨?_,hv.trans (hh 2 (by omega))⟩
  by_contra! hl
  exact (strict_two_large (by omega : 8645≤d) (Nat.mul_le_mul_right d hs) hl).ne hv.symm

theorem binary_core_far (he : ¬Decrease n) (hd : 8645≤d) (hy : 0<y) (hc : 4∣y)
    (hb : 2*y*d<n) (hf : mult 2 (y*d)< mult 2 d) :
    ∃ i u : ℕ, 2≤ i ∧ ¬2∣u ∧ y=2^i*u ∧ 5000000<2^i*d ∧
      mult 2 (2^i*d)< mult 2 d := by
  obtain ⟨i,u,hu,hw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy.ne' 2 Nat.prime_two.ne_one
  have h₀ := Nat.pos_of_mul_pos_left (by rwa [←hw] : 0<2^i*u)
  have h₁ := mono_product he (by decide : 0<2)
    ((show 1<d by omega).trans_le (Nat.le_mul_of_pos_left d (by positivity : 0<2^i))) h₀ (.inr hu)
    (by rw [hw] at hb; convert hb using 1; ring)
  rw [mul_left_comm u,←mul_assoc (2^i),←hw] at h₁
  have hi : 2≤ i := by
    by_contra! hh
    interval_cases i <;> norm_num at hw <;> omega
  have hl : 3≤2^i := le_trans (show 3≤2^2 by decide) (Nat.pow_le_pow_right (by decide) hi)
  refine ⟨i,u,hi,hu,hw,?_,h₁.trans_lt hf⟩
  by_contra! hh
  exact (strict_two_large hd (Nat.mul_le_mul_right d hl) hh).not_ge (h₁.trans_lt hf).le

theorem interior_core_far (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l+1) (ht : q-p=(l+1)*d) :
    ∃ i u : ℕ, 2≤ i ∧ ¬2∣u ∧ (l=2^i*u ∨ l+2=2^i*u) ∧
      5000000<2^i*d ∧ mult 2 (2^i*d)< mult 2 d := by
  obtain ⟨hd,_,g,_⟩ := reduced_width h he ht ho (fun _ _ hu => hu)
  obtain ⟨y,hy,hc,hf,_⟩ := interior_dyadic h he ho ht
  have hl := g.height
  have f := width_start h he
  rw [ht] at f
  have hb : 2*y*d<n := by
    have hm : 2*y≤ l*((l+1)*(l+1)) := by
      have ha : y≤(l+1)*(l+1) := by nlinarith [show y≤ l+2 by omega]
      exact Nat.mul_le_mul hl ha
    apply (Nat.mul_le_mul_right d hm).trans_lt
    simpa only [mul_assoc] using f.top
  obtain ⟨i,u,hi,hu,ht',hh⟩ := binary_core_far he (by omega) (by omega) hc hb hf
  exact ⟨i,u,hi,hu,by omega,hh⟩

end A211384Track20
#print axioms A211384Track20.strict_two_large
#print axioms A211384Track20.stripped_scale
#print axioms A211384Track20.binary_core_far
#print axioms A211384Track20.interior_core_far
