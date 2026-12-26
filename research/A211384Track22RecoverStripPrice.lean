import A211384Track22RecoverStripBlocks

/-!
# The cost of covering the primes by short multiplicative intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {B D J H E N K : ℕ} {P : Finset ℕ} {f : ℕ → ℝ}

theorem scale_height_bound (h : ScaleCap 3 r (2*w))
    (hw : 2 ≤ w) (ht : w ≤ 2^(K+1)) (hr : r ≤ 2^K) :
    Nat.log 2 (a w)+1 ≤ (K+2)*(K+1)+1 := by
  have hh := h 2 2 Nat.prime_two (by decide) (by decide) (by omega)
  rw [show Q 2 2=2 by decide] at hh
  have hc : BinaryCap r w := fun i hi he =>
    h 2 i Nat.prime_two (by decide) hi (by omega)
  have hl := Nat.log_mono_right (b:=2) hr
  rw [Nat.log_pow (by decide)] at hl
  exact Nat.add_le_add_right ((dilation_ceiling hc hh hw ht).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl _))) _

theorem ScaleCover.force (h : ScaleCover P f k D J H B) (hb : ScaleBudget E (2*N) w r)
    (hd : J*scaleLength k ≤ E) (hc : 0 < d) (hl : 100*(2*N) ≤ J*d) (hw : 2*N+d ≤ w)
    (hv : B ∣ 2*N) (hn : 4 ≤ N) (hk : 2*N ≤ 2^K) (hm : 12*K ≤ D)
    (hL : Nat.log 2 (a w)+1 ≤ l) :
    N < 2*K*(3+(d+D*J*(5*E)*r)*l) := by
  have he := h.misses hv
  have hp := Nat.mul_le_mul_right (#(scaleMiss P f J (2*N))) hm
  have ht := h.strip
  have hh' : ¬(2*N).Prime := fun hh =>
    (hh.eq_one_or_self_of_dvd 2 (Nat.dvd_mul_right ..)).elim (by omega) (by omega)
  have hh := scale_price hb (by omega : 0 < J) hd hc hl hw hh'
    (fun i hi => ⟨(h.slopes i hi).word,(h.slopes i hi).below⟩)
  rw [h.many] at hh
  have hu := (dilation_primes hn hk).trans_le (Nat.mul_le_mul_left _ (hh.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _)))
  rw [Nat.add_mul] at he
  rw [Nat.mul_assoc] at hp
  rw [Nat.add_assoc 3,Nat.mul_add,Nat.mul_add K] at hu
  rw [Nat.mul_assoc 2 K,Nat.mul_add K]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_height_bound
#print axioms A211384Rounding.LastFall.ScaleCover.force
