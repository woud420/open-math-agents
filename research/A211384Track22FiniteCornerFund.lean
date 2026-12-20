import A211384Track22OriginCorner
import A211384Track22FiniteTieFundStep

/-!
# Covering an entire modulus after earlier pairs have been paid for
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerBase (p q z : Nat) := a z*modulus (p*q*z)

def CornerIndex (z i : Nat) := 0< i ∧ i<z ∧ i∣z

def CornerCovered (p q z i j b : Nat) :=
  a (p*i)*a (q*j) ∣ b*cornerBase p q z

theorem corner_base_swap (p q z : Nat) : cornerBase p q z=cornerBase q p z := by
  rw [cornerBase,cornerBase,Nat.mul_comm p]

theorem CornerCovered.swap (h : CornerCovered p q z i j b) :
    CornerCovered q p z j i b := by
  rwa [CornerCovered,corner_base_swap,Nat.mul_comm (a (q*j))]

theorem CornerIndex.down (h : CornerIndex z i) (hu : 0<u) (hl : u< i) (hd : u∣i) :
    CornerIndex z u :=
  ⟨hu,Nat.lt_trans hl h.2.1,Nat.dvd_trans hd h.2.2⟩

theorem corner_product_mod (hr : IsPrime r) (hi : 0< i) (hv : 0<v)
    (ha : a i*v∣b)
    (hb : ∀ j, 0<j → j< i → j∣i → a (r*j)*v∣b) :
    modulus (r*i)*v∣b := by
  obtain ⟨c,hc⟩ := Nat.dvd_trans (Nat.dvd_mul_left v (a i)) ha
  rw [hc,Nat.mul_comm v]
  apply Nat.mul_dvd_mul_right
  apply tie_fund_mod hr hi
  · apply Nat.dvd_of_mul_dvd_mul_right hv
    rwa [hc,Nat.mul_comm v] at ha
  intro j hj hl hd
  apply Nat.dvd_of_mul_dvd_mul_right hv
  rw [Nat.mul_comm c,←hc]
  exact hb _ hj hl hd

theorem corner_step_left (hp : IsPrime p) (hq : 1<q) (hz : 0<z)
    (hi : 0< i) (hd : i∣z) (hj : 0<j) (he : j∣z)
    (hb : ∀ u, 0<u → u< i → u∣i → CornerCovered p q z u j b) :
    modulus (p*i)*a (q*j)∣b*cornerBase p q z := by
  have hp' := hp.large
  refine corner_product_mod hp hi (positive (Nat.mul_pos (by omega) hj)) ?_ hb
  have ht := in_modulus hp' (Nat.mul_pos (by omega : 0<q) hz)
  rw [←Nat.mul_assoc p] at ht
  exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul (divides hd)
    (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ he)) ht)) _

end A211384Rounding
#print axioms A211384Rounding.corner_base_swap
#print axioms A211384Rounding.CornerCovered.swap
#print axioms A211384Rounding.CornerIndex.down
#print axioms A211384Rounding.corner_product_mod
#print axioms A211384Rounding.corner_step_left
