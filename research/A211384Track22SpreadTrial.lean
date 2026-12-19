import A211384Track22MixedFloor
import A211384Track22FourBoundMixedTotal

/-!
# A large near pair forces a residue at the larger center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure SpreadTrial (n b y w p : Nat) extends OddBand n b y where
  large : 100≤w
  one : y%3=1
  spread : DivSpread y
  sparse : ∀ x z, w≤x → x+4≤z → z≤2*x → 2*z<n → Q 2 x≤b → Q 2 z≤b → False
  back : ∀ d, d∣y → w≤d → d<y → d%3=1 → Q 2 (d-1)≤b
  least : ∀ r, Factor y r → 17≤r
  cofactor : ∀ r z, IsPrime r → y=r*z → 24*w*w*p≤z

theorem SpreadTrial.third {P : Nat} (h : SpreadTrial n b y w P) (hd : d∣y) (hl : w≤d)
    (hi : d<y) (he : d%3=1) : Q 2 ((d-1)/3)≤b := by
  have := h.large
  have := h.low.2.1
  exact h.before.low_div (by omega) (by decide) (by omega) (by omega) (h.back d hd hl hi he)

theorem SpreadTrial.unit {P : Nat} (h : SpreadTrial n b y w P) (hd : d∣y) : d%3=1 ∨ d%3=2 := by
  have := h.one
  have hh : ¬3∣d := fun he => by have := Nat.dvd_trans he hd; omega
  omega

theorem SpreadTrial.block {P : Nat} (h : SpreadTrial n b y w P)
    (hd : x∣y) (he : z∣y) (hi : z<y) (hx : 2*w≤x) (hl : x+4≤z)
    (ha : z+14≤3*x ∨ 3*x+14≤z) (hz : z≤6*x) : z%3=2 := by
  have ht := h.large
  have hm := h.spread x z hd he (by omega) hl
  rcases h.unit he with hu|hu
  · have hf := h.third he (by omega) hi hu
    have hn := h.low.2.1
    have hh := (h.part hd (by omega)).2.2
    exfalso
    rcases ha with ha|ha
    · exact h.sparse _ _ (by omega) (by omega) (by omega) (by omega) hf hh
    exact h.sparse _ _ (by omega) (by omega) (by omega) (by omega) hh hf
  exact hu

theorem SpreadTrial.multiple {P : Nat} (h : SpreadTrial n b y w P)
    (hd : k*p∣y) (he : k*q∣y) (hi : k*q<y) (hx : 2*w≤k*p)
    (hk : 14≤k) (hl : p<q) (ha : q≤6*p) : (k*q)%3=2 := by
  have h₁ := Nat.mul_le_mul_left k (show p+1≤q from hl)
  have h₂ := Nat.mul_le_mul_left k ha
  rw [Nat.mul_add,Nat.mul_one] at h₁
  rw [Nat.mul_left_comm] at h₂
  apply h.block hd he hi hx (by omega) _ h₂
  have hc : q≠3*p := by
    intro hv
    have := h.unit he
    have hd' : 3∣k*q := by rw [hv,Nat.mul_left_comm];exact Nat.dvd_mul_right ..
    omega
  by_cases hh : q≤3*p
  · have := Nat.mul_le_mul_left k (show q+1≤3*p by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 3] at this
    omega
  have := Nat.mul_le_mul_left k (show 3*p+1≤q by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 3] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.SpreadTrial.third
#print axioms A211384Rounding.SpreadTrial.unit
#print axioms A211384Rounding.SpreadTrial.block
#print axioms A211384Rounding.SpreadTrial.multiple
