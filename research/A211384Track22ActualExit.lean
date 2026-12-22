import A211384Track22ActualStretch
import A211384Track22FinitePowerSquareUpper

/-!
# A descent test at a composite index below the base of an exact square
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem interleave (hu : 1 < t) (ht : t < p) (hv : p+1 < 2*t) :
    (t-1)*p < t*(p-1) ∧ t*(p-1) < (t-1)*(p+1) ∧ (t-1)*(p+1) < t*p := by
  have h := Nat.le_mul_of_pos_left p (show 0 < t by omega)
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
  omega

theorem near_step (hp : p.Prime) (he : a (p^2) = a p^2)
    (hu : 1 < t) (ht : t+1 < p) (hv : p+1 < 2*t)
    (hd : d = a p-a (t-1)) (hj : j = a t-a (t-1))
    (h₀ : a ((t-1)*p) = a (t-1)*a p) (h₄ : a (t*p) ≤ a t*a p)
    (hl : j*d < a (t-1)) (hr : (d^2-1)*(j^2-1) < a (p+1)) :
    a t = a (t-1)+1 := by
  obtain ⟨hl₁,hl₂,hl₃⟩ := interleave hu (by omega : t < p) hv
  have h₁ := strict_index hl₁
  have h₂ := strict_index hl₂
  have h₃ := (strict_index hl₃).trans_le h₄
  have ha := divides (Nat.dvd_mul_left (p-1) t)
  have hb := divides (Nat.dvd_mul_left (p+1) (t-1))
  have hc := divides (Nat.dvd_mul_left (p+1) (p-1))
  rw [show (p-1)*(p+1) = p^2-1 by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,sq];omega] at hc
  have hv₁ := prime_step (prime_iff.mpr hp) (by omega)
  have hs := sq_step (g:=1) (R:=a p) hp.one_lt (by decide)
    (hp.one_lt.trans (above hp.one_lt)) (by rw [Nat.one_mul])
    (by rw [Nat.one_mul,hv₁,Nat.add_sub_cancel]) (by rw [Nat.one_mul,he])
  rw [Nat.one_mul] at hs
  rw [hs] at hc
  rw [show a (p-1)=a p-1 by omega] at ha
  have h₅ := gap (show t ≤ p by omega)
  have h₆ := gap (show t-1 ≤ t by omega)
  have h₇ : a t = a (t-1)+j := by omega
  rw [h₀] at h₁
  rw [Nat.mul_comm t (p-1),←quot (p-1) t] at h₁ h₂ ha
  rw [Nat.mul_comm (t-1) (p+1),←quot (p+1) (t-1)] at h₂ h₃ hb
  rw [Nat.mul_comm (Q (p-1) t),h₇] at h₁ h₂ ha
  rw [Nat.mul_comm (Q (p+1) (t-1))] at h₂ h₃ hb
  rw [h₇] at h₃
  have := inner_step (by omega : a (t-1)+d=a p) (positive (by omega)) hl (by omega)
    (by omega) h₁ h₂ h₃ ha hb hc hr
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.interleave
#print axioms A211384Rounding.LastFall.near_step
