import A211384Track22ActualExit

/-!
# A smaller counterexample detected using only terms up to p
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem short_upper (he : a (p^2)=a p^2) (hu : 1 < t) (ht : t < p)
    (hd : d = a p-a (t-1)) (hh : d^2 ≤ a (t-1)) :
    a (t*p) ≤ a t*a p := by
  have hv := term_mono (Nat.sub_le t 1)
  have hw := (Nat.pow_le_pow_left (show a p-a t ≤ d by omega) 2).trans (hh.trans hv)
  have hc := free_upper he ht (free_small (by omega) ht hw)
  rw [←quot t p]
  exact Nat.mul_le_mul_right _ hc

theorem near_earlier (hp : p.Prime) (he : a (p^2) = a p^2)
    (hu : 26 ≤ t) (ht : t+1 < p) (hv : p+1 < 2*t) (hc : ¬t.Prime)
    (hs : (a (t-1)).Coprime (a p))
    (hm : ((a p-a (t-1))*(a t-a (t-1)))^2 ≤ a (t-1)) :
    Earlier (p^2) := by
  let d := a p-a (t-1)
  let j := a t-a (t-1)
  have h₁ := gap (show t-1 ≤ t by omega)
  have h₂ := gap (show t ≤ p by omega)
  have h₃ : 1 < d := by unfold d;omega
  have hj : 0 < j := by unfold j;omega
  have h₄ := Nat.le_mul_of_pos_right d hj
  have h₅ := (Nat.pow_le_pow_left h₄ 2).trans hm
  have h₆ : d*j < a (t-1) := by
    apply lt_of_lt_of_le _ hm
    change d*j < (d*j)^2
    rw [sq]
    exact lt_index (by omega) (by omega)
  have h₇ := free_exact he (show t-1 < p by omega) (by omega) hs
    (by unfold d j at h₄ h₆;omega)
  have h₈ := short_upper he (by omega : 1 < t) (by omega) rfl h₅
  have h₉ : (d^2-1)*(j^2-1) < a (p+1) := by
    change (d*j)^2 ≤ a (t-1) at hm
    rw [mul_pow] at hm
    exact (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)).trans_lt
      (hm.trans_lt (strict_index (by omega)))
  rw [Nat.mul_comm d j] at h₆
  have hf := near_step hp he (by omega : 1 < t) ht hv rfl rfl h₇ h₈ h₆ h₉
  have hx : p < p^2 := by rw [sq];exact lt_index hp.one_lt hp.pos
  exact ⟨t,by omega,by omega,hc,by omega,by omega,by simpa only [a_eq] using hf⟩

theorem near_modulus (hp : p.Prime) (he : a (p^2)=a p^2)
    (hu : 26 ≤ t) (ht : t+1 < p) (hv : p+1 < 2*t) (hc : ¬t.Prime)
    (hs : (a (t-1)).Coprime (a p))
    (hm : ((a p-a (t-1))*modulus t)^2 ≤ a (t-1)) :
    Earlier (p^2) := by
  have ht' := step_le (by omega : 3 ≤ t)
  apply near_earlier hp he hu ht hv hc hs
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (show a t-a (t-1) ≤ modulus t by omega)) 2).trans hm

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.short_upper
#print axioms A211384Rounding.LastFall.near_earlier
#print axioms A211384Rounding.LastFall.near_modulus
