import A211384Track22LevelPeak
import A211384Track22DebtStep

/-!
# Detecting a smaller opposite multiplier from terms below the peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def PrevCharge (p q z b : Nat) :=
  ∀ r x, IsPrime r → r≠q → z=r*x → Q p z ∣ b*Q p (q*x)

theorem PrevCharge.payment (h : PrevCharge p q z b) (hp : 1<p)
    (hq : IsPrime q) (hz : 1<z) :
    requirement p q z ∣ b*multiplier (q*z) := by
  have hq' := hq.large
  have hy := lt_index hq' (by omega : 0<z)
  have hu := q_pos (by omega : 0<p) (by omega : 0<z)
  have he := need_flip hp hq' (by omega : 0<z)
  have hv := Nat.dvd_trans he (Nat.gcd_dvd_right ..)
  have ht : 0<requirement p q z := Nat.pos_of_dvd_of_pos
    (Nat.dvd_trans he (Nat.gcd_dvd_left ..)) hu
  rw [Nat.mul_comm b]
  apply (residual_spec ht).mp
  apply (multiplier_deletions (by omega : 1<q*z)).mpr
  intro r u hr hr'
  have hr₀ := hr.large
  apply (residual_spec ht).mpr
  rw [Nat.mul_comm (Q r u)]
  by_cases he' : q=r
  · subst r
    rw [←Nat.mul_left_cancel (by omega : 0<q) hr']
    exact Nat.dvd_mul_left_of_dvd hv _
  obtain ⟨x,hx⟩ := (hr.coprime_of_not_dvd (fun hd=>he'
    ((hq.factors _ hd).resolve_left (by omega)).symm)).dvd_of_dvd_mul_left
    (show r∣q*z from ⟨u,hr'⟩)
  have hx' := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  rw [hx,Nat.mul_left_comm] at hr'
  rw [←Nat.mul_left_cancel (by omega : 0<r) hr',need_eq hp (by omega) (by omega)]
  apply (residual_spec hu).mpr
  rw [Nat.mul_assoc,Nat.mul_comm (Q r (q*x))]
  have hl := pitch_cross (p:=p) (q:=q) hp (by omega) hr₀ hx'
  rw [←hx] at hl
  exact Nat.dvd_trans (h r x hr (by omega) hx) (Nat.mul_dvd_mul_left _ hl)

theorem Peak.level_price (h : Peak p q z) (hb : 0<b) (hc : PrevCharge p q z b) :
    multiplier (p*q*z)<b*multiplier (q*z) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have ht := need_bigger (by omega) (by omega) (by omega) h.loss
  exact Nat.lt_of_lt_of_le ht (Nat.le_of_dvd
    (Nat.mul_pos hb (mul_pos_of_step (Nat.mul_pos (by omega) (by omega))))
    (hc.payment hp h.pair.right hz))

end A211384Rounding
#print axioms A211384Rounding.PrevCharge.payment
#print axioms A211384Rounding.Peak.level_price
