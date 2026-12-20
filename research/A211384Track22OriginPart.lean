import A211384Track22OriginFit
import A211384Track22Smooth
import A211384Track22Attain

/-!
# The part of a prime power supplied by the last multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_only_power (hx : 0<x) (ht : IsPrime t)
    (hh : ∀ r, IsPrime r → r∣x → r=t) : ∃ k, x=t^k := by
  obtain ⟨k,y,he,hy⟩ := strip_power hx ht
  have hv := Nat.pos_of_mul_pos_left (by omega : 0<t^k*y)
  by_cases h₁ : 1<y
  · obtain ⟨r,hr,hd⟩ := prime_factor h₁
    have h₂ := hh r hr (by rw [he];exact Nat.dvd_mul_left_of_dvd hd _)
    exact False.elim (hy (h₂ ▸ hd))
  exact ⟨k,by rwa [show y=1 by omega,Nat.mul_one] at he⟩

theorem share_pitch_power (hp : IsPrime p) (hi : 0< i)
    (ht : IsPrime t) (hk : t^(k+1)∣K p i) :
    ∃ r d, IsPrime r ∧ r≠p ∧ i=r*d ∧ t^(k+1)∣Q p d := by
  obtain ⟨c,hc⟩ := hk
  have hv := Nat.pos_of_mul_pos_left (by rw [←hc];exact pitch_pos hp.large hi : 0<t^(k+1)*c)
  have ht' := ht.large
  have hh : ¬K p i∣t^k*c := by
    intro hd
    have hl := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by omega : 0<t)) hv) hd
    have := lt_index ht' (Nat.pow_pos (by omega : 0<t) : 0<t^k)
    rw [hc,Nat.pow_succ'] at hl
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right this hv) hl
  obtain ⟨r,d,hr,hn,he,hd⟩ := factor_missing hp hi hh
  have hf : residual (Q p d) (Q r d)∣t^(k+1)*c := by
    rw [←hc,he]
    exact residual_into_pitch hp.large hr.large (Nat.pos_of_mul_pos_left (by omega : 0<r*d))
  have hu := Nat.pos_of_dvd_of_pos hf (Nat.mul_pos (Nat.pow_pos (by omega : 0<t)) hv)
  have hg := prime_power_split ht ((residual_spec hu).mpr hf)
    (fun h=>hd ((residual_spec hu).mp h))
  refine ⟨r,d,hr,hn,he,?_⟩
  rw [←hg]
  exact Nat.dvd_trans (residual_dvd ..) (residual_dvd ..)

theorem share_multiplier_part (hi : 0< i) (hx : 0<x) (hh : x∣Q 2 i)
    (ht : IsPrime t) (hu : ∀ r, IsPrime r → r∣x → r=t) :
    let g := Nat.gcd x (multiplier (2*i))
    x=g ∨ ∃ p d, IsPrime p ∧ p≠2 ∧ i=p*d ∧ x∣Q 2 d*g := by
  have hm : Q 2 i=K 2 i*multiplier (2*i) := by
    apply Nat.eq_of_mul_eq_mul_right (positive hi)
    rw [quot,Nat.mul_comm (K ..),Nat.mul_assoc,pitch (by decide) hi,multiplier_eq (by omega)]
  rw [hm] at hh
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd x (multiplier (2*i))) hx
  obtain ⟨k,hk⟩ := share_only_power hv ht (fun _ hr hd=>hu _ hr (Nat.dvd_trans hd (residual_dvd ..)))
  have he := residual_mul x (multiplier (2*i))
  have hf := (residual_spec hx).mpr hh
  rw [hk] at hf he
  cases k with
  | zero => simp at he;exact Or.inl he.symm
  | succ k =>
    obtain ⟨p,d,hp,hp',hd,hj⟩ := share_pitch_power twoPrime hi ht hf
    exact Or.inr ⟨p,d,hp,hp',hd,Nat.dvd_trans (show x∣t^(k+1)*Nat.gcd x (multiplier (2*i)) by rw [he];exact Nat.dvd_refl _)
      (Nat.mul_dvd_mul_right hj _)⟩

end A211384Rounding
#print axioms A211384Rounding.share_only_power
#print axioms A211384Rounding.share_pitch_power
#print axioms A211384Rounding.share_multiplier_part
