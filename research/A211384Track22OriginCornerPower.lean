import A211384Track22OriginCornerCancel
import A211384Track22Smooth

/-!
# Extracting a single prime power beyond any given common multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_factor (hu : 0<u) (hv : 0<v) (hh : ¬u∣v) :
    ∃ t k, IsPrime t ∧ 0<k ∧ t^k∣u ∧ ¬t^k∣v := by
  have ht : 1<residual u v := by
    apply Nat.lt_of_not_ge
    intro he
    have hl := Nat.pos_of_dvd_of_pos (residual_dvd u v) hu
    apply hh
    have hd := (residual_spec (v:=v) hu).mp (Nat.dvd_refl _)
    rwa [show residual u v=1 by omega,Nat.one_mul] at hd
  obtain ⟨t,ht,hd⟩ := prime_factor ht
  obtain ⟨k,y,he,hn⟩ := strip_power hv ht
  have hk : t^k∣v := ⟨y,he⟩
  refine ⟨t,k+1,ht,by omega,?_,?_⟩
  · obtain ⟨m,x,hx,hm⟩ := strip_power hu ht
    by_cases hc : k<m
    · rw [hx]
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ hc) (Nat.dvd_mul_right ..)
    apply False.elim
    apply hm
    apply Nat.dvd_trans hd
    apply (residual_spec hu).mpr
    rw [hx,Nat.mul_comm x]
    exact Nat.mul_dvd_mul_right (Nat.dvd_trans (Nat.pow_dvd_pow t (by omega)) hk) _
  intro hc
  rw [he,Nat.pow_succ] at hc
  exact hn (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hc)

end A211384Rounding
#print axioms A211384Rounding.corner_factor
