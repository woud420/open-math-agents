import A211384Track22FiniteTieFreeEntry

/-!
# Fresh witnesses arise at earlier greedy steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieFree.assign (h : TieFree p x b c l) (hp : IsPrime p) (hx : 0<x) (hd : d∈l) :
    ∃ i t, TieAssigned p x b l d i t ∧ t∣residual (tieDiscount p x b i) c ∧
    t∣residual (multiplier (p*i)) b := by
  have hp' := hp.large
  have ht := Nat.pos_of_dvd_of_pos (h.deleted d hd).dvd hx
  obtain ⟨i,hi,hv,he,hn,hs⟩ := h.first (by omega) hx hd
  have hm : tieFreeEntry p x b c l d i∣multiplier (p*i) := by
    have ha := positive (Nat.mul_pos (by omega : 0<p) hi)
    rw [tieFreeEntry,tieAt,←residual_cancel ha,Nat.mul_comm (a x)]
    apply tie_fund_charge hp hi
    · exact Nat.dvd_trans (divides (Nat.dvd_trans hv (h.deleted d hd).dvd)) (Nat.dvd_mul_left ..)
    intro j hj hl hu
    exact (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hj))).mp (hs j hj hl hu)
  have hu : ¬tieFreeEntry p x b c l d i∣b := by
    rw [tieFreeEntry,residual_spec (tie_at_pos (by omega) hi)]
    rw [Nat.pow_succ',Nat.mul_assoc] at hn
    exact hn
  have ha := Nat.pos_of_dvd_of_pos hm (mul_pos_of_step (Nat.mul_pos (by omega) hi))
  have hh : 1<residual (tieFreeEntry p x b c l d i) b := by
    apply Nat.lt_of_le_of_ne (Nat.pos_of_dvd_of_pos (residual_dvd ..) ha)
    intro he
    have he' : residual (tieFreeEntry p x b c l d i) b∣1 := by rw [←he]
    exact hu (by simpa using (residual_spec ha).mp he')
  obtain ⟨t,ht',hh'⟩ := prime_factor hh
  refine ⟨i,t,⟨hi,hv,he,ht',Nat.dvd_trans hh' (Nat.dvd_trans (residual_dvd ..) hm),
    fun hg=>hu (Nat.dvd_trans hm hg),?_,Nat.dvd_trans hh' (tie_free_own (by omega) ht hi hv)⟩,
    Nat.dvd_trans hh' (tie_free_fresh (by omega) hi),?_⟩
  · intro hc
    exact hn ((residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mpr
      (Nat.dvd_trans hc (Nat.dvd_mul_left ..)))
  apply Nat.dvd_trans hh'
  apply (residual_spec ha).mpr
  exact Nat.dvd_trans hm ((residual_spec (mul_pos_of_step (Nat.mul_pos (by omega) hi))).mp
    (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.TieFree.assign
