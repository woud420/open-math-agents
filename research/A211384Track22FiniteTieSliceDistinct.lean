import A211384Track22FiniteTieSliceOrigin

/-!
# Distinct prime witnesses for the large greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

structure TieAssigned (p x b : Nat) (l : List Nat) (d i t : Nat) : Prop where
  pos : 0< i
  dvd : i∣d
  excludes : ∀ j∈l, j≠d → ¬i∣j
  prime : IsPrime t
  hit : t∣multiplier (p*i)
  active : ¬multiplier (p*i)∣b
  missing : ¬a (p*i)∣a x
  layer : t∣tieMargin (tieLayer p x b) l d

theorem TieLayers.assign (h : TieLayers p x b l) (hp : IsPrime p) (hx : 0<x) (hd : d∈l) :
    ∃ i t, TieAssigned p x b l d i t := by
  have hp' := hp.large
  have ht := Nat.pos_of_dvd_of_pos (h.deleted d hd).dvd hx
  obtain ⟨i,hi,hv,he,hn,hs⟩ := h.first (by omega) hx hd
  have hm : tieEntry p x b l d i∣multiplier (p*i) := by
    have ha := positive (Nat.mul_pos (by omega : 0<p) hi)
    rw [tieEntry,tieAt,←residual_cancel ha,Nat.mul_comm (a x)]
    apply tie_fund_charge hp hi
    · exact Nat.dvd_trans (divides (Nat.dvd_trans hv (h.deleted d hd).dvd)) (Nat.dvd_mul_left ..)
    intro j hj hl hu
    exact (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hj))).mp (hs j hj hl hu)
  have hu : ¬tieEntry p x b l d i∣b := by
    rw [tieEntry,residual_spec (tie_at_pos (by omega) hi)]
    rw [Nat.pow_succ',Nat.mul_assoc] at hn
    exact hn
  have ha := Nat.pos_of_dvd_of_pos hm (mul_pos_of_step (Nat.mul_pos (by omega) hi))
  have hh : 1<residual (tieEntry p x b l d i) b := by
    apply Nat.lt_of_le_of_ne (Nat.pos_of_dvd_of_pos (residual_dvd ..) ha)
    intro he
    have he' : residual (tieEntry p x b l d i) b∣1 := by rw [←he]
    exact hu (by simpa using (residual_spec ha).mp he')
  obtain ⟨t,ht',hh'⟩ := prime_factor hh
  refine ⟨i,t,hi,hv,he,ht',Nat.dvd_trans hh' (Nat.dvd_trans (residual_dvd ..) hm),
    fun hg=>hu (Nat.dvd_trans hm hg),?_,Nat.dvd_trans hh' (tie_entry_own (by omega) ht hi hv)⟩
  intro hc
  exact hn ((residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mpr
    (Nat.dvd_trans hc (Nat.dvd_mul_left ..)))

theorem TieAssigned.distinct (h : TieAssigned p x b l d i t)
    (h' : TieAssigned p x b l j u s) (hp : 0<p) (hd : d∈l) (hj : j∈l)
    (hx : 0<d) (hy : 0<j) (he : j≠d) : s≠t := by
  intro hs
  have hh := tie_margin_coprime (tieLayer p x b) hj hd he
    (tie_layer_pos hp hx) (tie_layer_pos hp hy)
  have hu := Nat.dvd_gcd h.layer (hs ▸ h'.layer)
  rw [hh.gcd_eq_one] at hu
  have := Nat.eq_one_of_dvd_one hu
  have := h.prime.large
  omega

end A211384Rounding
#print axioms A211384Rounding.TieLayers.assign
#print axioms A211384Rounding.TieAssigned.distinct
