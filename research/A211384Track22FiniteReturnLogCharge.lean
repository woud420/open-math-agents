import A211384Track22FiniteReturnLogPrice
import A211384Track22FiniteSquareSeventh

/-!
# The sixth power cutoff with two extra factors of slack
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_log_growth (h : Peak 2 q z) (hz : 26≤z)
    (hq : z^(k+1)≤q) (hd : 1<d) (hl : d≤z) (ht : 0<k) :
    Q 2 d^(k*Nat.log 2 z-1)≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by omega : 1<k+1)) hq
  have hm := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤z)
  have hi := Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.pow_log_le_self 2 (by omega : z≠0)) k) hl
  have hv := Nat.mul_pos ht hm
  rw [←Nat.pow_mul,Nat.mul_comm (Nat.log 2 z),←Nat.pow_succ] at hi
  have ht' : 2^(k*Nat.log 2 z-1)*((1+1)*d)≤q+d := by
    rw [←Nat.mul_assoc,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hv]
    exact Nat.le_trans hi (Nat.le_trans hq (Nat.le_add_right ..))
  have hy := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have he := h.before.repeat_odd hd (by decide : 0<1) (by decide) ht' (by omega)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega))) he

theorem Peak.return_log_max (h : Peak 2 q z) (hz : 26≤z)
    (hb : 0<b) (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hd : 1<d) (hl : d≤z) :
    ∃ i, 1< i ∧ i≤z ∧ Q 2 d≤Q 2 i ∧ Q 2 z≤Q 2 i ∧
      37≤Q 2 i ∧ 2*packCeiling z<Q 2 i^2 := by
  have hi : ∃ i, 1 < i ∧ i≤z ∧ Q 2 d≤Q 2 i ∧ Q 2 z≤Q 2 i ∧ Q 2 (z-1)≤Q 2 i := by
    rcases Nat.le_total (Q 2 d) (Q 2 z) with he|he
    · rcases Nat.le_total (Q 2 z) (Q 2 (z-1)) with ht|ht
      · exact ⟨z-1,by omega,by omega,by omega,by omega,by omega⟩
      exact ⟨z,by omega,by omega,by omega,by omega,by omega⟩
    rcases Nat.le_total (Q 2 d) (Q 2 (z-1)) with ht|ht
    · exact ⟨z-1,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨d,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨i,hi,hj,ht,hu,hv⟩ := hi
  have ha := Nat.mul_le_mul_right (a (z-1)) hv
  rw [quot] at ha
  have he := pack_ceiling_price hz (by decide : 0<1) (by
    rw [Nat.one_mul];exact Nat.le_trans (term_mono (by omega)) ha : 1*a z≤Q 2 i*a (z-1))
  have hh := Nat.mul_le_mul_right (Q 2 i) hu
  rw [←Nat.pow_two] at hh
  exact ⟨i,hi,hj,ht,hu,Nat.le_trans (h.pack_base hz hb hs hf).2 hu,by omega⟩

theorem Peak.return_log_sixth (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^6≤q) (hd : 1<d) (hl : d≤z) :
    Q 2 d^3*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<6)) hq
  obtain ⟨i,hi,hj,ht,_,hp,hh⟩ := h.return_log_max hz hb hs hf hd hl
  obtain ⟨m,hm,hw⟩ := h.return_log_price hz hb hs hf hr
  have hk := h.return_log_growth hz (k:=5) hq hi hj (by decide)
  have hv := Nat.pow_le_pow_left (by omega : packCeiling z≤Q 2 i^2) m
  rw [←Nat.pow_mul] at hv
  have hy := Nat.mul_le_mul (Nat.pow_le_pow_left ht 3) (Nat.le_trans hw hv)
  rw [←Nat.pow_add] at hy
  exact Nat.le_trans hy (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<Q 2 i)
    (by omega : 3+2*m≤5*Nat.log 2 z-1)) hk)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_log_growth
#print axioms A211384Rounding.Peak.return_log_max
#print axioms A211384Rounding.Peak.return_log_sixth
