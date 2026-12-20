import A211384Track22FiniteReturnCeiling
import A211384Track22InterpPackPredecessor
import A211384Track22TriShift

/-!
# A polynomial cutoff in q for every fixed odd direction p
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_prime_cost (hp₀ : 1<p) (hq : IsPrime q) (hl : 3≤q) (hz : 1<z) (ht : z≤q)
    (hd : Q p q<u) (hw : u*interior q z<a (p*q)) :
    a q<u*Q z (q-1) ∧ a q<u*Q z q := by
  have hp := positive (by omega : 0<q)
  have he := prime_step hq hl
  have hh : q*(z-1)≤z*(q-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_comm q z]
    omega
  have hi : z*(q-1)≤q*z-1 := by
    have := Nat.le_mul_of_pos_right z (by omega : 0<q)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm q z]
    omega
  have hm : Q (z-1) q<Q z (q-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a q)
    have hh' := term_mono hh
    have := q_pos (by omega : 0<z) (by omega : 0<q-1)
    rw [quot,Nat.mul_comm (z-1),he,Nat.mul_succ,quot]
    omega
  have ha : a q<u*Q z (q-1) := by
    have hn := Nat.mul_le_mul_right (a q) (show Q (z-1) q+1≤Q z (q-1) from hm)
    rw [Nat.succ_mul,quot,Nat.mul_comm (z-1)] at hn
    have hh' : Q z (q-1)*a q=a (z*(q-1))+Q z (q-1) := by
      rw [he,Nat.mul_succ,quot]
    have hk := term_mono hi
    have hc : a q≤ interior q z+Q z (q-1) := by
      rw [interior]
      omega
    have hu := Nat.mul_le_mul_left u hc
    rw [Nat.mul_add] at hu
    have hv := Nat.mul_le_mul_right (a q) (show Q p q+1≤u from hd)
    rw [Nat.succ_mul,quot] at hv
    omega
  refine ⟨ha,?_⟩
  by_cases hb : Q z (q-1)≤a q
  · exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _
      (unit_carry (by omega) (by omega) he hb (Nat.le_refl _)))
  have hk := unit_carry (by omega) (by omega) he (Nat.le_refl _) (by omega : a q≤Q z (q-1))
  have := q_pos (by omega : 0<p) (by omega : 0<q)
  exact Nat.lt_of_le_of_lt hk (lt_index (by omega) (by omega))


theorem Peak.return_odd_cut (h : Peak p q z) (hp : 3≤p) (hz : 27≤z)
    (hb : 0<b) (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hq : p^(3*Nat.log 2 z)*z≤q) :
    Q p z*interior q z≥a (p*q) := by
  have ht := Nat.le_mul_of_pos_left z (Nat.pow_pos (by omega : 0<p) (n:=3*Nat.log 2 z))
  have hv := (h.step_resets (by omega) hb hs hf).2.2
  have hc : ¬IsPrime z := by
    intro ht'
    have := h.step_strict (by omega) hb hs hf
    have := prime_step ht' (by omega)
    have := positive (by omega : 0<z-1)
    omega
  have hk := h.prime_low hc (.inl (by omega)) hv
  apply Nat.le_of_not_lt
  intro he
  have ha := (return_prime_cost (by omega : 1<p) h.pair.right (by omega) h.base
    (by omega) hk he).2
  have hj := h.return_ceiling hp (by omega) hb hs hf
  have hh := Nat.mul_le_mul_left (Q p z) (Nat.le_trans hj (Nat.pow_le_pow_left h.loss.le _))
  have hi := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤z)
  rw [←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤3*Nat.log 2 z)] at hh
  have hw := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have hx := lt_index h.base (by omega : 0<p*q)
  rw [Nat.mul_comm z] at hx
  have hm := h.before.tri_repeat (by omega : 0<p) (odd_prime_not_even h.pair.left hp)
    h.base (by decide : 0<1) (m:=3*Nat.log 2 z) (by rw [Nat.one_mul];omega)
  rw [Nat.one_mul] at hm
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<z)))
    (Nat.le_trans hm (term_mono hq))) (Nat.lt_of_lt_of_le ha hh)

theorem Peak.return_odd_strict (h : Peak p q z) (hp : 3≤p) (hz : 27≤z)
    (hb : 0<b) (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hq : p^(3*Nat.log 2 z)*z≤q) :
    Q p z<Q p (z-1) ∧ 2*Q p (q*z)<Q p (z-1) := by
  have hc := h.crossing (by omega)
  have he : Q p z=G p q z*deleted p q z := by rw [Nat.mul_comm,G,deleted,residual_mul]
  have hl := hc.strict_row hb hs hf (h.return_odd_cut hp hz hb hs hf hq) he
  refine ⟨Nat.lt_of_le_of_lt (by rw [he];exact Nat.mul_le_mul_right _ hc.joint_half) hl,?_⟩
  rw [←delete_quot hc.hp hc.hq (by omega),Nat.mul_comm (deleted ..),←Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (top_bound hc.hp hc.hq hc.hz hc.drop))) hl

end A211384Rounding
#print axioms A211384Rounding.return_prime_cost
#print axioms A211384Rounding.Peak.return_odd_cut
#print axioms A211384Rounding.Peak.return_odd_strict
