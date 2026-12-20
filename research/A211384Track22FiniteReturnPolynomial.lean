import A211384Track22FiniteReturnOdd
import A211384Track22FiniteReturnHeight

/-!
# An absolute polynomial cutoff for the strict predecessor comparison in any odd direction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_poly_cut (h : Peak p q z) (hp : 3≤p) (hz : 27≤z)
    (hb : 0<b) (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hq : p^2*z^10≤q) :
    Q p z*interior q z≥a (p*q) := by
  obtain ⟨m,k,hm,hp',hk,hj⟩ := h.return_height hp (by omega) hb hs hf
  let L := Nat.log 2 z
  let i := (3*L-1+m-1)/m
  have hi : 3*L-1≤m*i ∧ m*i≤3*L-1+m := by
    have h₀ := Nat.div_add_mod (3*L-1+m-1) m
    have h₁ := Nat.mod_lt (3*L-1+m-1) hm
    unfold i;omega
  have h₁ : p^(i+1)*z≤q := by
    have h₁ : p^i≤p*z^9 := by
      by_cases hh : i=0
      · rw [hh,Nat.pow_zero]
        exact Nat.mul_pos (by omega : 0<p) (Nat.pow_pos (by omega : 0<z))
      have h₂ : p^(i-1)≤z^9 := by
        apply Nat.le_trans (Nat.pow_le_pow_left hp' _)
        apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : z≠0)) _)
        rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
        apply Nat.pow_le_pow_right (by decide)
        unfold L at hi;omega
      rw [←Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hh : 1≤ i),Nat.pow_succ']
      exact Nat.mul_le_mul_left _ h₂
    apply Nat.le_trans _ hq
    rw [Nat.pow_succ',show 10=9+1 by decide,Nat.pow_succ z 9,Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))
      (Nat.le_of_eq (by ac_rfl))
  have ht := Nat.le_mul_of_pos_left z (Nat.pow_pos (by omega : 0<p) (n:=i+1))
  have hv := (h.step_resets (by omega) hb hs hf).2.2
  have hc : ¬IsPrime z := by
    intro ht'
    have := h.step_strict (by omega) hb hs hf
    have := prime_step ht' (by omega)
    have := positive (by omega : 0<z-1)
    omega
  have hk₁ := h.prime_low hc (.inl (by omega)) hv
  apply Nat.le_of_not_lt
  intro he
  have ha := (return_prime_cost (by omega : 1<p) h.pair.right (by omega) h.base
    (by omega) hk₁ he).2
  have hx' : Q z q≤Q p z^i := by
    have hl := q_pos (by omega : 0<z) (by omega : 0<q)
    have hk' : 0<k := by
      by_contra! hn
      have := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤z)
      rw [show k=0 by omega,Nat.zero_pow (by omega : 0<3*Nat.log 2 z-1)] at hj
      omega
    apply Nat.le_trans hj
    apply Nat.le_trans (Nat.pow_le_pow_right hk' hi.1)
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans hk h.loss.le) _
  have hh := Nat.mul_le_mul_left (Q p z) hx'
  rw [←Nat.pow_succ'] at hh
  have hw := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have hx := lt_index h.base (by omega : 0<p*q)
  rw [Nat.mul_comm z] at hx
  have hm := h.before.tri_repeat (by omega : 0<p) (odd_prime_not_even h.pair.left hp)
    h.base (by decide : 0<1) (m:=i+1) (by rw [Nat.one_mul];omega)
  rw [Nat.one_mul] at hm
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<z)))
    (Nat.le_trans hm (term_mono h₁))) (Nat.lt_of_lt_of_le ha hh)

theorem Peak.return_poly_strict (h : Peak p q z) (hp : 3≤p) (hz : 27≤z)
    (hb : 0<b) (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hq : p^2*z^10≤q) :
    Q p z<Q p (z-1) ∧ 2*Q p (q*z)<Q p (z-1) := by
  have hc := h.crossing (by omega)
  have he : Q p z=G p q z*deleted p q z := by rw [Nat.mul_comm,G,deleted,residual_mul]
  have hl := hc.strict_row hb hs hf (h.return_poly_cut hp hz hb hs hf hq) he
  refine ⟨Nat.lt_of_le_of_lt (by rw [he];exact Nat.mul_le_mul_right _ hc.joint_half) hl,?_⟩
  rw [←delete_quot hc.hp hc.hq (by omega),Nat.mul_comm (deleted ..),←Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (top_bound hc.hp hc.hq hc.hz hc.drop))) hl

end A211384Rounding
#print axioms A211384Rounding.Peak.return_poly_cut
#print axioms A211384Rounding.Peak.return_poly_strict
