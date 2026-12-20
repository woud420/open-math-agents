import A211384Track22FiniteFourthSource
import A211384Track22FiniteRungSize

/-!
# Repeated powers after filtering the early prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.root_packet (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 0<k) (hb : RungEarly p z k b) (hb' : 0<b)
    (hu : a (z-1)^u<c*Q p z) (hw : 1≤u*k) (hm : (c*b)^k≤a (Nat.sqrt z)^(u*k-1)) :
    RungPack z p k (u*k) := by
  have ht' := Nat.sub_add_cancel hw
  have hh' : (c*b)^k*a (z-1)^(u*k-1+1)≤a (z-1)^(u*k)*a (Nat.sqrt z)^(u*k-1) := by
    rw [ht',Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hm
  let m := u*k-1
  change (c*b)^k*a (z-1)^(m+1)≤a (z-1)^(u*k)*a (Nat.sqrt z)^m at hh'
  suffices h₀ : RungPack z p k (m+1) by rwa [show m+1=u*k from ht'] at h₀
  by_contra! he
  have hv := h.high_slot (by omega) hs hf hh
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hl := h.before.rung_rest_roots h.pair.left hz hn hv.2.1 hp hk he
  have ht := Nat.le_of_dvd (Nat.mul_pos hb' (Finset.prod_pos
    (fun _ hr=>q_pos (by omega : 0<p) (tie_mass_div (Finset.mem_filter.mp hr).1).1)))
    (rung_rest_quot h.pair.left (by omega) ha hb)
  have hd := Nat.pow_lt_pow_left (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ ht))
    (by omega : k≠0)
  rw [←Nat.pow_mul,←Nat.mul_assoc,Nat.mul_pow] at hd
  have hr : 0<a (Nat.sqrt z)^m := pow_pos (positive (Nat.sqrt_pos.mpr (by omega))) _
  have hs' := Nat.mul_lt_mul_of_pos_right hd hr
  rw [Nat.mul_assoc] at hs'
  exact Nat.not_lt_of_ge hh' (Nat.lt_of_lt_of_le hs' (Nat.mul_le_mul_left _ hl))


theorem Peak.root_free (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) : a (z-1)<Q p z := by
  have hx := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1,Nat.pow_two] at hx
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hx (le_trans
    (h.interp_half (by omega) hp) (Nat.mul_le_mul h.loss.le
      (term_mono (show (z+1)/2≤z-1 by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Peak.root_packet
#print axioms A211384Rounding.Peak.root_free
