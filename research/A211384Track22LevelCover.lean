import A211384Track22LevelAll

/-!
# An earlier denominator test with no top multiplier in the hypotheses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def RowRoom (p q z b : Nat) :=
  b*(Q (q-1) (p*z)+1)≤(b-1)*Q q z

theorem Peak.row_room (h : Peak p q z) (hb : 0<b)
    (hd : lossDiv p q z∣b) : RowRoom p q z b := by
  have hq := h.pair.right.large
  have ht := h.row_all hb hd (by omega : 0<q-1) (by omega)
  rwa [show q-(q-1)=1 by omega] at ht

theorem Peak.row_cover (h : Peak p q z) (hb : 0<b) (hc : PrevCharge p q z b)
    (he : a (q*z)=modulus (q*z)) : RowRoom p q z b := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hz := h.base
  have hh := hc.payment hp h.pair.right hz
  rw [show multiplier (q*z)=1 by rw [multiplier,he,Nat.div_self (modulus_pos _)],
    Nat.mul_one] at hh
  apply h.row_room hb
  rw [need_greedy (by omega) (by omega) (by omega)]
  exact Nat.dvd_trans (residual_dvd ..) hh

theorem Peak.row_escape (h : Peak p q z) (hc : ¬IsPrime z)
    (ho : p≠2 ∨ ¬2∣z) (hb : 0<b) (hr : ¬RowRoom p q z b)
    (he : a (q*z)=modulus (q*z)) :
    ∃ r x, IsPrime r ∧ r≠q ∧ z=r*x ∧ 1<x ∧
      Q p x≤Q p (q*x) ∧ Q p (q*x)<Q p z ∧ ¬residual (Q p z) (Q p (q*x))∣b := by
  apply Classical.byContradiction
  intro hn
  apply hr (h.row_cover hb ?_ he)
  intro r x ht hi hx
  subst z
  have hx' := prime_complement ht hc h.base
  have ho' : p≠2 ∨ r≠2 := ho.imp_right (fun hf hh=>hf (by rw [hh];exact Nat.dvd_mul_right ..))
  have hh := h.chain ht ho' hx'
  have hp := h.pair.left.large
  have hz := h.base
  by_cases hv : Q p (q*x)=Q p (r*x)
  · rw [hv];exact Nat.dvd_mul_left ..
  apply (residual_spec (q_pos (by omega : 0<p) (by omega : 0<r*x))).mp
  exact Classical.byContradiction fun hh' => hn ⟨r,x,ht,hi,rfl,hx',hh.1,by omega,hh'⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.row_room
#print axioms A211384Rounding.Peak.row_cover
#print axioms A211384Rounding.Peak.row_escape
