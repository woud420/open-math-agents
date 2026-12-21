import A211384Track22FiniteCofaceTailMirror
import A211384Track22CofaceMirrorGain

/-!
# A coprime gain at every selected earlier prime square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def MirrorRise (p z r d v : Nat) :=
  let x := z/r
  let b := Nat.lcmUpto (tailGoal z)
  1<x ∧ tailWeight z r<v ∧ v∣spanRisePart p z r ∧
  v∣residual (lossDiv p p x) (d*b^3) ∧
  Q p x<Q p (p*x) ∧ Q p x≤lossDiv p p x*(Q p (p*x)-Q p x) ∧
  Nat.Coprime v (riseNum p p x) ∧ lossDiv p p x<riseNum p p x

theorem Peak.mirror_row {l e : Finset Nat} (h : Peak p p z)
    (hc : ¬Nat.Prime z) (hd : 0<d) (hl : l⊆tailFront p z)
    (ha : TailRows p p z (Nat.lcmUpto (tailGoal z)) d (tailWeight z) l e)
    (hr : r∈l) :
    MirrorRise p z r d (tailBlock p p z (Nat.lcmUpto (tailGoal z)) d l e r) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  obtain ⟨hv,hf,_,_⟩ := ha r hr
  have hw := Nat.lt_of_le_of_lt (tail_weight_pos (hl hr)) hv
  have ht := (Finset.mem_filter.mp (hl hr)).1
  have hi := joint_index ht
  have hh := ha.diagonal h.pair.left (Nat.zero_lt_of_lt h.base) (Nat.lcmUpto_pos _) hd hr hi
    (Nat.dvd_refl _)
  have hy := Nat.dvd_trans hh (residual_dvd ..)
  have hx : 1<z/r := by
    have hs := hi.1
    by_contra! ha'
    obtain ⟨ht',ht'',_⟩ := Nat.mem_primeFactors.mp ht
    have he := Nat.mul_div_cancel' ht''
    rw [show z/r=1 by omega,Nat.mul_one] at he
    exact hc (he ▸ ht')
  have he := h.before p p _ h.pair hx (Nat.mul_lt_mul_of_pos_left hi.2.1 (Nat.mul_pos hp hp))
  have hm := origin_rise_strict hp hi.1 he hw hy
  exact ⟨hx,hv,Nat.dvd_trans hf (Nat.gcd_dvd_right ..),hh,hm.1,hm.2,
    h.diagonal_gain hx hi.2.1 hw hy⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.mirror_row
