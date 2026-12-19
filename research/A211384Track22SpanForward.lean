import A211384Track22SpanRange
import A211384Track22OffsetLLift
import A211384Track22OffsetK

/-!
# Comparing the next base by a rectangle strictly below the top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def FitsBelow (p q z t : Nat) :=
  ∃ u v, 0<u ∧ 0<v ∧ (¬2∣u ∨ ¬2∣v) ∧ p*z≤u*t ∧ q*z≤v*t ∧ u*(v*t)<p*q*z

theorem fits_next (hz : 1<z) (hp : 6*(z+1)≤p) (hq : 2*(z+1)≤q) :
    FitsBelow p q z (z+1) := by
  have hu := Nat.mul_pos (by omega : 0<p) (by omega : 0<z)
  have hv := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  obtain ⟨u,hu',ho,ha,hb⟩ := offset_odd_ceil hu (by omega : 0<z+1)
  obtain ⟨v,hv',hc,hd⟩ := ceil_mul (by omega : 0<z+1) hv
  refine ⟨u,v,hu',hv',.inl ho,ha,hc,?_⟩
  have h₁ : 3*(u*(z+1))≤p*(3*z+1) := by
    rw [Nat.mul_add p,Nat.mul_one,Nat.mul_left_comm p 3]
    omega
  have h₂ : 2*(v*(z+1))≤q*(2*z+1) := by
    rw [Nat.mul_add q,Nat.mul_one,Nat.mul_left_comm q 2]
    omega
  have ht := offset_pair_size hz (by omega) (by omega) h₁ h₂
  rw [Nat.mul_right_comm u,←Nat.mul_assoc (p*q)] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem Peak.forward (h : Peak p q z) (ht : 1<t) (hh : FitsBelow p q z t) :
    Q p z*a z<Q p (q*z)*a t := by
  obtain ⟨u,v,hu,hv,ho,ha,hb,hn⟩ := hh
  have hh := Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb))
    (h.before.product hu hv ht ho hn)
  have := gap (Nat.le_of_lt hn)
  have hx := Nat.lt_of_le_of_lt hh (Nat.mul_lt_mul_of_pos_right
    (by omega : a (u*(v*t))<a (p*q*z)) (positive (by omega : 0<t)))
  rw [Nat.mul_assoc p q,←quot p (q*z),Nat.mul_right_comm (Q p (q*z)),←quot p z] at hx
  exact Nat.lt_of_mul_lt_mul_right hx

theorem Crossing.block_twice (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) :
    2*(z-1)*Q p (q*z)<z*Q p i := by
  have hz := h.hz
  have ht := Nat.mul_lt_mul_of_pos_left (h.half_step hb hs hf) (by omega : 0<z-1)
  rw [←Nat.mul_assoc (z-1),Nat.mul_left_comm (z-1) 2,←Nat.mul_assoc 2] at ht
  have hv := Nat.lt_of_lt_of_le ht (h.row_scale hl)
  rw [←Nat.mul_assoc z] at hv
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (term_mono (by omega : i≤q*z-1))) hv)

theorem Peak.forward_block (h : Peak p q z) (hz : 3≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) (hi : Q p i≤Q p z)
    (ht : 1<t) (hh : FitsBelow p q z t) :
    2*(z-1)*a z<z*a t := by
  have h₁ := Nat.lt_of_lt_of_le ((h.crossing hz).block_twice hb hs hf hl hu)
    (Nat.mul_le_mul_left _ hi)
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (positive (by omega : 0<z))
  have h₃ := Nat.mul_lt_mul_of_pos_left (h.forward ht hh) (by omega : 0<z)
  rw [Nat.mul_right_comm, Nat.mul_assoc z] at h₂
  rw [Nat.mul_left_comm z (Q p (q*z)),Nat.mul_comm (Q p (q*z))] at h₃
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans h₂ h₃)

theorem Peak.forward_half (h : Peak p q z) (hz : 3≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hl : q*(z-1)≤i) (hu : i<q*z) (hi : Q p i≤Q p z)
    (hx : a (p*q)≤a i) (ht : 1<t) (hh : FitsBelow p q z t) :
    2*a z<a t := by
  have h₀ := h.crossing hz
  have hv := Nat.lt_of_lt_of_le (h₀.half_step hb hs hf) (h₀.row_le hl)
  have hh' := Nat.mul_le_mul_left (2*Q p (q*z)) (term_mono (by omega : i≤q*z-1))
  have h₁ : 2*Q p (q*z)≤Q p z := by
    apply Nat.le_of_not_lt
    intro hn
    have hv' := Nat.mul_le_mul_right (a i) (by omega : Q p i+1≤2*Q p (q*z))
    rw [Nat.succ_mul] at hv'
    omega
  have h₂ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₁) (h.forward ht hh)
  rw [Nat.mul_comm 2,Nat.mul_assoc] at h₂
  exact Nat.lt_of_mul_lt_mul_left h₂

end A211384Rounding
#print axioms A211384Rounding.fits_next
#print axioms A211384Rounding.Peak.forward
#print axioms A211384Rounding.Crossing.block_twice
#print axioms A211384Rounding.Peak.forward_block
#print axioms A211384Rounding.Peak.forward_half
