import A211384Track22OffsetKLoss

/-!
# A short jump forces equality throughout a divisor lattice
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.offset_flat (h : Prior (p*q*z)) (hz : 1<z) (hk : 1<k)
    (hu : 0<u) (ho : ¬2∣k ∨ ¬2∣u)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*((u*z)*t)≤q)
    (hl : Q p (q*z)≤Q p z) (hs : a t≤a (k*z)+a z) :
    Q k (u*z)=Q k z := by
  have hi := Nat.lt_of_lt_of_le hz (Nat.le_mul_of_pos_left z hu)
  have hn := offset_fits hz hk hi ht hp hq
  have hh := h.row (by omega : 0<k) hu hz ho hn
  apply Nat.le_antisymm _ hh
  apply Nat.le_of_not_lt
  intro he
  have hv := (h.offset_jump hz hk hi ht hp hq hl
    (by omega : Q k z+1≤Q k (u*z))).1
  rw [Nat.one_mul] at hv
  omega

theorem Prior.offset_flat_witness (h : Prior (p*q*z)) (hz : 3≤z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q)
    (hl : Q p (q*z)≤Q p z) (hs : a t≤a (k*z)+a z) :
    ∃ u w, 1<u ∧ ¬2∣u ∧ 1<w ∧ ¬2∣w ∧ k*(u*(w*(t*z)))<p*q*z ∧
      ∀ d, d∣u*(w*t) → Q k (d*z)=Q k z := by
  obtain ⟨u,w,hu,ho,hw,hw',hn,hv⟩ := h.offset_witness hz hk ht hp hq hl
  refine ⟨u,w,hu,ho,hw,hw',hn,?_⟩
  have hb := Nat.lt_trans (by omega : 1<z) (lt_index hk (by omega))
  have hi := offset_parity ht ho hw'
  have hh : Q k (u*(w*(t*z)))≤Q k z := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_right (a z) he
    rw [Nat.succ_mul,quot] at this
    omega
  intro d hd
  have hj := Nat.mul_pos (by omega : 0<u) (Nat.mul_pos (by omega : 0<w) (by omega : 0<t))
  have h₁ := Nat.pos_of_dvd_of_pos hd hj
  obtain ⟨b,he⟩ := hd
  have h₂ := Nat.pos_of_mul_pos_left (by omega : 0<d*b)
  have h₃ : ¬2∣k ∨ ¬2∣d := hi.imp_right
    (fun ho' hv' => ho' (Nat.dvd_trans hv' ⟨b,he⟩))
  have h₄ : ¬2∣k ∨ ¬2∣b := hi.imp_right
    (fun ho' hv' => ho' (Nat.dvd_trans hv' ⟨d,by rw [Nat.mul_comm b d];exact he⟩))
  have he' : b*(d*z)=u*(w*(t*z)) := by
    rw [←Nat.mul_assoc w,←Nat.mul_assoc u,he]
    ac_rfl
  rw [←he'] at hn hh
  have hx := Nat.lt_of_lt_of_le (by omega : 1<z) (Nat.le_mul_of_pos_left z h₁)
  have hx' := Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left (d*z) h₂)
  exact Nat.le_antisymm (Nat.le_trans (h.row (by omega) h₂ hx h₄ hn) hh)
    (h.row (by omega) h₁ (by omega) h₃ (by omega))

theorem Peak.offset_prime (h : Peak p q z) (hz : 3≤z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q) (hr : IsPrime t) :
    a t<G p q z ∧ Q k (t*z)=Q k z := by
  have hb := Nat.lt_trans h.base (lt_index hk (by omega))
  have he := prime_step hr (by omega)
  rw [show t-1=k*z by omega] at he
  have hi := (h.offset_large hz hk ht hp hq).1
  rw [show a t-a (k*z)=1 by omega,Nat.mul_one] at hi
  have hs := (drop_iff h.pair.left.large h.pair.right.large hz).mp h.loss
  have hx := positive (by omega : 0<z)
  obtain ⟨u,w,_,_,_,_,_,hh⟩ := h.before.offset_flat_witness hz hk ht hp hq
    (Nat.le_of_lt h.loss) (by omega)
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hi,
    hh t (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_flat
#print axioms A211384Rounding.Prior.offset_flat_witness
#print axioms A211384Rounding.Peak.offset_prime
