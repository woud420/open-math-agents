import A211384Track22OffsetKTriple

/-!
# Splitting a composite offset supplies a fourth increment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem StrictBefore.offset_increment (h : StrictBefore n) (hk : 1<k)
    (hm : 0<m) (hz : 3≤z) (hu : 3≤u) (ho : ¬2∣u)
    (hn : k*m*(u*z)<n) :
    Q (k*m) z+Q m z≤Q (k*m) (u*z) ∧ Q m z≤Q m (u*z) := by
  refine ⟨h.offset_factor_row hk hm hz hu (.inr ho) hn,?_⟩
  rw [Nat.mul_assoc k m] at hn
  exact h.prior.row hm (by omega : 0<u) (by omega) (.inr ho)
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0<k)) hn)

theorem StrictBefore.offset_twice (h : StrictBefore n) (hk : 1<k) (hm : 0<m)
    (hz : 3≤z) (hu : 1<u) (ho : ¬2∣u) (hw : 1<w) (hw' : ¬2∣w)
    (hn : k*m*(u*(w*z))<n) :
    Q (k*m) z+2*Q m z≤Q (k*m) (u*(w*z)) ∧ Q m z≤Q m (u*(w*z)) := by
  have h₁ := Nat.mul_le_mul_left (k*m) (Nat.le_mul_of_pos_left (w*z) (by omega : 0<u))
  have h₂ := Nat.le_mul_of_pos_left z (by omega : 0<w)
  have hr := h.offset_increment hk hm hz (by omega : 3≤w) hw' (by omega)
  have hs := h.offset_increment hk hm (by omega : 3≤w*z) (by omega : 3≤u) ho hn
  omega

theorem FirstWeak.offset_four (h : FirstWeak p q z) (hz : 3≤z)
    (hm : 0<m) (ht : t=2*m*z+1) (hp : 6*(2*m)*t≤p) (hq : 4*(2*m)*(z*t)≤q) :
    a (2*m*z)+4*a (m*z)<a t ∧ 4*a (m*z)<modulus t := by
  have hk := Nat.lt_of_lt_of_le (by decide : 1<2) (Nat.le_mul_of_pos_right _ hm)
  have hv := Nat.lt_trans (by omega : 2<z) (lt_index hk (by omega))
  obtain ⟨u,w,hu,ho,hw,hw',hn,hv'⟩ := h.before.prior.offset_witness hz hk ht hp hq h.weak
  have hh := h.offset_triple hz (by decide : 1<2) hm ht hp hq
  have hc : ¬IsPrime t := by
    intro hr
    have := positive (Nat.mul_pos hm (by omega : 0<z))
    have := prime_step hr (by omega)
    rw [show t-1=2*m*z by omega] at this
    omega
  obtain ⟨r,x,hr,he,hx,_⟩ := big_factor (by omega : 1<t) hc
  have ht' : ¬2∣t := by rw [ht,Nat.mul_assoc 2 m];omega
  have ho₁ : ¬2∣r := fun hd => ht' (Nat.dvd_trans hd ⟨x,he⟩)
  have ho₂ : ¬2∣x := fun hd => ht' (Nat.dvd_trans hd ⟨r,by rw [Nat.mul_comm];exact he⟩)
  have h₁ := Nat.le_mul_of_pos_left z (by omega : 0<t)
  have h₂ := Nat.le_mul_of_pos_left (t*z) (by omega : 0<w)
  have h₃ := Nat.le_mul_of_pos_left (w*(t*z)) (by omega : 0<u)
  have hi := h.before.offset_twice (by decide : 1<2) hm (by omega : 3≤t*z) hu ho hw hw' hn
  have hw₁ := Nat.mul_le_mul_left (2*m) (Nat.le_trans h₂ h₃)
  have hj := h.before.offset_twice (by decide : 1<2) hm hz hr.large ho₁ hx ho₂
    (by rw [←Nat.mul_assoc r x,←he];omega)
  rw [←Nat.mul_assoc r x,←he] at hj
  have hs : Q (2*m) z+4*Q m z≤Q (2*m) (u*(w*(t*z))) := by omega
  have hd := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) hv'
  rw [Nat.add_mul,quot,Nat.mul_assoc 4,quot] at hd
  have hc := step_le (by omega : 3≤t)
  rw [show t-1=2*m*z by omega] at hc
  exact ⟨hd,by omega⟩

theorem FirstWeak.offset_many_sharp (h : FirstWeak p q z) (hz : 3≤z)
    (hm : 0<m) (ht : t=2*m*z+1) (hp : 6*(2*m)*t≤p) (hq : 4*(2*m)*(z*t)≤q) :
    ∃ u v w, 1<u ∧ 1<v ∧ 1<w ∧ t=u*(v*w) := by
  have hk := Nat.lt_of_lt_of_le (by decide : 1<2) (Nat.le_mul_of_pos_right _ hm)
  have hv := Nat.lt_trans (by omega : 2<z) (lt_index hk (by omega))
  have hh := h.offset_four hz hm ht hp hq
  have hc : ¬IsPrime t := by
    intro hr
    have := positive (Nat.mul_pos hm (by omega : 0<z))
    have := prime_step hr (by omega)
    rw [show t-1=2*m*z by omega] at this
    omega
  obtain ⟨r,x,hr,he,hx,_⟩ := big_factor (by omega : 1<t) hc
  have h₁ := Nat.le_mul_of_pos_left (m*z) (by decide : 0<2)
  have h₂ := Nat.le_mul_of_pos_left t (Nat.mul_pos (by decide : 0<6)
    (Nat.mul_pos (by decide : 0<2) hm))
  have h₃ := Nat.le_mul_of_pos_right p (by have := h.pair.right.large;omega : 0<q)
  have h₄ := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
  rw [Nat.mul_assoc 2 m] at ht
  have hn : ¬IsPrime x := by
    intro hs
    have h₅ := A211384Rounding.offset_semi h.before.prior hr hs (he.symm.trans ht) (by omega)
    rw [←ht] at h₅
    exact Nat.not_le_of_lt hh.2 h₅
  obtain ⟨s,y,hs,he',hy,_⟩ := big_factor hx hn
  exact ⟨r,s,y,hr.large,hs.large,hy,by rw [he,he']⟩

end A211384Rounding
#print axioms A211384Rounding.StrictBefore.offset_increment
#print axioms A211384Rounding.StrictBefore.offset_twice
#print axioms A211384Rounding.FirstWeak.offset_four
#print axioms A211384Rounding.FirstWeak.offset_many_sharp
