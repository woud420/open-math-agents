import A211384Track22OffsetKWitness

/-!
# Three strict comparisons inside the earlier rectangle
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem StrictBefore.offset_factor_row (h : StrictBefore n) (hk : 1<k) (hm : 0<m)
    (hz : 3≤z) (hu : 3≤u) (ho : ¬2∣k*m ∨ ¬2∣u)
    (hn : k*m*(u*z)<n) : Q (k*m) z+Q m z≤Q (k*m) (u*z) := by
  have hv := Nat.le_mul_of_pos_left z hm
  have he : k*(u*(m*z))=k*m*(u*z) := by ac_rfl
  have ha := Nat.le_mul_of_pos_left (m*(u*z)) (by omega : 0<k)
  rw [Nat.mul_assoc k m] at hn
  have h₁ := h.prior.row hm (by omega : 0<u) (by omega : 1<z)
    (ho.imp_left (fun hh hd => hh (Nat.dvd_trans hd (Nat.dvd_mul_left ..)))) (by omega)
  have h₂ := Nat.mul_le_mul (by omega : 2≤k) (Nat.mul_le_mul hu (by omega : 3≤m*z))
  have hi := h.offset_row hk (by omega : 1<u) (by omega : 1<m*z)
    (ho.imp_left (fun hh hd => hh (Nat.dvd_trans hd (Nat.dvd_mul_right ..))))
    (by omega) (by rw [he,Nat.mul_assoc k m];exact hn)
  have hs := Nat.mul_le_mul (Nat.succ_le_of_lt hi) h₁
  rw [Nat.succ_mul,Nat.mul_left_comm u m] at hs
  rw [q_mul hm (by omega : 0<z),
    q_mul hm (Nat.mul_pos (by omega : 0<u) (by omega : 0<z))]
  exact hs

theorem FirstWeak.offset_triple (h : FirstWeak p q z) (hz : 3≤z) (hk : 1<k) (hm : 0<m)
    (ht : t=k*m*z+1) (hp : 6*(k*m)*t≤p) (hq : 4*(k*m)*(z*t)≤q) :
    a (k*m*z)+3*a (m*z)<a t ∧ 3*a (m*z)<modulus t := by
  have hk' := Nat.lt_of_lt_of_le hk (Nat.le_mul_of_pos_right _ hm)
  obtain ⟨u,w,hu,ho,hw,hw',hn,hv⟩ := h.before.prior.offset_witness hz hk' ht hp hq h.weak
  have h₀ := Nat.lt_trans (by omega : 2<z) (lt_index hk' (by omega))
  have h₁ := Nat.le_mul_of_pos_left z (by omega : 0<t)
  have h₂ := Nat.le_mul_of_pos_left (t*z) (by omega : 0<w)
  have h₃ := Nat.le_mul_of_pos_left (w*(t*z)) (by omega : 0<u)
  have h₄ := Nat.mul_le_mul_left (k*m) h₂
  have h₅ := Nat.mul_le_mul_left (k*m) h₃
  have hi := h.before.offset_factor_row hk hm hz (by omega : 3≤t)
    (offset_parity ht (u:=1) (w:=1) (by decide) (by decide) |>.imp_right
      (fun hh he => hh (by rw [Nat.one_mul,Nat.one_mul];exact he))) (by omega)
  have hj := h.before.offset_factor_row hk hm (by omega : 3≤t*z)
    (by omega : 3≤w) (.inr hw') (by omega)
  have hj' := h.before.offset_factor_row hk hm (by omega : 3≤w*(t*z))
    (by omega : 3≤u) (.inr ho) hn
  have ha := h.before.prior.row hm (by omega : 0<t) (by omega : 1<z)
    (by
      by_cases hh : 2∣m
      · have := Nat.dvd_trans (Nat.dvd_trans hh (Nat.dvd_mul_left m k)) (Nat.dvd_mul_right (k*m) z)
        exact .inr (by omega)
      exact .inl hh)
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0<k))
      (by rw [←Nat.mul_assoc k m];omega))
  have hb := h.before.prior.row hm (by omega : 0<w) (by omega : 1<t*z)
    (.inr hw') (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0<k))
      (by rw [←Nat.mul_assoc k m];omega))
  have hs : Q (k*m) z+3*Q m z≤Q (k*m) (u*(w*(t*z))) := by omega
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) hv
  rw [Nat.add_mul,quot,Nat.mul_assoc 3,quot] at hh
  have hc := step_le (by omega : 3≤t)
  rw [show t-1=k*m*z by omega] at hc
  exact ⟨hh,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.StrictBefore.offset_factor_row
#print axioms A211384Rounding.FirstWeak.offset_triple
