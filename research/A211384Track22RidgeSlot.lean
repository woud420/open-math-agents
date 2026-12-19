import A211384Track22RidgeRatio

/-!
# A unique available multiple when the base at most doubles
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem ridge_slot_raw {k T G U V : Nat}
    (he : x*m≤k*y) (hb : V*w≤y) (hl : T*(k*(2*y))<G*(U*V*w+x))
    (hk : U≤k) (hm : 0<m) :
    2*T*m<G*(m+1) := by
  have hh := Nat.mul_lt_mul_of_pos_right hl hm
  rw [Nat.mul_assoc T,Nat.mul_assoc G,Nat.add_mul] at hh
  have h₁ := Nat.le_trans (Nat.mul_le_mul hk hb) (Nat.le_refl _)
  rw [Nat.mul_assoc U V] at hh
  have h₂ := Nat.lt_of_lt_of_le hh
    (Nat.mul_le_mul_left G (Nat.add_le_add (Nat.mul_le_mul_right _ h₁) he))
  apply Nat.lt_of_mul_lt_mul_right (a:=k*y)
  rw [show 2*T*m*(k*y)=T*(k*(2*y)*m) by ac_rfl,
      show G*(m+1)*(k*y)=G*(k*y*m+k*y) by rw [Nat.mul_assoc G,Nat.add_mul,Nat.one_mul,
        Nat.mul_comm m]]
  exact h₂

theorem Crossing.ridge_unique (h : Crossing p q z) (hz : 5≤z)
    (ht : 2*T p q z*(z-1)<G p q z*z) : slots p q z=1 := by
  have hp := h.hp
  have hq := h.hq
  have hn := Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) (by omega : 0<z)
  have ha := h.slots_ge
  have hb := mul_pos_of_step hn
  by_cases he : slots p q z=1
  · exact he
  have hh := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 3≤slots p q z+1)) h.available
  have hu := Nat.mul_le_mul_right (z-1) (show 2*G p q z≤3*T p q z by omega)
  rw [Nat.mul_assoc 2,Nat.mul_assoc 3] at hu
  rw [Nat.mul_assoc 2] at ht
  have hv := Nat.mul_le_mul_left (G p q z) (by omega : 3*z≤4*(z-1))
  rw [Nat.mul_left_comm,Nat.mul_left_comm (G ..)] at hv
  omega

theorem Peak.ridge_slot (h : Peak p q z) (hz : 5≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hx : a z≤2*a (z-1)) :
    z≤p ∧ z≤q ∧ 2*T p q z*(z-1)<G p q z*z ∧ slots p q z=1 := by
  have hc := h.crossing (by omega)
  have hl : ¬(p<z ∨ q<z) := fun hh => Nat.not_lt_of_ge hx (hc.ridge_triple hb hs hf hh).1
  obtain ⟨he,_,hu,_⟩ := hc.ridge_reset hb hs hf
  have hk := Nat.le_of_not_lt (fun hi=>Nat.not_lt_of_ge hx (ridge_double hc.hp hc.hz
    (Nat.le_of_lt hi) hu))
  have hh := (Test.oneSided_previous hs (pitch_pos hc.hp (by omega))
    (pitch_pos hc.hq (by omega)) hc.left_positive hb hf hc.valid).1
  simp only [test] at hh
  rw [←reset_quotient he] at hh
  have hv := term_mono (prev_index hc.hq (by omega : 1<z))
  have hw := Nat.le_trans (growth.scale (by omega : 0<q) (z-1))
    (by rw [Nat.mul_comm _ q];exact hv)
  have ha := Nat.le_trans (Nat.mul_le_mul_right (z-1) (h.ridge_origin (.inl (by omega))))
    (by rw [Nat.mul_right_comm,Nat.mul_assoc];exact Nat.mul_le_mul_left _ hw :
      Q p z*a q*(z-1) ≤ Q p z*a (q*z-1))
  have ht := ridge_slot_raw ha (by rw [quot];exact hv) hh hk (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤z)] at ht
  exact ⟨by omega,by omega,ht,hc.ridge_unique hz ht⟩

end A211384Rounding
#print axioms A211384Rounding.ridge_slot_raw
#print axioms A211384Rounding.Crossing.ridge_unique
#print axioms A211384Rounding.Peak.ridge_slot
