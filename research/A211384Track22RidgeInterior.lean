import A211384Track22RidgeSlot

/-!
# Both interior gains are smaller than one prime term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem ridge_interior_raw {T G U V : Nat} (ht : G≤2*T)
    (h₁ : T*(k*(2*y))<G*(U*V*w+x)) (h₂ : U<k)
    (he : x≤k*d) :
    y<V*w+d := by
  have hh := Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_right _ ht)
  rw [show T*(k*(2*y))=2*T*(k*y) by ac_rfl, Nat.mul_assoc U] at hh
  have hi := Nat.lt_of_mul_lt_mul_left hh
  have hl := Nat.mul_le_mul_right (V*w) (Nat.le_of_lt h₂)
  have hu := Nat.lt_of_lt_of_le hi (Nat.add_le_add hl he)
  rw [←Nat.mul_add] at hu
  exact Nat.lt_of_mul_lt_mul_left hu

theorem Peak.ridge_interiors (h : Peak p q z) (hz : 5≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hx : a z≤2*a (z-1)) :
    a (p*z-1)<a (p*(z-1))+a p ∧ a (q*z-1)<a (q*(z-1))+a q := by
  have hc := h.crossing (by omega)
  obtain ⟨hl,hr,_⟩ := h.ridge_slot hz hb hs hf hx
  obtain ⟨he,hg,hu,hv⟩ := hc.ridge_reset hb hs hf
  have hk := Nat.lt_of_not_ge (fun hi=>Nat.not_lt_of_ge hx (ridge_double hc.hp hc.hz hi hu))
  have hd := Nat.lt_of_not_ge (fun hi=>Nat.not_lt_of_ge hx (ridge_double hc.hq hc.hz hi hv))
  obtain ⟨hh,hi⟩ := Test.oneSided_previous hs (pitch_pos hc.hp (by omega))
    (pitch_pos hc.hq (by omega)) hc.left_positive hb hf hc.valid
  simp only [test] at hh hi
  rw [←reset_quotient he] at hh
  rw [←reset_quotient hg,Nat.mul_comm (2*_),Nat.mul_comm (Q p (z-1))] at hi
  have hj := h.symm.ridge_origin (.inl (by omega))
  rw [Nat.mul_comm q p] at hj
  rw [←quot p (z-1),←quot q (z-1)]
  exact ⟨ridge_interior_raw hc.joint_half hi hd hj,
    ridge_interior_raw hc.joint_half hh hk (h.ridge_origin (.inl (by omega)))⟩

end A211384Rounding
#print axioms A211384Rounding.ridge_interior_raw
#print axioms A211384Rounding.Peak.ridge_interiors
