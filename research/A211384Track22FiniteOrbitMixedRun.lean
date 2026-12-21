import A211384Track22FiniteOrbitMixedFit

/-!
# Moving the entire base jump to a large odd multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_mixed_step (h : Peak p q (w+1)) (hc : 0<c)
    (hp : 16*((c+1)*(c+1))≤p) (hq : 8*((c+1)*(c+1))≤q)
    (hw : 4*(c+1)≤w) (hk : 0<k) (hb : k≤2*q)
    (ho : ¬2∣k) (hl : (c+1)*(k*w)<p*q*(w+1)) :
    a (w+1)*a (c*(k*w))<a w*a ((c+1)*(k*w)) := by
  obtain ⟨u,v,hu,hv,ht,ha,hb',he⟩ := orbit_mixed_fit hc hp hq hw hb
  have hh := Nat.le_mul_of_pos_left w hk
  have hx := Nat.le_mul_of_pos_left w (show 0<c+1 by omega)
  have h₁ := h.orbit_step (by omega : 1<(c+1)*w) hu hv (.inl ht) ha hb' hc
    (by omega : 1<k*w) he
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (positive (by omega : 0<k*w))
  have h₃ := h.before.product (by omega : 0<c+1) hk (by omega : 1<w) (.inr ho) hl
  rw [Nat.mul_right_comm,quot,Nat.mul_comm] at h₂
  exact lt_of_lt_of_le h₂ (le_trans h₃ (le_of_eq (by ac_rfl)))

theorem Peak.orbit_mixed_run (h : Peak p q (w+1)) (hc : 0<c)
    (hp : 16*((c+i)*(c+i))≤p) (hq : 8*((c+i)*(c+i))≤q)
    (hw : 4*(c+i)≤w) (hk : 0<k) (hb : k≤2*q)
    (ho : ¬2∣k) (hl : (c+i)*(k*w)<p*q*(w+1)) :
    a (w+1)^i*a (c*(k*w))≤a w^i*a ((c+i)*(k*w)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs := Nat.mul_le_mul (show c+i≤c+i.succ by omega) (show c+i≤c+i.succ by omega)
    have ht := ih (le_trans (Nat.mul_le_mul_left 16 hs) hp)
      (le_trans (Nat.mul_le_mul_left 8 hs) hq) (by omega)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show c+i≤c+i.succ by omega)) hl)
    have hh := h.orbit_mixed_step (by omega : 0<c+i) hp hq hw hk hb ho hl
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc (a w)]
    apply le_trans (Nat.mul_le_mul_left _ ht)
    rw [Nat.mul_left_comm,Nat.mul_left_comm (a w)]
    exact Nat.mul_le_mul_left _ hh.le

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_mixed_step
#print axioms A211384Rounding.Peak.orbit_mixed_run
