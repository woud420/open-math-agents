import A211384Track22FiniteOrbitLocalBinary

/-!
# The exceptional factor at two cannot supply the full quotient on its own
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_trim_cost (hx : x∣z) (hz : 0<z) (hw : 0<w) (hq : IsPrime q)
    (ha : a w^2≤a z) (hi : 2≤ i)
    (hh : a z^i*a (q*x)≤a w^i*a (q*z)) (he : a (q*z)=modulus (q*z)) :
    a w^(i-2)*Nat.gcd (a (q*x)) (a z)≤trimFuel q z x := by
  have hw' := positive hw
  have hz' := positive hz
  have hq' := Nat.zero_lt_of_lt hq.large
  have h₁ : a z^i*Nat.gcd (a (q*x)) (a z)≤a w^i*faceTrim q z x*a z := by
    apply Nat.le_of_mul_le_mul_right _ (coface_free_pos (z:=z) hq' (Nat.pos_of_dvd_of_pos hx hz))
    rwa [Nat.mul_right_comm (a w^_*_),Nat.mul_assoc (a w^_),
      face_trim_mul hq' hz hx,Nat.mul_assoc (a w^_),quot,Nat.mul_assoc,
      Nat.mul_comm (Nat.gcd ..),cofaceFree,residual_mul]
  have h₂ := Nat.pow_le_pow_left ha (i-1)
  rw [←Nat.pow_mul,show 2*(i-1)=i+(i-2) by omega,Nat.pow_add] at h₂
  have h₃ := Nat.mul_le_mul_right (a z) h₂
  rw [←Nat.pow_succ,show (i-1).succ=i by omega] at h₃
  have h₄ := le_trans (Nat.mul_le_mul_right _ h₃) h₁
  rw [Nat.mul_right_comm _ (a z)] at h₄
  have h₅ := Nat.le_of_mul_le_mul_right h₄ hz'
  rw [Nat.mul_assoc] at h₅
  exact le_trans (Nat.le_of_mul_le_mul_left h₅ (Nat.pow_pos hw')) (Nat.le_of_dvd
    (trim_fuel_pos hq') (trim_fuel_div hq hz hx he))

theorem Peak.orbit_local_binary_trim (h : Peak p q (2*x)) (hi : 3≤ i)
    (hp : 32*(2*i)^2≤p) (hq : 32*(2*i)^2≤q) (hz : w<2*x)
    (hw : 8*(2*i)*(2*x-w)≤w) (hl : i*w≤d) (hu : d≤2*i*w)
    (hm : q*x=m*d) (ho : ¬2∣m)
    (ha : a w^2≤a (2*x)) (he : a (q*(2*x))=modulus (q*(2*x))) :
    a w^(i-3)*Nat.gcd (a (q*x)) (a (2*x))≤trimFuel q (2*x) x := by
  have := Nat.le_mul_of_pos_right (8*(2*i)) (by omega : 0<2*x-w)
  rw [show i-3=i-1-2 by omega]
  exact orbit_trim_cost (Nat.dvd_mul_left x 2) (by omega) (by omega) h.pair.right ha (by omega)
    (h.orbit_local_binary hi hp hq hz hw hl hu hm ho) he

end A211384Rounding
#print axioms A211384Rounding.orbit_trim_cost
#print axioms A211384Rounding.Peak.orbit_local_binary_trim
