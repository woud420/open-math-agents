import A211384Track22Detect

/-!
# The test with the exact product at the top of the two rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}


def exactTest (p q z : Nat) : Test :=
  {test p q z with left := G p q z*a (p*q*z), top := H p q z}

theorem balance (hp : 1<p) (hq : 1<q) (hz : 3≤z) :
    G p q z*a (p*q*z)=H p q z*(Q p z*Q q z*a z) := by
  rw [←pair_eq,Nat.mul_left_comm (H ..),top_value hp hq hz]

theorem exact_valid (hp : 1<p) (hq : 1<q) (hz : 3≤z) :
    (exactTest p q z).fits (a z) := by
  have hd : G p q z ∣ Q p z := Nat.gcd_dvd_left ..
  have he : G p q z ∣ Q q z := Nat.gcd_dvd_right ..
  simp only [Test.fits,exactTest,test,rounded_exact hp hz hd,rounded_exact hq hz he,
    balance hp hq hz]
  exact Nat.le_refl _

theorem Crossing.weaker (h : Crossing p q z) (hf : (exactTest p q z).fits b) :
    (test p q z).fits b := by
  have hh := Nat.mul_le_mul_left (G p q z) h.previous_bound
  exact Nat.le_trans hh (Nat.le_trans hf (Nat.mul_le_mul_right _
    (top_bound h.hp h.hq h.hz h.drop)))

theorem exact_cut (hp : 1<p) (hq : 1<q) (hz : 3≤z) (hb : a z≤b) :
    (exactTest p q z).fits b ↔
      (Q p z-K p z)*b ≤ a (p*z-1) ∧ (Q q z-K q z)*b ≤ a (q*z-1) := by
  have hx := positive (show 0<z by omega)
  have hu := q_pos (by omega : 0<p) (by omega : 0<z)
  have hv := q_pos (by omega : 0<q) (by omega : 0<z)
  have hh : 0<H p q z := by
    apply Nat.pos_of_mul_pos_right (b:=L p q z)
    rw [top_value hp hq hz]
    exact positive (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hd : G p q z ∣ Q p z := Nat.gcd_dvd_left ..
  have he : G p q z ∣ Q q z := Nat.gcd_dvd_right ..
  have h₁ := side_anti (x:=a (p*z-1)) (k:=K p z) (d:=G p q z) hx hb
  have h₂ := side_anti (x:=a (q*z-1)) (k:=K q z) (d:=G p q z) hx hb
  rw [rounded_exact hp hz hd] at h₁
  rw [rounded_exact hq hz he] at h₂
  rw [←side_keeps (by omega) (pitch_pos hp (by omega)) (pitch_dvd hp hz) hd,
    ←side_keeps (by omega) (pitch_pos hq (by omega)) (pitch_dvd hq hz) he]
  simp only [Test.fits,exactTest,test,balance hp hq hz]
  constructor
  · intro h
    have hw := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h hh) hx
    exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans hw (Nat.mul_le_mul_left _ h₂)) hv,
      Nat.le_of_mul_le_mul_left (Nat.le_trans hw (Nat.mul_le_mul_right _ h₁)) hu⟩
  rintro ⟨h₃,h₄⟩
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₃ h₄))

theorem side_twice (hp : 1<p) (hz : 3≤z) :
    (Q p z-K p z)*(2*a z) ≤ a (p*z-1) ↔ a (p*z)=modulus (p*z) := by
  have hi := lt_index hp (by omega : 0<z)
  have hu := gap (by omega : p*z-1≤p*z)
  have hd := modulus_dvd (by omega : 3≤p*z)
  have hv := Nat.le_of_dvd (positive (by omega : 0<p*z)) hd
  rw [Nat.mul_left_comm, Nat.sub_mul,quot,pitch hp (by omega)]
  constructor
  · intro h
    by_cases he : a (p*z)=modulus (p*z)
    · exact he
    have := Nat.le_of_dvd (by omega : 0<a (p*z)-modulus (p*z))
      (Nat.dvd_sub hd (Nat.dvd_refl _))
    omega
  omega

theorem exact_base_iff (hp : 1<p) (hq : 1<q) (hz : 3≤z) :
    (∃ d, d ∣ a z ∧ ¬(exactTest p q z).fits (proposal a z d z)) ↔
    (a z=a (z-1)+1 ∧ ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z))) := by
  have hi := gap (by omega : z-1≤z)
  rw [Test.at_step (exact_valid hp hq hz) (by omega) (gap (Nat.le_refl z)),
    unitBound,Nat.sub_self,Nat.add_zero (2*a z),exact_cut hp hq hz (by omega),
    side_twice hp hz,side_twice hq hz]

end A211384Rounding
#print axioms A211384Rounding.balance
#print axioms A211384Rounding.exact_valid
#print axioms A211384Rounding.Crossing.weaker
#print axioms A211384Rounding.exact_cut
#print axioms A211384Rounding.side_twice
#print axioms A211384Rounding.exact_base_iff
