import A211384Track22Crossing

/-!
# When a proposed lower bound actually changes a side quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}


theorem round_ge (hd : d ∣ y) : y ≤ roundTo x d ↔ y≤x := by
  constructor
  · intro h
    exact Nat.le_trans h (Nat.div_mul_le_self ..)
  intro hl
  have ht := Nat.mul_le_mul_right d (Nat.div_le_div_right (c:=d) hl)
  rw [Nat.div_mul_cancel hd] at ht
  exact ht

theorem side_keeps (hb : 0<b) (hk : 0<k) (hd : k ∣ y) (hg : d ∣ y) :
    y≤side x k d b ↔ (y-k)*b≤x := by
  rw [side,round_ge (Nat.lcm_dvd hg hd)]
  obtain ⟨u,hu⟩ := hd
  rw [hu,Nat.mul_comm k u]
  have he : u*k-k=(u-1)*k := by rw [Nat.sub_mul,Nat.one_mul]
  rw [he,Nat.mul_assoc,←Nat.le_div_iff_mul_le (Nat.mul_pos hk hb)]
  constructor
  · intro h
    have := Nat.le_of_mul_le_mul_right h hk
    have := Nat.zero_le (x/(k*b))
    omega
  intro h
  exact Nat.mul_le_mul_right _ (by omega)

def slack (p z : Nat) := a (p*z-1) - (Q p z - K p z)*a z

theorem pitch_dvd (hp : 1<p) (hz : 3≤z) : K p z ∣ Q p z := by
  rw [quotient_formula hp hz]
  exact Nat.dvd_mul_left ..

theorem slack_id (hp : 1<p) (hz : 3≤z) :
    (Q p z - K p z)*a z + slack p z = a (p*z-1) := by
  have hk := pitch_pos hp (by omega : 0<z)
  have ha := positive (by omega : 0<z)
  have hw : Q p z ≤ side (a (p*z-1)) (K p z) (Q p z) (a z) := by
    rw [rounded_exact hp hz (Nat.dvd_refl _)]
    exact Nat.le_refl _
  exact Nat.add_sub_of_le ((side_keeps ha hk (pitch_dvd hp hz) (Nat.dvd_refl _)).mp hw)

theorem slack_lt (hp : 1<p) (hz : 3≤z) :
    slack p z < modulus (p*z) := by
  have he := slack_id hp hz
  rw [Nat.sub_mul,quot,pitch hp (by omega)] at he
  have hu := lt_index hp (show 0<z by omega)
  have hh := gap (by omega : p*z-1≤p*z)
  omega

theorem side_cut (hp : 1<p) (hz : 3≤z) (hg : d ∣ Q p z) (hl : a z≤b) :
    Q p z≤side (a (p*z-1)) (K p z) d b ↔
      (Q p z-K p z)*(b-a z) ≤ slack p z := by
  have ha := positive (by omega : 0<z)
  rw [side_keeps (by omega) (pitch_pos hp (by omega)) (pitch_dvd hp hz) hg,
    Nat.mul_sub]
  have he := slack_id hp hz
  have hh := Nat.mul_le_mul_left (Q p z-K p z) hl
  omega

theorem Crossing.safe (h : Crossing p q z) (hl : a z≤b)
    (hp : (Q p z-K p z)*(b-a z) ≤ slack p z)
    (hq : (Q q z-K q z)*(b-a z) ≤ slack q z) :
    (test p q z).fits b := by
  have u := (side_cut h.hp h.hz (show G p q z ∣ Q p z from Nat.gcd_dvd_left ..) hl).mpr hp
  have v := (side_cut h.hq h.hz (show G p q z ∣ Q q z from Nat.gcd_dvd_right ..) hl).mpr hq
  exact Nat.le_trans h.reserve (Nat.mul_le_mul (top_bound h.hp h.hq h.hz h.drop)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul u v)))

theorem Crossing.reset (h : Crossing p q z)
    (hp : a (p*z)=modulus (p*z)) (hq : a (q*z)=modulus (q*z)) (hb : 0<b) :
    (test p q z).fits b := by
  rcases Nat.le_total b (a z) with hl|hl
  · exact Test.down h.valid hb hl
  have he : Q p z=K p z := by unfold Q K;rw [hp]
  have hf : Q q z=K q z := by unfold Q K;rw [hq]
  apply h.safe hl <;> simp [he,hf]

end A211384Rounding
#print axioms A211384Rounding.side_keeps
#print axioms A211384Rounding.slack_id
#print axioms A211384Rounding.slack_lt
#print axioms A211384Rounding.side_cut
#print axioms A211384Rounding.Crossing.safe
#print axioms A211384Rounding.Crossing.reset
