import A211384Track22Row

/-!
# An exact cutoff for each of the original rounded quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def afterGrid (u k : Nat) := roundTo u k + k

theorem after_spec (hk : 0<k) : u<afterGrid u k ∧ k∣afterGrid u k ∧
    ∀ v, k∣v → (u<v ↔ afterGrid u k≤v) := by
  have hx : u<afterGrid u k := by
    rw [afterGrid, roundTo, ←Nat.succ_mul]
    exact greedy_above hk
  have hd : k∣afterGrid u k := Nat.dvd_add (Nat.dvd_mul_left ..) (Nat.dvd_refl _)
  refine ⟨hx,hd,fun v hv => ⟨fun ht => ?_,fun ht => Nat.lt_of_lt_of_le hx ht⟩⟩
  have hi := Nat.div_mul_le_self u k
  have := Nat.le_of_dvd (by omega : 0<v-u/k*k)
    (Nat.dvd_sub hv (Nat.dvd_mul_left ..))
  unfold afterGrid roundTo
  omega

theorem side_le_iff (hb : 0<b) (hk : 0<k) (hd : 0<d) :
    side x k d b≤u ↔ x<(afterGrid u (Nat.lcm d k)-k)*b := by
  obtain ⟨_,he,hm⟩ := after_spec (u:=u) (Nat.lcm_pos hd hk)
  have hl := hm (side x k d b) (Nat.dvd_mul_left ..)
  rw [←Nat.not_lt,hl,side_keeps hb hk
    (Nat.dvd_trans (Nat.dvd_lcm_right ..) he)
    (Nat.dvd_trans (Nat.dvd_lcm_left ..) he),Nat.not_le]

def cutoff (p z g u b : Nat) := (afterGrid u (span p z g)-K p z)*b

theorem Crossing.gpos (h : Crossing p q z) : 0<G p q z :=
  Nat.gcd_pos_of_pos_left _ (q_pos (by have := h.hp;omega) (by have := h.hz;omega))

theorem Crossing.exclude (h : Crossing p q z) (hb : 0<b)
    (h₁ : a (p*z-1)<cutoff p z (G p q z) u b)
    (h₂ : a (q*z-1)<cutoff q z (G p q z) v b)
    (h₃ : T p q z*(u*v*a z)<(test p q z).left) :
    ¬(test p q z).fits b := by
  have hz := h.hz
  have hp := (side_le_iff hb (pitch_pos h.hp (by omega : 0<z)) h.gpos).mpr h₁
  have hq := (side_le_iff hb (pitch_pos h.hq (by omega : 0<z)) h.gpos).mpr h₂
  exact fun hf => Nat.not_lt_of_le (Nat.le_trans hf
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hq)))) h₃

theorem Crossing.before_exclude (h : Crossing p q z) (hb : 0<b)
    (h₁ : a (p*z-1)<cutoff p z (G p q z) (Q p (z-1)) b)
    (h₂ : a (q*z-1)<cutoff q z (G p q z) (Q q (z-1)) b)
    (h₃ : T p q z*a z≤G p q z*a (z-1)) :
    ¬(test p q z).fits b := by
  apply h.exclude hb h₁ h₂
  have hl := Nat.mul_le_mul_left (Q p (z-1)*Q q (z-1)) h₃
  rw [Nat.mul_left_comm _ (T ..),Nat.mul_left_comm _ (G ..)] at hl
  refine Nat.lt_of_le_of_lt hl (Nat.mul_lt_mul_of_pos_left ?_ h.gpos)
  exact Nat.lt_add_of_pos_right (positive (Nat.mul_pos
    (by have := h.hp;omega) (by have := h.hq;omega)))

end A211384Rounding
#print axioms A211384Rounding.after_spec
#print axioms A211384Rounding.side_le_iff
#print axioms A211384Rounding.Crossing.exclude
#print axioms A211384Rounding.Crossing.before_exclude
