import A211384Track22OriginCornerStrip

/-!
# The exact exponent cost of each earlier comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_split_power (ht : IsPrime t)
    (hd : t^(u+k)∣x*y) (hu : ¬t^(u+1)∣x) : t^k∣y := by
  have hh : 0<x := by
    by_cases he : x=0
    · exact False.elim (hu (he ▸ Nat.dvd_zero _))
    omega
  obtain ⟨v,c,he,hc⟩ := strip_power hh ht
  have hv : v≤u := by
    apply Nat.le_of_not_lt
    intro h
    exact hu (Nat.dvd_trans (Nat.pow_dvd_pow _ h) (show t^v∣x from ⟨c,he⟩))
  have hg := Nat.dvd_trans (Nat.pow_dvd_pow t (Nat.add_le_add_right hv k)) hd
  rw [he,Nat.pow_add,Nat.mul_assoc] at hg
  exact ((ht.coprime_of_not_dvd hc).pow_left k).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hg)

theorem corner_split_one (hp : 0<p) (hq : 0<q) (hr : 0<r) (hx : 0<x) (ht : IsPrime t)
    (hh : Nat.Coprime t (Q r (p*x))) (hd : t^(u+k)∣lossDiv p q (r*x))
    (hu : ¬t^(u+1)∣lossDiv p q x) :
    t^k∣lossDiv p r (q*x) :=
  corner_split_power ht ((hh.pow_left _).dvd_of_dvd_mul_left (Nat.dvd_trans hd
    (denominator_split hp hq hr hx))) hu

theorem corner_split_both (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s)
    (hw : 0<w) (ht : IsPrime t) (h₁ : Nat.Coprime t (Q r (p*(s*w))))
    (h₂ : Nat.Coprime t (Q s (q*(r*w))))
    (hd : t^(u+(v+k))∣lossDiv p q (r*(s*w)))
    (hu : ¬t^(u+1)∣lossDiv p q (s*w))
    (hv : ¬t^(v+1)∣lossDiv r p (q*w)) :
    t^(v+k)∣lossDiv p r (q*(s*w)) ∧ t^k∣lossDiv r s (p*(q*w)) := by
  have ha := corner_split_one hp hq hr (Nat.mul_pos hs hw) ht h₁ hd hu
  have hb := loss_flip hp hr (Nat.mul_pos hq (Nat.mul_pos hs hw)) ha
  rw [Nat.mul_left_comm q s] at hb
  rw [Nat.mul_left_comm q r] at h₂
  exact ⟨ha,corner_split_one hr hp hs (Nat.mul_pos hq hw) ht h₂ hb hv⟩

end A211384Rounding
#print axioms A211384Rounding.corner_split_power
#print axioms A211384Rounding.corner_split_one
#print axioms A211384Rounding.corner_split_both
