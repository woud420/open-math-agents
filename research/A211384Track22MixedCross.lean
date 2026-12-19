import A211384Track22MixedRules

/-!
# Two disjoint close pairs violate divisor separation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem SevenSet.cross (h : SevenSet x)
    (hp : Factor x p) (hq : Factor x q) (hr : Factor x r) (hs : Factor x s)
    (hi : p<q) (hj : q<r) (hk : r<s) (hl : 2*q≤7*p) (hm : 2*s≤7*r) : False := by
  have hp' := hp.prime.large
  have hq' := hq.prime.large
  have hr' := hr.prime.large
  have hs' := hs.prime.large
  have hd := h.spread.cancel (by omega : 0<p) hp.dvd hq.dvd hi (by decide : 4≤7) (Nat.dvd_refl _)
  have he := h.spread.cancel (by omega : 0<r) hr.dvd hs.dvd hk (by decide : 4≤7) (Nat.dvd_refl _)
  have ha := Nat.mul_le_mul_right r hl
  have hb := Nat.mul_le_mul_left p hm
  have hc := Nat.mul_le_mul_left p (Nat.le_of_lt he)
  have hf := Nat.mul_le_mul_right r (Nat.le_of_lt hd)
  rw [Nat.mul_assoc,Nat.mul_assoc 7] at ha
  rw [Nat.mul_left_comm,Nat.mul_left_comm p 7] at hb
  rw [Nat.mul_left_comm] at hc
  rw [Nat.mul_assoc] at hf
  have hh : p*s≠q*r := by
    intro eq
    have := prime_two_factors hp.prime hq.prime hr.prime (by rw [←eq];exact Nat.dvd_mul_right ..)
    omega
  have hv := hp.pair hs (by omega)
  have hu := hq.pair hr hj
  by_cases hz : p*s<q*r
  · have := h.spread.cancel (Nat.mul_pos (by omega : 0<p) (by omega : 0<s)) hv hu hz
      (by decide : 4≤7) (Nat.dvd_refl _)
    omega
  have := h.spread.cancel (Nat.mul_pos (by omega : 0<q) (by omega : 0<r)) hu hv (by omega)
    (by decide : 4≤7) (Nat.dvd_refl _)
  omega

theorem SevenSet.unique (h : SevenSet x) (hd : Removed 7 x d) (hy : Removed 7 x y)
    (hz : Removed 7 x z) (ht : Removed 7 x t) (hi : d<y) (hj : y<z) (hk : z<t)
    (hl : ¬14*d+100≤y) : 14*z+100≤t := by
  apply Nat.le_of_not_lt
  intro he
  have ha := (h.split hd hy hi).2.resolve_right hl
  have hb := (h.split hz ht hk).2.resolve_right (by omega)
  obtain ⟨s,hs,_,h₁⟩ := hd
  obtain ⟨r,hr,_,h₂⟩ := hy
  obtain ⟨q,hq,_,h₃⟩ := hz
  obtain ⟨p,hp,_,h₄⟩ := ht
  have cmp (a b u v) (h₅ : x=a*u) (h₆ : x=b*v) (h₇ : u<v) : b<a := by
    have hv : 0<b := Nat.pos_of_mul_pos_right (by rw [←h₆];exact h.pos : 0<b*v)
    have := Nat.mul_lt_mul_of_pos_left h₇ hv
    exact Nat.lt_of_mul_lt_mul_right (by omega : b*u<a*u)
  have ratio (a b u v) (h₅ : x=a*u) (h₆ : x=b*v) (h₇ : 2*v≤7*u) : 2*a≤7*b := by
    have hv : 0<u := Nat.pos_of_mul_pos_left (by rw [←h₅];exact h.pos : 0<a*u)
    have := Nat.mul_le_mul_left b h₇
    rw [Nat.mul_left_comm,Nat.mul_left_comm b 7] at this
    apply Nat.le_of_mul_le_mul_right _ hv
    rw [Nat.mul_assoc,Nat.mul_assoc 7]
    omega
  exact h.cross ⟨hp,_,h₄⟩ ⟨hq,_,h₃⟩ ⟨hr,_,h₂⟩ ⟨hs,_,h₁⟩
    (cmp _ _ _ _ h₃ h₄ hk) (cmp _ _ _ _ h₂ h₃ hj) (cmp _ _ _ _ h₁ h₂ hi)
    (ratio _ _ _ _ h₃ h₄ hb) (ratio _ _ _ _ h₁ h₂ ha)

end A211384Rounding
#print axioms A211384Rounding.SevenSet.cross
#print axioms A211384Rounding.SevenSet.unique
