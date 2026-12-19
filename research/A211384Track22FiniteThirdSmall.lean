import A211384Track22FiniteThirdPay

/-!
# At least three prime factors with a reduced first endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem third_support (hi : 1<d) (hd : d≤3*u) (he : d≤2*v)
    (hn : u<n) (hb : ThirdPay n d b) (hu : a u*a v<b*modulus d) : ThreeDistinct d := by
  by_contra hc
  rcases one_or_two hi with ⟨p,y,hp,hy,rfl,hy'⟩|⟨p,q,y,hp,hq,hl,hy,rfl⟩
  · have hh := Nat.mul_le_mul_right y hp.large
    rw [←pitch hp.large hy,modulus_repeated hp hy hy',Nat.one_mul] at hu
    have h₁ := hb.2 u 1 (by decide) (by
      rw [one_pow,Nat.mul_one]
      exact Nat.le_trans hd (Nat.le_self_pow (by decide : 3≠0) _)) hn
    rw [show a 1=1 by decide,Nat.mul_one] at h₁
    exact Nat.not_lt_of_ge (Nat.mul_le_mul h₁ (term_mono (by omega))) hu
  exact Nat.not_lt_of_ge (shallow_pair hp hq hl hy hc hd he hn hb) hu

theorem third_twin (hx : 0<x) (hq : 3≤q) (hr : q<r)
    (hd : 2*(q*(r*x))≤3*u) (he : 2*(q*(r*x))≤2*v) (hn : u<n)
    (hb : ThirdPay n (2*(q*(r*x))) b) (hm :
      modulus (2*(q*(r*x)))*a (q*x)*a (r*x)≤a (q*(r*x))*a (2*(q*x))*a (2*(r*x))) :
    b≤a (q*x) ∨ b*modulus (2*(q*(r*x)))≤a u*a v := by
  have hy := Nat.le_mul_of_pos_right q hx
  by_cases hh : 2*(q*(r*x))≤(2*(q*x))^3
  · have hh' := Nat.mul_le_mul_right (q*x) (by omega : 2≤r)
    rw [Nat.mul_left_comm r q] at hh'
    exact .inl (hb.1.1 _ hh (by omega))
  right
  have hl := Nat.mul_le_mul_right (r*x) hq
  have hr' := Nat.le_mul_of_pos_right r hx
  have h₁ : (2*(q*x))^2≤r := by
    apply Nat.le_of_not_lt
    intro hf
    apply hh
    rw [show 2*(q*(r*x))=r*(2*(q*x)) by ac_rfl, Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt hf)
  have h₂ := Nat.mul_le_mul_left r (Nat.mul_le_mul h₁ h₁)
  rw [show r*((2*(q*x))^2*(2*(q*x))^2)=2*(q*(r*x))*(2*(q*x))^3 by ring,
    show r*(r*r)=r^3 by ring] at h₂
  have h₃ := hb.1.2 (r*x) (2*(q*x)) (by omega) (Nat.le_trans h₂
    (Nat.pow_le_pow_left (by omega : r≤2*(r*x)) 3)) (by omega)
  have ht := positive (by omega : 0<q*x)
  have h₄ := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ht)) hm
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<r*x))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₄)
  have ha := Nat.mul_le_mul (Nat.mul_le_mul (term_mono (by omega : 2*(r*x)≤u))
    (term_mono (by omega : q*(r*x)≤v))) h₃
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ha

end A211384Rounding
#print axioms A211384Rounding.third_support
#print axioms A211384Rounding.third_twin
