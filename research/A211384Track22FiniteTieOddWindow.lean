import A211384Track22FiniteTieOddWeight

/-!
# A large modulus between 21x and 42x
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_odd_two (hp : IsPrime p) (hq : IsPrime q) (hl : p<q) (hx : 0<x)
    (hc : ¬ThreeDistinct (p*(q*x))) (hy : 192≤y) (he : p*(q*x)≤42*y) :
    8*(p*(q*x))*modulus (p*(q*x))≤a (21*y)*a (14*y)*a (10*y) := by
  have hp' := hp.large
  have hq' := hq.large
  have hu := Nat.mul_pos (by omega : 0<q) hx
  have hw := Nat.mul_pos (by omega : 0<p) hx
  have hm := Nat.le_of_dvd (pair_pos (by omega) (by omega) hx)
    (offset_cover_pair hp hq (by exact all_or_extra hp hq (by omega) hc))
  have h₁ := small_scale hu hp' (by omega : p*(q*x)≤2*(21*y))
  have h₂ := corner_third hw (by omega : 3≤q)
    (by rw [Nat.mul_left_comm];omega : q*(p*x)≤3*(14*y))
  have h₃ : 120*x≤a (10*y)*Nat.gcd (a (p*x)) (a (q*x)) := by
    have hh : x≤a x := by
      by_cases h : x=1
      · subst x;decide
      exact Nat.le_of_lt (above (by omega))
    have ha := term_mono (by omega : 18≤10*y)
    rw [show a 18=120 by decide] at ha
    exact Nat.mul_le_mul ha (Nat.le_trans hh (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (positive hw))
      (Nat.dvd_gcd (divides (Nat.dvd_mul_left ..)) (divides (Nat.dvd_mul_left ..)))))
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂)
    (Nat.le_refl (Nat.gcd (a (p*x)) (a (q*x))))
  have h₆ := Nat.le_of_eq (Nat.gcd_mul_lcm (a (p*x)) (a (q*x)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_left (a (q*x)) (positive hw))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<15)
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul h₃ hm)
    (Nat.le_refl (p*q*Nat.gcd (a (p*x)) (a (q*x))))
  unfold L at h₅
  rw [show 120=15*8 by decide] at h₅
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ ?_)
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_left (a (10*y)*(p*q*Nat.gcd (a (p*x)) (a (q*x)))) h₆) ?_)
  rw [show 15=3*5 by decide]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (a (10*y)) h₄) (Nat.le_of_eq (by ac_rfl)))

theorem Prior.tie_odd_four (h : Prior n) (hy : 192≤y) (hn : 42*y<n)
    (hd : 21*y<d) (he : d≤42*y)
    (hu : a (21*y)*a (14*y)*a (10*y)<8*d*modulus d) : SmallFour d := by
  by_contra ho
  by_cases ht : ThreeDistinct d
  · obtain ⟨p,q,r,x,hp,hq,hr,hl,hk,hx,hc,rfl⟩ :=
      three_without_four (by omega) ht ho
    exact Nat.not_lt_of_ge (h.tie_odd_triple hp hq hr hl hk hx hc hn hy hd he) hu
  rcases one_or_two (by omega : 1<d) with ⟨p,x,hp,hx,rfl,hc⟩|⟨p,q,x,hp,hq,hl,hx,rfl⟩
  · have hh := Nat.mul_le_mul_right x hp.large
    have ha := above (by omega : 1<14*y)
    have hb := above (by omega : 1<10*y)
    have hw := Nat.mul_le_mul (by omega : 14*y≤a (14*y)) (by omega : 24≤a (10*y))
    rw [Nat.mul_comm _ 24] at hw
    rw [←pitch hp.large hx,modulus_repeated hp hx hc,Nat.one_mul,Nat.mul_comm (8*_)] at hu
    rw [Nat.mul_assoc] at hu
    exact Nat.not_lt_of_ge (Nat.mul_le_mul (term_mono (by omega)) (by omega)) hu
  exact Nat.not_lt_of_ge (tie_odd_two hp hq hl hx ht hy he) hu

theorem tie_odd_modulus (hy : 192≤y)
    (hu : a (21*y)*a (14*y)*a (10*y)<2*a (42*y)) :
    ∃ d, 21*y<d ∧ d≤42*y ∧ a (21*y)*a (14*y)*a (10*y)<8*d*modulus d := by
  by_contra hh
  let c := a (21*y)*a (14*y)*a (10*y)
  have ht := small_linear (by omega : 2≤21*y) (by omega : 21*y≤42*y)
    (b:=8*(21*y)) (c:=c) fun d hd he=>Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.le_of_lt hd)))
      (Nat.le_of_not_lt fun hv=>hh ⟨d,hd,he,hv⟩)
  have hb := above (by omega : 1<14*y)
  have ha := Nat.le_trans (by omega : 8≤a (14*y))
    (Nat.le_mul_of_pos_right _ (positive (by omega : 0<10*y)))
  have hw := Nat.mul_le_mul_left (a (21*y)) ha
  rw [Nat.mul_comm _ 8,←Nat.mul_assoc (a (21*y))] at hw
  have hv := Nat.mul_lt_mul_of_pos_left hu (by omega : 0<21*y)
  have hs := Nat.mul_le_mul_left (21*y) hw
  rw [Nat.mul_left_comm _ 8] at hs
  rw [Nat.mul_left_comm _ 2] at hv
  unfold c at ht
  rw [show 42*y-21*y=21*y by omega, Nat.mul_assoc 8,Nat.mul_assoc 8] at ht
  omega

end A211384Rounding
#print axioms A211384Rounding.tie_odd_two
#print axioms A211384Rounding.Prior.tie_odd_four
#print axioms A211384Rounding.tie_odd_modulus
