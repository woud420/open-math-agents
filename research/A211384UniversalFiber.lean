import A211384ScaleTwoFactors
import A211384ScaleLow
import A211384ScaleBalance

/-!
# Changes in multipliers at divisors of an arbitrary cofactor

At a unit step x the multipliers Q_i(t)=a(it)/a(t) for t=x−1,x
satisfy an extra divisibility rule. If they agree for i, both
are multiples of a(i). At the first change among the divisors of
k both multipliers are multiples of M(i), and the difference
is at least M(i). The cost propagates to k by a factor of k/i.
-/
namespace A211384Universal.Fiber
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {i j k p x y : ℕ}

theorem fixed (hx : a x=a y+1) (h : mult i x=mult i y) :
    a i ∣ mult i x := by
  have h₀ := Nat.dvd_sub (term_dvd (dvd_mul_right i x)) (term_dvd (dvd_mul_right i y))
  rwa [mult_eq i x,mult_eq i y,←h,hx,mul_add,mul_one,Nat.add_sub_cancel_left] at h₀

theorem before_change (hx : a x=a y+1) (hx' : 0<x) (hy' : 0<y)
    (h : ∀ j, j∣ i → j< i → mult j x=mult j y) :
    M i∣mult i x ∧ M i∣mult i y := by
  constructor <;> apply Finset.lcm_dvd <;> intro j hj <;>
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hj
  · exact (fixed hx (h j hd hl)).trans (multiplier_dvd hx' hd)
  have h₀ := fixed hx (h j hd hl)
  rw [h j hd hl] at h₀
  exact h₀.trans (multiplier_dvd hy' hd)

theorem rise (hx : a x=a (x-1)+1) (hx' : 2≤x) (hi : 2≤ i)
    (hu : mult i x ≤ a x) :
    mult i (x-1) ≤ mult i x := by
  have h₀ := increasing (show i*(x-1)< i*x-1 by
    have := Nat.le_mul_of_pos_right i (by omega : 0<x)
    rw [Nat.mul_sub,mul_one];omega)
  have h₁ := increasing (show i*x-1< i*x by
    have := Nat.le_mul_of_pos_right i (by omega : 0<x)
    omega)
  by_contra! h
  have h₂ := Nat.mul_le_mul_right (a (x-1))
    (show mult i x+1 ≤ mult i (x-1) by omega)
  rw [add_mul,one_mul,←mult_eq] at h₂
  rw [mult_eq i x,hx,mul_add,mul_one] at h₁
  omega

theorem propagate (hx : 0<x) (hi : 0< i) (h : i∣k) :
    k/i * mult i x ≤ mult k x := by
  have h₀ := Nat.mul_le_mul_right (a (i*x))
    (mult_lower (Nat.mul_pos hi hx) (k/i))
  rw [←mult_eq,←mul_assoc,Nat.div_mul_cancel h,mult_eq k x,mult_eq i x,←mul_assoc] at h₀
  exact Nat.le_of_mul_le_mul_right h₀ (pos x hx)

theorem mult_one (hx : 0<x) : mult 1 x=1 := by
  have h := mult_eq 1 x
  rw [one_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (pos x hx) (by rw [one_mul];exact h.symm)

theorem first_change (hx : a x=a (x-1)+1) (hx' : 2≤x)
    (hu : mult k x ≤ a x) (h : mult k (x-1)≠mult k x) :
    ∃ i, i∣k ∧ 2≤ i ∧
      (∀ j, j∣ i → j< i → mult j x=mult j (x-1)) ∧
      M i∣mult i x ∧ M i∣mult i (x-1) ∧
      mult i (x-1)+M i ≤ mult i x := by
  classical
  have hk : 0< k := by
    by_contra! h'
    simp [mult,show k=0 by omega,show a 0=0 by decide] at h
  have hs : ∃ i, i∣k ∧ mult i x≠mult i (x-1) := ⟨k,dvd_rfl,h.symm⟩
  let i := Nat.find hs
  have hi : i∣k ∧ mult i x≠mult i (x-1) := Nat.find_spec hs
  have hi' := Nat.pos_of_dvd_of_pos hi.1 hk
  have hi'' : 2≤ i := by
    by_contra! h'
    exact hi.2 (by rw [show i=1 by omega,mult_one (by omega : 0<x),mult_one (by omega)])
  have hf : ∀ j, j∣ i → j< i → mult j x=mult j (x-1) := by
    intro j hj hl
    by_contra h'
    exact hl.not_ge (Nat.find_min' hs ⟨hj.trans hi.1,h'⟩)
  obtain ⟨hd,hd'⟩ := before_change hx (by omega) (by omega) hf
  have hl : mult i x≤a x :=
    ((mult_increasing (by omega : 0<x)).monotone (Nat.le_of_dvd hk hi.1)).trans hu
  have ht := lt_of_le_of_ne (rise hx hx' hi'' hl) hi.2.symm
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) (Nat.dvd_sub hd hd')
  exact ⟨i,hi.1,hi'',hf,hd,hd',by omega⟩

theorem lcm_pair (hx : a x=a y+1) :
    a i ∣ (mult i x).lcm (mult i y) := by
  let L := (mult i x).lcm (mult i y)
  have h₀ : a i ∣ L*a x := by
    refine (term_dvd (dvd_mul_right i x)).trans ?_
    rw [mult_eq];exact mul_dvd_mul (Nat.dvd_lcm_left ..) dvd_rfl
  have h₁ : a i ∣ L*a y := by
    refine (term_dvd (dvd_mul_right i y)).trans ?_
    rw [mult_eq];exact mul_dvd_mul (Nat.dvd_lcm_right ..) dvd_rfl
  have h₂ := Nat.dvd_sub h₀ h₁
  rwa [hx,mul_add,mul_one,Nat.add_sub_cancel_left] at h₂

theorem ratio_multiple (hp : 3≤p) (hp' : p.Prime) (hk : 0< k) (hi : i∣k) :
    (mult i p).gcd (mult i (p-1)) ∣ rowRatio k p := by
  have h₀ := OMA.A211384.prime_increment _ hp hp'
  have h₁ := Nat.dvd_gcd ((Nat.gcd_dvd_left _ (mult i (p-1))).trans
    (multiplier_dvd hp'.pos hi)) ((Nat.gcd_dvd_right (mult i p) _).trans
    (multiplier_dvd (by omega : 0<p-1) hi))
  apply Nat.dvd_of_mul_dvd_mul_right (pos _ hk)
  have h₂ := Nat.mul_dvd_mul h₁ (lcm_pair (i:=k) h₀)
  rwa [Nat.gcd_mul_lcm,←row_identity hp hp'] at h₂

theorem common_bound (hp : 3≤p) (hp' : p.Prime) (hk : 2≤k) (hl : k<p)
    (hh : 2≤a k-a (k-1)) (hg : mult k p*(a k-a (k-1))≤a k)
    (hi : i∣k) (hx : mult i p=mult i (p-1)) :
    a i*(a k-a (k-1))^2<a k := by
  have h₀ := ratio_multiple hp hp' (by omega) hi
  rw [←hx,Nat.gcd_self] at h₀
  have h₁ := Nat.le_of_dvd (row_pos hp hp' (by omega : 0< k))
    ((fixed (OMA.A211384.prime_increment p hp hp') hx).trans h₀)
  exact (Nat.mul_le_mul_right _ h₁).trans_lt (row_bound hp hp' hk hl hh hg).2.2

theorem tight_bound {f : ℕ}
    (hp : 3≤p) (hp' : p.Prime) (hk : 2≤k) (hl : k<p)
    (hh : 2≤a k-a (k-1)) (hg : mult k p*(a k-a (k-1))≤a k)
    (hd : f∣mult k p) (he : f∣mult k (p-1)) :
    let G := a k-a (k-1)
    let R := rowRatio k p
    R*G+f ≤ mult k p ∧ R*G^2+f*G ≤ a k ∧ f*G*(G+1) ≤ a k := by
  intro G R
  have h₀ := ratio_multiple hp hp' (by omega : 0< k) (dvd_refl k)
  have h₁ := (Nat.dvd_gcd hd he).trans h₀
  have h₂ := row_pos hp hp' (by omega : 0< k)
  have h₃ := (row_bound hp hp' hk hl hh hg).2.1
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃)
    (Nat.dvd_sub hd (dvd_mul_of_dvd_left h₁ _))
  change mult k p*G≤a k at hg
  change f ≤ mult k p-R*G at h₄
  have h₅ : R*G+f ≤ mult k p := by
    change R*G< mult k p at h₃
    omega
  have h₆ := (Nat.mul_le_mul_right G h₅).trans hg
  rw [add_mul,mul_assoc,←sq] at h₆
  have h₇ := Nat.le_of_dvd h₂ h₁
  refine ⟨h₅,h₆,?_⟩
  rw [mul_add,mul_one,mul_assoc,←sq]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₇) _).trans h₆

theorem lower_change (hp : 3≤p) (hp' : p.Prime) (hk : 2≤k) (hl : k<p)
    (hh : 2≤a k-a (k-1)) (hg : mult k p*(a k-a (k-1))≤a k)
    (hi : i∣k)
    (hs : a k < a i*(a k-a (k-1))*(a k-a (k-1)+1)) :
    mult i (p-1)< mult i p := by
  have hx := OMA.A211384.prime_increment p hp hp'
  have h₀ := Nat.pos_of_dvd_of_pos hi (by omega : 0< k)
  have h₁ : mult i p ≠ mult i (p-1) := by
    intro he
    have h₂ := fixed hx he
    have h₃ := h₂.trans (multiplier_dvd hp'.pos hi)
    rw [he] at h₂
    exact hs.not_ge (tight_bound hp hp' hk hl hh hg h₃
      (h₂.trans (multiplier_dvd (by omega) hi))).2.2
  have h₂ : 2≤ i := by
    by_contra! h'
    exact h₁ (by rw [show i=1 by omega,mult_one hp'.pos,mult_one (by omega)])
  have h₃ := (Nat.mul_le_mul_left _ hh).trans hg
  rw [mul_two] at h₃
  have h₄ : mult i p ≤ a p :=
    ((mult_increasing hp'.pos).monotone (Nat.le_of_dvd (by omega : 0< k) hi)).trans
      ((show mult k p≤a k by omega).trans (increasing.monotone hl.le))
  exact lt_of_le_of_ne (rise hx (by omega) h₂ h₄) h₁.symm

theorem missing_change (hp : 3≤p) (hp' : p.Prime) (hk : 2≤k) (hl : k<p)
    (hh : 2≤a k-a (k-1)) (hg : mult k p*(a k-a (k-1))≤a k)
    (hs : a k < M k*(a k-a (k-1))*(a k-a (k-1)+1)) :
    ∃ i, i∣k ∧ i< k ∧ mult i p ≠ mult i (p-1) := by
  by_contra! h
  have hx := OMA.A211384.prime_increment p hp hp'
  obtain ⟨hd,he⟩ := before_change hx hp'.pos (by omega) h
  exact hs.not_ge (tight_bound hp hp' hk hl hh hg hd he).2.2

theorem multiple_descent {C h f : ℕ}
    (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : k<p)
    (hy : h∣a (k-1)) (hz : h∣a (p-1)) (hn : h∣a (k*p-1))
    (hc' : 0<C) (hv : a k∣C*mult k p)
    (hs : C*mult k p*(a k-a (k-1))<a k*(C+h))
    (hd : f∣mult k p) (he : f∣mult k (p-1))
    (ht : a k < f*(a k-a (k-1))*(a k-a (k-1)+1)) :
    Bad k ∧ Earlier (k*p) := by
  have hg := (offset_split hu (by omega) hp hp' hy hz hn hc' hv).resolve_right hs.not_ge
  have h₀ := increasing (show k-1< k by omega)
  have h₁ : a k=a (k-1)+1 := by
    by_contra! h
    exact ht.not_ge (tight_bound hp hp' (by omega) hl (by omega) hg hd he).2.2
  have hb : Bad k := ⟨by omega,hc,by omega,by omega,h₁⟩
  have ht : k< k*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<p by omega) (show 0< k by omega)
  exact ⟨hb,k,ht,hb⟩

end A211384Universal.Fiber
#print axioms A211384Universal.Fiber.first_change
#print axioms A211384Universal.Fiber.ratio_multiple
#print axioms A211384Universal.Fiber.lower_change
#print axioms A211384Universal.Fiber.missing_change
#print axioms A211384Universal.Fiber.multiple_descent
