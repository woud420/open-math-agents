import A211384CompositeLongGap

/-!
# The total gap from q to mp+1 in the mixed Pell option

The exceptional case r=4 requires m coprime to 6(p−1). In that
case the total gap has exponent at least 4/3, and otherwise
the gap already through mp has exponent at least 3/2.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2100000

variable {p q m r X Y : ℕ}

theorem cross_sqrt (hx : X=Y+1) (hr : 0<r) (hs : 4*Y+1+r ≤ 3*(r+1)^2) :
    Y^3 ≤ 3*(X*r)^2 := by
  have h₁ := Nat.pow_le_pow_left (show r+1≤2*r by omega) 2
  have h₂ : Y≤3*r^2 := by nlinarith only [h₁,hs,Nat.zero_le r]
  nlinarith only [Nat.mul_le_mul_right (Y^2) h₂,
    Nat.pow_le_pow_left (Nat.mul_le_mul_right r (show Y≤X by omega)) 2]

theorem four_restriction (hp : p.Prime) (hp₀ : 11≤p)
    (hq : q.Prime) (hm : q-1=m*(p-1)) (hm' : 2 ≤ m)
    (hZ : a q=a p*(4*a (p-1)+1))
    (hK : a (m*p)=a p*(4*a (p-1)+5)) :
    m.Coprime (6*(p-1)) ∧ a m∣4*a (p-1)+5 := by
  have h₀ := Nat.mul_le_mul_right (p-1) hm'
  have hh := OMA.A211384.prime_increment q (by omega) hq
  have hd : m∣q-1 := by rw [hm];exact dvd_mul_right ..
  have h₁ := (disjoint_terms hh (dvd_refl _) hd).symm
  rw [hZ] at h₁
  have h₂ := h₁.of_dvd_right (dvd_mul_right ..)
  have h₃ := term_dvd (dvd_mul_right m p)
  rw [hK] at h₃
  have h₄ := h₂.dvd_of_dvd_mul_left h₃
  refine ⟨Nat.Coprime.mul_right ?_ ?_,h₄⟩
  · have h₅ : 3∣a (p-1) := by
      obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
      exact (show 3∣a 2 by decide).trans (term_dvd (show 2∣p-1 by omega))
    rw [show 6=2*3 by decide]
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro he
      have h₆ := (show 3∣a 2 by decide).trans ((term_dvd he).trans h₄)
      omega
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro he
    have h₆ := (show 4∣a 3 by decide).trans ((term_dvd he).trans h₄)
    omega
  apply Nat.coprime_of_dvd
  intro d hd₀ hdm hdp
  have h₅ : a d ∣ 5 := (Nat.dvd_add_right
    (dvd_mul_of_dvd_right (term_dvd hdp) 4)).mp ((term_dvd hdm).trans h₄)
  have h₆ := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h₅
  have h₇ := increasing.monotone hd₀.two_le
  rw [show a 2=3 by decide] at h₇
  have h₈ : a d=5 := by omega
  have h₉ : d<4 := by
    by_contra! h
    have h₉ := increasing.monotone h
    rw [show a 4=6 by decide] at h₉
    omega
  have : 2≤d := hd₀.two_le
  interval_cases d <;> revert h₈ <;> decide

theorem long_gap (hp : p.Prime) (hp₀ : 101≤p)
    (hq : q.Prime) (hm : q-1=m*(p-1)) (hm' : 2 ≤ m)
    (hZ : a q=a p*(4*a (p-1)+1))
    (hA : a (p*q)=a p*(4*a (p-1)+1)^2)
    (hu : a (p*q)=a (p*q-1)+1) :
    (a (p-1)^3 ≤ 3*(a (m*p)-a q)^2) ∨
      (m.Coprime (6*(p-1)) ∧ a m∣4*a (p-1)+5 ∧
       a (p-1)^4 ≤ 250*(a (m*p+1)-a (m*p))^3) := by
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy := (show 100≤p-1 by omega).trans (increasing.id_le (p-1))
  obtain ⟨c,r,hc,hc',hr,_,hk,_,hr'⟩ := crossing_pell hx (by omega) rfl hm
    hm' (by omega) rfl hq hZ hA
  let D := a (m*p+1)-a (m*p)
  have hD : 0<D := Nat.sub_pos_of_lt (increasing (Nat.lt_succ_self _))
  have hd : m*p+1∣p*q-1 := by
    use p-1
    have h₀ : (m*p+1)*(p-1)+1=p*q := by
      have he : q=m*(p-1)+1 := by have := hq.pos;omega
      rw [he,add_mul,one_mul,mul_add,mul_one]
      rw [show m*p*(p-1)=p*(m*(p-1)) by ring]
      omega
    omega
  have hB : a (p*q-1)=a (p-1)*(4*a (p-1)+3)^2 := by
    have h₀ : a p*(4*a (p-1)+1)^2=a (p-1)*(4*a (p-1)+3)^2+1 := by rw [hx];ring
    omega
  obtain ⟨b,hb⟩ := term_dvd hd
  rw [hB] at hb
  have h₀ : a (m*p+1)=a p*(4*a (p-1)+1+r)+D := by
    rw [←hk]
    unfold D
    omega
  rw [h₀] at hb
  rcases hr' with hr'|hr'
  · right
    rw [hr',add_assoc _ 1 4,show 1+4=5 by decide] at hb hk
    obtain ⟨hc₁,hc₂⟩ := four_restriction hp (by omega) hq hm hm' hZ hk
    exact ⟨hc₁,hc₂,four_gap hx hy hD hb.symm⟩
  left
  rw [hk,hZ,mul_add,Nat.add_sub_cancel_left]
  exact cross_sqrt hx hr hr'

end A211384Composite

#print axioms A211384Composite.long_gap
