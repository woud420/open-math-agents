import A211384DilationHalf

/-!
# An earlier occurrence of an extra power in the single-prime branch
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y p q j h C : ℕ}

theorem single_half (hu : Bad (y*p)) (hy : 26≤y) (hc : ¬y.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : y<p) (hmin : ¬Earlier (y*p))
    (hg : mult y p*incrementAt y≤a y)
    (hq : q.Prime) (hx : a p=q^j) :
    ∃ d, 2≤d ∧ 2*d<y ∧ ¬d∣y ∧ ¬d∣p-1 ∧ ¬d∣y*p-1 ∧
      q*incrementAt y∣a d ∧ q∣a d/M d := by
  obtain ⟨hgcd,_,_,hqp,_⟩ := single_prime hu hy hc hp hp' hl hmin hg hq hx
  have h₀ : 1 < incrementAt y := by
    by_contra! hh
    have hy' := increasing (show y-1<y by omega)
    have h₁ : y<y*p := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<y)
    exact hmin ⟨y,h₁,by omega,hc,by omega,by omega,by unfold incrementAt at hh;omega⟩
  have h₁ := OMA.A211384.prime_increment p hp hp'
  have h₂ : incrementAt p*incrementAt y=incrementAt y := by
    rw [show incrementAt p=1 by unfold incrementAt;omega,one_mul]
  have h₃ : LightPair p y := by
    refine ⟨by omega,by omega,by rwa [h₂],?_⟩
    rw [h₂,mul_comm p y,mult_eq y p,←mul_assoc,mul_comm (a p),mul_comm _ (mult y p)]
    exact Nat.mul_le_mul_right _ hg
  obtain ⟨i,hi,hr⟩ := h₃.first_row hl.le
  rw [h₂] at hr
  obtain ⟨_,d,hd⟩ := hr.column (.inl rfl)
  have h₄ : incrementAt y∣a p := (dvd_mul_left ..).trans hqp
  obtain ⟨hqd,_,hqm⟩ := hd.power (Nat.gcd_dvd_left ..) h₄ hq hx
  have h₅ : q∣a d := (dvd_mul_right ..).trans hqd
  have h₆ : q∣a p := (dvd_mul_right ..).trans hqp
  refine ⟨d,hd.base,hd.half.trans_lt hi,?_,?_,?_,hqd,hqm⟩
  · intro h
    apply hd.missing_factor
    change (a d).gcd (a p) ∣ a y-a (y-1)
    rw [←hgcd]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (term_dvd h)) (Nat.gcd_dvd_right ..)
  · intro h
    have hh := Nat.dvd_sub h₆ (h₅.trans (term_dvd h))
    rw [h₁,Nat.add_sub_cancel_left] at hh
    exact hq.not_dvd_one hh
  intro h
  have hh := Nat.dvd_sub (h₆.trans (term_dvd (dvd_mul_left p y))) (h₅.trans (term_dvd h))
  rw [hu.2.2.2.2,Nat.add_sub_cancel_left] at hh
  exact hq.not_dvd_one hh

theorem single_half_descent (hu : Bad (y*p)) (hy : 26≤y) (hc : ¬y.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : y<p)
    (hy' : h∣a (y-1)) (hz : h∣a (p-1)) (hn : h∣a (y*p-1))
    (hc' : 0<C) (hv : a y∣C*mult y p)
    (hs : C*mult y p*incrementAt y<a y*(C+h))
    (hq : q.Prime) (hx : a p=q^j)
    (hw : a ((y-1)/2)<q*incrementAt y) :
    Earlier (y*p) := by
  by_contra hmin
  have h₀ := (offset_split hu (by omega) hp hp' hy' hz hn hc' hv).resolve_right hs.not_ge
  obtain ⟨d,hd,hl',_,_,_,hqd,_⟩ := single_half hu hy hc hp hp' hl hmin h₀ hq hx
  exact hw.not_ge ((Nat.le_of_dvd (pos d (by omega)) hqd).trans
    (increasing.monotone (by omega)))

end A211384Global
#print axioms A211384Global.single_half
#print axioms A211384Global.single_half_descent
