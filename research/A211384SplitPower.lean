import A211384SplitCarry

/-!
# A prime power in the normalized predecessor must meet the half term

If 33H≤F and V is coprime to E, the three possible pairs (t,H)
give products of two coprime nonunits. This applies at every size
and does not require any factorization assumption on a(p²).
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem nonpower {x y r e : ℕ} (hr : r.Prime) (hx : 1<x) (hy : 1<y)
    (hc : x.Coprime y) (h : x*y=r^e) : False := by
  have hf {d : ℕ} (hd : 1<d) (h' : d∣r^e) : r∣d := by
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp h'
    rw [hi]
    exact dvd_pow_self _ (by rintro rfl;rw [pow_zero] at hi;omega)
  have h₁ := hf hx (by rw [←h];exact dvd_mul_right ..)
  have h₂ := hf hy (by rw [←h];exact dvd_mul_left ..)
  exact hr.not_dvd_one (hc ▸ (Nat.dvd_gcd h₁ h₂) : r∣1)

theorem carry_power {F t X u H r e : ℕ} (hr : r.Prime)
    (ht : 0<t) (hh : 0<H) (hF : 33*H≤F)
    (hx : X=t*(F+1)*F+1) (hu : 3*(u-1)=t*F) (hd : u∣X*H+1)
    (hf : 12∣F) (h : X*H+1=r^e) : False := by
  rcases small_carry ht hh hF hx hu hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact nonpower (x:=5*F+2) (y:=5*F+2+1) (e:=e) hr (by omega) (by omega)
      (by rw [Nat.coprime_self_add_right];simp) (by rw [←h,hx];ring)
  · exact nonpower (x:=3) (y:=(2*F+1)^2) (e:=e) hr (by decide)
      (one_lt_pow₀ (by omega) (by decide))
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_right _)
      (by rw [←h,hx];ring)
  exact nonpower (x:=3*F+1) (y:=3*F+1+1) (e:=e) hr (by omega) (by omega)
    (by rw [Nat.coprime_self_add_right];simp) (by rw [←h,hx];ring)

theorem shares_half {p q H r e : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) (hv : a (p^2-1)=a (p-1)*(a p*H+1))
    (hh : 0<H) (hF : 33*H≤a (q-1)) (hr : r.Prime) (h : a p*H+1=r^e) :
    r∣a q := by
  by_contra hc
  have h₀ : (a q).Coprime (a p*H+1) := by
    rw [h];exact (hr.coprime_iff_not_dvd.mpr hc).symm.pow_right _
  obtain ⟨_,u,hd,_,hl,hy,t,ht⟩ := odd_structure hp hq hq₅ he hv h₀
  obtain ⟨hf,hg⟩ := pair_six hp hq hq₅ he
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : 0<t := Nat.pos_of_mul_pos_left (show 0<a (q-1)*t by omega)
  have h₂ : a p=t*(a (q-1)+1)*a (q-1)+1 := by
    have h₄ : 3*(u-1)+3=3*u := by omega
    have h₅ := congrArg (a q*·) h₄
    rw [mul_add] at h₅
    rw [hx,←hg]
    nlinarith only [h₅,hy,congrArg (a q*·) ht]
  exact carry_power hr h₁ hh hF h₂ (ht.trans (mul_comm ..)) hd hf h

#print axioms shares_half
end A211384Split
