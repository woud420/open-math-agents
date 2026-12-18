import A211384Track20Eight

/-!
# A distinct prime on each side of p, with the whole comparison dividing p²−1
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19.Aligned

def Across (p t : ℕ) : Prop :=
  ∃ r s z, r.Prime ∧ s.Prime ∧ r≠s ∧ r∣p-1 ∧ s∣p+1 ∧
    t∣z ∧ r*s*z∣p^2-1 ∧ mult r (s*z)< mult r z

theorem extract_pair (h : x.Coprime y)
    (h₀ : x*y*t=p^2-1) (h₁ : x∣p-1) (h₂ : y∣p+1)
    (hh : Cross x y t) : Across p t := by
  obtain ⟨r,s,u,v,hr,hs,hu,hv,hc⟩ := hh
  have hu' := (dvd_mul_right ..).trans hu
  have hv' := (dvd_mul_right ..).trans hv
  refine ⟨r,s,t*u*v,hr,hs,?_,hu'.trans h₁,hv'.trans h₂,
    dvd_mul_of_dvd_left (dvd_mul_right ..) _,?_,hc⟩
  · rintro rfl
    exact hr.not_dvd_one (by simpa [h.gcd_eq_one] using Nat.dvd_gcd hu' hv')
  rw [←h₀,show r*s*(t*u*v)=r*u*(s*v)*t by ring]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hu hv) _

theorem across_decrease (hp : 1<p) (ht : 1<t) (hc : Across p t) : Decrease (p^2) := by
  obtain ⟨r,s,z,hr,hs,hne,_,_,hz,hd,h⟩ := hc
  have h₀ := Nat.pow_le_pow_left (by omega : 2≤p) 2
  have h₁ := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd (by omega : 0<p^2-1))
  exact ⟨r,s,z,hr,hs,by omega,ht.trans_le (Nat.le_of_dvd h₁ hz),
    (Nat.le_of_dvd (by omega : 0<p^2-1) hd).trans_lt (by omega),h⟩

theorem small_scale (hp : p.Prime) (hp₀ : 11≤p) (hu : Bad (p^2))
    (hh : scale p≤3) : Across p 8 := by
  obtain ⟨x,y,hx,hy,h,h₀,h₁,h₂,hw⟩ := eight_split hp hp₀
  apply extract_pair h h₀ h₁ h₂
  by_contra he
  have h₃ := (eight_lower hp₀ hw).trans_le (side_product hx hy (by decide : 0<8) he)
  rw [h₀,(scale_eq hp (by omega) hu).2,show a 8=18 by decide,
    mul_left_comm 60,mul_comm _ 18,mul_left_comm 18] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_left h₃
  have h₅ := Nat.mul_le_mul_left (a p) hh
  have h₆ := increasing (by omega : 3<p)
  rw [show a 3=4 by decide] at h₆
  omega

theorem distinct_exact (hp : p.Prime) (ha : a (p^2)=a p^2) : Across p 8 := by
  have h₀ := prime_exact_large hp (by rw [←sq,←sq,ha])
  have h₁ := Nat.pow_le_pow_left h₀ 2
  have hu : Bad (p^2) := ⟨by omega,Nat.Prime.not_prime_pow (by decide),
    by omega,by omega,square_exact_unit hp (by omega) ha⟩
  have hp₀ : 11≤p := by
    by_contra! h
    exact bounded _ ((Nat.pow_le_pow_left (show p≤10 by omega) 2).trans (by decide)) hu
  have hh := hu.2.2.2.2
  rw [ha,(scale_eq hp (by omega) hu).2,OMA.A211384.prime_increment p (by omega) hp] at hh
  have h : scale p=1 := by
    apply Nat.eq_of_mul_eq_mul_left (pos _ (by omega : 0<p-1))
    apply Nat.eq_of_mul_eq_mul_left (pos p hp.pos)
    rw [OMA.A211384.prime_increment p (by omega) hp]
    nlinarith only [hh]
  exact small_scale hp hp₀ hu (by omega)

end A211384Track20
#print axioms A211384Track20.across_decrease
#print axioms A211384Track20.small_scale
#print axioms A211384Track20.distinct_exact
