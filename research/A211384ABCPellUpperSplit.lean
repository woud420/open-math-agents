import A211384ABCPellUpperNormBound

/-!
# Splitting the factors of r³+1 at an upper cube

Lifting the tangent congruence at (0,−1) gives a bound on g=gcd(m,r+1)
of the form g⁵ ≤ N⁹⁶⁰ m². The residual factor m/g is
supported on primes congruent to 1 modulo 6 when r³ ≡ 1 modulo 3.
-/

namespace A211384ABC
namespace UpperSlope

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000

theorem common_limit {N d j m r g h t : ℕ}
    (hn : 100≤N) (hm : 0<m) (hd : 0<d) (hd' : d≤N)
    (hj : 0<j) (hj' : j≤N) (hg : 0<g) (hh : m=g*h) (ht : r+1=g*t)
    (he : j*r^3+4*d*m^2+j=2*d*m^3+(j+d)*m) :
    g^3≤N^960*h^2 := by
  have hn₀ : 0<N := by omega
  have h₂ : r^3≤4*N*m^3 := calc
    _ ≤ j*r^3 := Nat.le_mul_of_pos_left _ hj
    _ ≤ 2*d*m^3+(j+d)*m := by omega
    _ ≤ 2*N*m^3+(2*N)*m^3 := by
      have := Nat.le_self_pow (by decide : 3≠0) m
      gcongr
      omega
    _ = _ := by ring
  have h₃ : r≤N*m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    rw [mul_pow]
    exact h₂.trans (Nat.mul_le_mul_right _ (by
      rw [pow_succ N 2];gcongr;nlinarith))
  have h₄ : t≤2*N*h := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [←ht,show g*(2*N*h) = 2*(N*(g*h)) by ring,←hh]
    nlinarith
  have hh₀ : 0<h := Nat.pos_of_mul_pos_left (by omega : 0<g*h)
  zify at hn hm hd hd' hj hj' hg hh ht he h₄ hh₀ ⊢
  let q := (2*(d:ℤ)*h^3-j*t^3)*g-(4*(d:ℤ)*h^2-3*j*t^2)
  let x := 3*(j:ℤ)*t
  let p := 3*(j:ℤ)
  let a := (d+j:ℤ)
  let b := 12*(d:ℤ)*j-a^2
  let M := 54*(d:ℤ)*j^2
  let L := (N:ℤ)^5
  have hq : x-a*h=q*g := by
    unfold x a q
    apply mul_left_cancel₀ hg.ne'
    rw [hh,show (r:ℤ)=g*t-1 by omega] at he
    linear_combination he
  have hc : g*(M*h^3-x^3)=3*p*(b*h^2+p*q-2*a*h*(x-a*h)-(x-a*h)^2) := by
    unfold M x p b a q
    ring
  have hN₀ : (N:ℤ)≤L := le_self_pow₀ (by omega) (by decide)
  have hpa : 0≤a := by unfold a;positivity
  have ha : a≤2*(N:ℤ) := by unfold a;omega
  have hN₂ : 62*(N:ℤ)^3 ≤ L := by
    unfold L
    rw [show (N:ℤ)^5=N^2*N^3 by ring]
    gcongr
    nlinarith
  have hN₃ : (N:ℤ)^2 ≤ (N:ℤ)^3 := pow_le_pow_right₀ (by omega) (by decide)
  have hN₄ : (N:ℤ)≤(N:ℤ)^3 := le_self_pow₀ (by omega) (by decide)
  have hb : |b|≤L := by
    have h₅ : 0≤12*(d:ℤ)*j := by positivity
    have h₆ : 12*(d:ℤ)*j ≤12*N^2 := by rw [sq,mul_assoc];gcongr
    have h₇ := pow_le_pow_left₀ hpa ha 2
    unfold b
    rw [abs_le]
    constructor <;> nlinarith only [hN₂,hN₃,h₅,h₆,h₇,sq_nonneg a,show 0≤(N:ℤ)^2 by positivity]
  have hM₀ : 0≤M := by unfold M;positivity
  have hM : M≤L := by
    have h₅ : M≤54*(N:ℤ)^3 := by unfold M;rw [pow_succ' (N:ℤ) 2,mul_assoc];gcongr
    omega
  have hz : |M-a^3|≤L := by
    rw [abs_le]
    have := pow_le_pow_left₀ hpa ha 3
    constructor <;> nlinarith only [this,hN₂,hM₀,hM,show 0≤a^3 by positivity,
      show 0≤(N:ℤ)^3 by positivity]
  have hx : x≤L*h := calc
    _ ≤ 3*(N:ℤ)*(2*N*h) := by unfold x;gcongr
    _ = 6*N^2*h := by ring
    _ ≤ _ := by gcongr;omega
  have h₅ := chart_bound (hn.trans hN₀) hg hh₀ (by unfold p;positivity) (by unfold p;omega)
    hpa (by omega) hb hM₀ hM hz (by unfold x;positivity) hx hq hc (tangent_norm hd hj)
  unfold L at h₅
  rw [←pow_mul] at h₅
  exact h₅

theorem sixth_prime {r p : ℕ} (hp : p.Prime)
    (hr : 3∣r^3+2)
    (hh : p∣r^2-r+1) : p%6=1 := by
  have hr₀ : r≤r^2 := Nat.le_self_pow (by decide) r
  have hc : (r^2-r+1)*(r+1)=r^3+1 := by
    nlinarith only [Nat.sub_add_cancel hr₀,Nat.mul_le_mul_right (r+1)
      (Nat.sub_add_cancel hr₀).le,Nat.mul_le_mul_right (r+1) (Nat.sub_add_cancel hr₀).ge]
  have h₀ : p∣r^3+1 := by rw [←hc];exact dvd_mul_of_dvd_left hh _
  have hp₀ : p≠3 := by intro h;subst p;omega
  have : Fact p.Prime := ⟨hp⟩
  have h₁ : (-(r:ZMod p))^3=1 := by
    have h := (ZMod.natCast_eq_zero_iff ..).mpr h₀
    push_cast at h
    linear_combination -h
  have h₂ : -(r:ZMod p)≠1 := by
    intro h
    have h₃ := (ZMod.natCast_eq_zero_iff ..).mpr hh
    rw [Nat.cast_add,Nat.cast_sub hr₀,Nat.cast_pow,Nat.cast_one] at h₃
    rw [show (r:ZMod p) = -1 by linear_combination -h] at h₃
    have h₄ : p∣3 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast;linear_combination h₃)
    exact hp₀ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h₄)
  have h₃ : -(r:ZMod p)≠0 := by intro h;rw [h,zero_pow (by decide)] at h₁;exact zero_ne_one h₁
  have h₄ := orderOf_dvd_iff_pow_eq_one.mpr h₁
  have ho : orderOf (-(r:ZMod p)) = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp h₄ with h|h
    · exact False.elim (h₂ (orderOf_eq_one_iff.mp h))
    exact h
  have h₅ := ZMod.orderOf_dvd_card_sub_one h₃
  rw [ho] at h₅
  have hp₁ := hp.two_le
  have hp₂ := hp.odd_of_ne_two (by omega)
  obtain ⟨z,hz⟩ := hp₂
  omega

end UpperSlope

open UpperSlope

theorem slope_split {N d j m r H I c : ℕ}
    (hn : 100≤N) (hN : N^1000000≤m) (hd : 0<d) (hd' : d≤N)
    (hj : 0<j) (hj' : j≤N) (hr : 3∣r^3+2)
    (hH : r^3+1=m*H)
    (he : j*r^3+4*d*m^2+j=2*d*m^3+(j+d)*m)
    (hq : d*I*c^6+d*d*(2*m+1)=d*(d*((r^3+m)^2+m^2)+j)) :
    ∃ g h t : ℕ, g=m.gcd (r+1) ∧ m=g*h ∧ r+1=g*t ∧ h.Coprime t ∧
      g^5≤N^960*m^2 ∧ m^3≤N^960*h^5 ∧ h∣r^2-r+1 ∧ t∣H ∧
      (∀ p : ℕ, p.Prime → p∣h → p%6=1) ∧ I*c^6 ≡ j [MOD m] := by
  have hm : 0<m := (Nat.one_le_pow _ _ (by omega : 0<N)).trans hN
  let g := m.gcd (r+1)
  let h := m/g
  let t := (r+1)/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have hh : m=g*h := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have ht : r+1=g*t := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have hc : h.Coprime t := Nat.coprime_div_gcd_div_gcd hg
  have hlim := common_limit hn hm hd hd' hj hj' hg hh ht he
  have hb : g^5≤N^960*m^2 := by
    rw [hh]
    nlinarith only [Nat.mul_le_mul_left (g^2) hlim]
  have hb' : m^3≤N^960*h^5 := by
    rw [hh]
    nlinarith only [Nat.mul_le_mul_right (h^3) hlim]
  have hr₀ : r≤r^2 := Nat.le_self_pow (by decide) r
  have h₀ : (r^2-r+1)*(r+1)=r^3+1 := by
    nlinarith only [Nat.sub_add_cancel hr₀,Nat.mul_le_mul_right (r+1)
      (Nat.sub_add_cancel hr₀).le,Nat.mul_le_mul_right (r+1) (Nat.sub_add_cancel hr₀).ge]
  have h₁ : t*(r^2-r+1)=h*H := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [←mul_assoc,←ht,mul_comm,h₀,hH,←mul_assoc,←hh]
  have h₂ : h∣r^2-r+1 := hc.dvd_of_dvd_mul_left (by rw [h₁];exact dvd_mul_right ..)
  have h₃ : t∣H := hc.symm.dvd_of_dvd_mul_left (by rw [←h₁];exact dvd_mul_right ..)
  refine ⟨g,h,t,rfl,hh,ht,hc,hb,hb',h₂,h₃,
    fun p hp hp' => sixth_prime hp hr (hp'.trans h₂),?_⟩
  have h₄ : I*c^6+d*(2*m+1)=d*((r^3+m)^2+m^2)+j := by
    apply Nat.eq_of_mul_eq_mul_left hd
    linear_combination hq
  apply Nat.ModEq.symm
  apply Nat.modEq_iff_dvd.mpr
  zify at h₄ hH
  push_cast
  refine ⟨(d:ℤ)*(m*((H+1:ℤ)^2+1)-2*H-4),?_⟩
  linear_combination h₄+(d:ℤ)*(r^3+m+(m:ℤ)*(H+1)-1)*hH

end A211384ABC

#print axioms A211384ABC.slope_split
