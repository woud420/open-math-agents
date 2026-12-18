import A211384Direct21Local

/-!
# An explicit earlier doubling decrease at a bad index

For an odd multiple kp next to an even 2e, let p=2j+1. The
denominators are reduced by their actual common divisors. When both
tests pass and the earlier terms have gcd greater than a(j), a
prime dividing k causes a strict decrease before the bad step.
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {j e : ℕ}

def denom (u x : ℕ) := u / Nat.gcd u x

theorem reduce (hu : 0<u) (x : ℕ) :
    0 < denom u x ∧ u∣denom u x*x := by
  have h : denom u x*Nat.gcd u x=u := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have h₀ : 0 < denom u x := Nat.pos_of_mul_pos_right (by rw [h];exact hu)
  have h₁ := Nat.mul_dvd_mul_left (denom u x) (Nat.gcd_dvd_right u x)
  rw [h] at h₁
  exact ⟨h₀,h₁⟩

def denominatorProduct (k p j e : ℕ) :=
  denom (mult k p) (a (k*j))*denom (mult 2 e) (a (2*j))

theorem forced (hn : Bad n) (hp : p.Prime) (hj : 2≤j) (hk : 2≤k)
    (h₀ : p=2*j+1)
    (h₁ : (n=k*p ∧ n-1=2*e) ∨ (n=2*e ∧ n-1=k*p))
    (h₂ : denominatorProduct k p j e≤ mult 2 e)
    (h₃ : denominatorProduct k p j e*(a e-a (k*j))≤ mult k p)
    (h₄ : a j<Nat.gcd (a (k*j)) (a (2*j))) :
    ∃ r s, Nat.Prime r ∧ r≠2 ∧ r*s∣k ∧ 1 < j*s ∧ 2*r*(j*s)<n ∧
      mult 2 (r*(j*s))< mult 2 (j*s) := by
  have h₅ : k*p=2*(k*j)+k := by rw [h₀];ring
  have hn' := hn.1
  have h₆ : k*j<e := by omega
  have h₇ := OMA.A211384.prime_increment p (by omega) hp
  rw [show p-1=2*j by omega] at h₇
  obtain ⟨ha,hx⟩ := reduce ((by omega : 0<k).trans_le (mult_lower hp.pos k)) (a (k*j))
  obtain ⟨hb,hy⟩ := reduce ((by decide : 0<2).trans_le (mult_lower (by omega : 0<e) 2)) (a (2*j))
  obtain ⟨u,v,hu,hv⟩ : ∃ u v, a (2*e)+v=a (k*p)+u ∧ (u=0 ∧ v=1 ∨ u=1 ∧ v=0) := by
    rcases h₁ with ⟨hn₁,hn₂⟩|⟨hn₁,hn₂⟩
    · exact ⟨0,1,by rw [←hn₂,←hn₁,hn.2.2.2.2,add_zero],by omega⟩
    exact ⟨1,0,by rw [←hn₂,←hn₁,hn.2.2.2.2,add_zero],by omega⟩
  rcases local_binary hj hk h₆ h₇ hu hv ha hb hx hy h₂ h₃ with
    ⟨r,s,hr,hs,ht,hh⟩|⟨_,_,_,_,hf,_⟩
  · have hs' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hs (by omega))
    have hs₀ := hj.trans (Nat.le_mul_of_pos_right _ hs')
    refine ⟨r,s,hr,?_,hs,hs₀,by omega,hh⟩
    intro hz
    subst r
    have h₈ : 2∣k := (dvd_mul_right ..).trans hs
    omega
  omega

end A211384Direct21
#print axioms A211384Direct21.forced
