import A211384CompositePellGap

/-!
# A large jump at the remaining mixed cofactor

For q−1=m(p−1), the cofactor of p−1 in pq−1 is mp+1.
In the larger Pell option, the jump D at mp+1 satisfies 16D³≥X,
so this cofactor is composite. The restriction on a(mp) from
the preceding crossing removes both exceptional factors.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2000000

variable {X Y K D c b m p q : ℕ}

private theorem first_impossible (hy : 10≤Y) (hc : 0 < c) (hc' : c≤3)
    (hd : (2*Y+1)∣Y*(4*Y+5)*c) : False := by
  have h₂ : 2*Y+1∣3*c := by
    have h₀ := dvd_mul_of_dvd_right hd 2
    have h₂ : 2*(Y*(4*Y+5)*c)+3*c=(2*Y+1)*((4*Y+3)*c) := by ring
    exact (Nat.dvd_add_right h₀).mp ⟨_,h₂⟩
  have := Nat.le_of_dvd (by omega) h₂
  omega

private theorem second_impossible (hy : 10≤Y) (hc : 0 < c) (hc' : c≤3)
    (hd : (4*Y-1)∣Y*(4*Y+5)*c) : False := by
  have hf : (4*Y-1)+1=4*Y := by omega
  have h₀ := dvd_mul_of_dvd_right hd 4
  have h₁ : (4*Y-1)*((4*Y+6)*c)+6*c=4*(Y*(4*Y+5)*c) := by
    nlinarith only [congrArg (·*((4*Y+6)*c)) hf]
  rw [←h₁] at h₀
  have h₂ := (Nat.dvd_add_right (dvd_mul_right ..)).mp h₀
  have := Nat.le_of_dvd (by omega) h₂
  omega

theorem cofactor_bound (hx : X=Y+1) (hy : 10≤Y)
    (hc : 0 < c) (hc' : c≤3) (hd : 0<D) (hb : 0<b)
    (he : (X*K+D)*b=Y*(4*Y+3)^2) (hK : 4*Y+1≤K)
    (hdiv : K∣Y*(4*Y+5)*c) : X≤16*D^3 := by
  rcases pell_gap hx (by omega) hd hb he hK with h|h|h
  · rw [h] at hdiv
    exact (first_impossible hy hc hc' ((dvd_mul_of_dvd_left (dvd_mul_left ..) _).trans hdiv)).elim
  · have h₀ : K=(4*Y-1)*D := by rw [Nat.sub_mul,one_mul];omega
    rw [h₀] at hdiv
    exact (second_impossible hy hc hc' ((dvd_mul_right ..).trans hdiv)).elim
  exact h

theorem cofactor_jump (hp : p.Prime) (hp₀ : 17≤p)
    (hq : q.Prime) (hm : q-1=m*(p-1)) (hm' : 2 ≤ m)
    (hZ : a q=a p*(4*a (p-1)+1))
    (hA : a (p*q)=a p*(4*a (p-1)+1)^2)
    (hu : a (p*q)=a (p*q-1)+1) :
    a p ≤ 16*(a (m*p+1)-a (m*p))^3 ∧ ¬(m*p+1).Prime := by
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy := (show 10≤p-1 by omega).trans (increasing.id_le (p-1))
  obtain ⟨c,r,hc,hc',hr,_,hk,hdiv,_⟩ := crossing_pell hx hy rfl hm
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
  have hb₀ := Nat.pos_of_mul_pos_left (show 0<a (m*p+1)*b by rw [←hb];positivity)
  have h₀ : a (m*p+1)=a p*(4*a (p-1)+1+r)+D := by
    rw [←hk]
    unfold D
    omega
  rw [h₀] at hb
  have h := cofactor_bound hx hy hc hc' hD hb₀ hb.symm (by omega)
    (by simpa [Nat.add_assoc] using hdiv)
  refine ⟨h,fun ht => ?_⟩
  have h₁ := OMA.A211384.prime_increment (m*p+1)
    (by have := Nat.le_mul_of_pos_left p (show 0 < m by omega);omega) ht
  rw [Nat.add_sub_cancel] at h₁
  have h₂ : D=1 := by unfold D;omega
  rw [h₂] at h
  exact (show ¬17≤16*1^3 by decide) ((hp₀.trans (increasing.id_le p)).trans h)

end A211384Composite

#print axioms A211384Composite.cofactor_jump
