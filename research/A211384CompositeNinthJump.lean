import A211384CompositeNinth

/-!
# A seven-ninths power bound on the mixed cofactor jump

At a(pq)=XF² with X=a(p), Y=X−1, F=4Y+1 and a(q)=XF,
write q−1=m(p−1). The jump D at mp+1 is at least a constant
times Y^(7/9).
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option exponentiation.threshold 512
set_option maxHeartbeats 2400000

variable {X Y D K k b c : ℕ}

theorem ninth_bound (hx : X=Y+1) (hy : 10≤Y)
    (hc : 0 < c) (hc' : c≤3) (hd : 0<D)
    (he : (X*K+D)*b=Y*(4*Y+3)^2) (hK : 4*Y+1≤K)
    (hdiv : K∣Y*(4*Y+5)*c) : Y^7≤10^326*D^9 := by
  have h₀ : X*K*b+D*b+1=X*(Y*(16*Y+8)+1) := by
    rw [add_mul] at he
    rw [he,hx]
    ring
  have h₁ : X∣b*D+1 := by
    rw [mul_comm b]
    apply (Nat.dvd_add_right (show X∣X*K*b by exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)).mp
    rw [←add_assoc,h₀]
    exact dvd_mul_right ..
  obtain ⟨k,hk⟩ := h₁
  rw [mul_comm X k] at hk
  have hk' : 1≤k := Nat.pos_of_mul_pos_right (show 0<k*X by omega)
  have hb' : b<4*X := by
    by_contra! h
    have h₂ := Nat.mul_le_mul (show X*(4*Y+1)≤X*K+D by
      exact (Nat.mul_le_mul_left _ hK).trans (Nat.le_add_right ..)) h
    rw [he,hx] at h₂
    nlinarith only [h₂,hy]
  have hk₁ : k≤4*D := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<X)
    have := Nat.mul_lt_mul_of_pos_right hb' hd
    rw [←hk,mul_right_comm 4]
    omega
  by_cases hlarge : 10^45*k≤Y
  · have hK' : K*b+k=16*Y^2+8*Y+1 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<X)
      nlinarith only [h₀,hk]
    obtain ⟨t,m,h₁,h₂,h₃⟩ := Pell.reduce
      (show (K:ℤ)*b+k=16*(Y:ℤ)^2+8*Y+1 by exact_mod_cast hK')
      (show (b:ℤ)*D+1=(k:ℤ)*(Y+1) by rw [←Nat.cast_add_one,←hx];exact_mod_cast hk)
      (show (K:ℤ)∣(Y:ℤ)*(4*Y+5)*c by exact_mod_cast hdiv)
    have h₄ : Y^7 ≤ 10^37*k^9 := by
      exact_mod_cast Pell.small_ninth (by exact_mod_cast (show 10^45≤Y by omega)) (by exact_mod_cast hc)
        (by exact_mod_cast hc') (by exact_mod_cast hk') (by exact_mod_cast hlarge) h₁ h₂ h₃
    exact h₄.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk₁ 9)).trans
      (by rw [mul_pow,←mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)))
  have h₄ : Y≤(4*10^45)*D := by omega
  apply le_trans (Nat.pow_le_pow_left h₄ 7)
  rw [mul_pow]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hd (by decide))

variable {p q m : ℕ}

theorem ninth_jump (hp : p.Prime) (hp₀ : 11≤p)
    (hq : q.Prime) (hm : q-1=m*(p-1)) (hm' : 2 ≤ m)
    (hZ : a q=a p*(4*a (p-1)+1))
    (hA : a (p*q)=a p*(4*a (p-1)+1)^2)
    (hu : a (p*q)=a (p*q-1)+1) :
    a (p-1)^7 ≤ 10^326*(a (m*p+1)-a (m*p))^9 := by
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hy := (show 10≤p-1 by omega).trans (increasing.id_le (p-1))
  obtain ⟨c,r,hc,hc',hr,_,hk,hdiv,_⟩ := crossing_pell hx (by omega) rfl hm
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
  exact ninth_bound hx hy hc hc' hD hb.symm (by omega)
    (by simpa [Nat.add_assoc] using hdiv)

end A211384Composite

#print axioms A211384Composite.ninth_jump
