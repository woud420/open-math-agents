import A211384LowBound

/-!
# A linear cofactor bound

For Y=a(b), P=a(d)=Y+D and J=a(p−1)/Y, set V=XH+1=r^e t.
When P shares r, divisibility by r of H(JD−1)−1 bounds r itself.
Otherwise P divides JDt. Both bounds are linear in the cofactor t.
-/

namespace A211384LowSharp
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1100000

theorem split {Y D P J H r e t : ℕ} (hP : P = Y+D)
    (hJD : 2 ≤ H*(J*D-1)) (hr : r.Prime)
    (he : 0 < e) (ht : (J*Y+1)*H+1 = r^e*t)
    (hd : P ∣ Y*(J*(r^e*t))) :
    (r ∣ P ∧ r ∣ H*(J*D-1)-1 ∧ (J*Y+1)*H+1 ≤ (H*(J*D-1)-1)^e*t) ∨
      (¬r ∣ P ∧ P ∣ D*(J*t) ∧ P ≤ D*(J*t)) := by
  have hd' : 1 < J*D := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,mul_zero] at hJD
    omega
  by_cases h : r ∣ P
  · have h₀ : r ∣ (J*Y+1)*H+1 := by
      rw [ht]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _
    have h₁ : (J*Y+1)*H+1+(H*(J*D-1)-1) = H*(J*P) := by
      have h₂ : (J*Y+1)*H + H*(J*D-1) = H*(J*P) := by
        rw [mul_comm H (J*D-1),← add_mul,show J*Y+1+(J*D-1)=J*P by rw [hP,mul_add]; omega,mul_comm]
      omega
    have hh : r ∣ H*(J*D-1)-1 := by
      apply (Nat.dvd_add_right h₀).mp
      rw [h₁]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
    refine Or.inl ⟨h,hh,?_⟩
    rw [ht]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hh) _)
  rw [mul_left_comm J,mul_left_comm Y] at hd
  have h₀ := ((hr.coprime_iff_not_dvd.mpr h).symm.pow_right e).dvd_of_dvd_mul_left hd
  have h₁ : P ∣ D*(J*t) := by
    apply (Nat.dvd_add_right h₀).mp
    rw [← add_mul,← hP]
    exact dvd_mul_right ..
  have h₂ : 0 < t := Nat.pos_of_mul_pos_left (show 0 < r^e*t by omega)
  refine Or.inr ⟨h,h₁,Nat.le_of_dvd ?_ h₁⟩
  rw [← mul_assoc,mul_comm D]
  exact Nat.mul_pos (by omega) h₂

theorem earlier {p b d J H r e t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hbd : b < d) (hd : d ∣ p^2-1) (hJ : a (p-1) = J*a b)
    (hD : 2 ≤ H*(J*(a d-a b)-1))
    (hB : a (p^2-1) = a (p-1)*(a p*H+1))
    (hr : r.Prime) (he : 0 < e) (ht : a p*H+1 = r^e*t) :
    let D := a d - a b
    (r ∣ a d ∧ r ∣ H*(J*D-1)-1 ∧ a p*H+1 ≤ (H*(J*D-1)-1)^e*t) ∨
      (¬r ∣ a d ∧ a d ∣ D*(J*t) ∧ a d ≤ D*(J*t)) := by
  intro D
  have hx : a p = J*a b+1 := by rw [OMA.A211384.prime_increment p hp3 hp,hJ]
  have hd' := term_dvd hd
  rw [hB,ht,hJ,mul_comm J,mul_assoc] at hd'
  rw [hx] at ht ⊢
  have hi := increasing hbd
  exact split (by omega) hD hr he ht hd'

/-- When the upper half-index is prime, the earlier gap is just one.
Any cofactor t below a(q)/K forces r to divide H(K−1)−1. -/
theorem half {p q K H r e t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hpq : p+1=2*q)
    (hK : a (p-1) = K*a (q-1)) (hD : 2 ≤ H*(K-1))
    (hB : a (p^2-1) = a (p-1)*(a p*H+1))
    (hr : r.Prime) (he : 0 < e) (ht : a p*H+1 = r^e*t) :
    (r ∣ a q ∧ r ∣ H*(K-1)-1 ∧ a p*H+1 ≤ (H*(K-1)-1)^e*t) ∨
      (¬r ∣ a q ∧ a q ∣ K*t ∧ a q ≤ K*t) := by
  have hd : q ∣ p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hgap : a q-a (q-1) = 1 := by rw [OMA.A211384.prime_increment q hq3 hq]; omega
  have hh := earlier hp (by omega) (show q-1 < q by omega) hd hK
    (H:=H) (by rwa [hgap,mul_one]) hB hr he ht
  simpa only [hgap,mul_one,one_mul] using hh

theorem six {p q K r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hpq : p+1=2*q)
    (hK : a (p-1) = K*a (q-1))
    (hu : a (p^2) = a (p^2-1)+1)
    (hr : r.Prime) (ho : ¬ r ∣ a p*a (p-1)) (hd : r ∣ a (p^2-1))
    (hm : (a (p^2)*a (p^2-1)).factorization r ≤ 6) :
    let e := (a (p^2)*a (p^2-1)).factorization r
    a (q*p) = a (q*p-1)+1 ∨
      ∃ H t : ℕ, 0 < H ∧ a p*H+1 = r^e*t ∧ ¬r ∣ t ∧
        ((r ∣ a q ∧ r ∣ H*(K-1)-1 ∧ a p*H+1 ≤ (H*(K-1)-1)^6*t) ∨
          (¬r ∣ a q ∧ a q ∣ K*t ∧ a q ≤ K*t)) := by
  intro e
  obtain ⟨L,w,hL,_,hb,_,ha⟩ := A211384SquareInterval.decomposition hp (by omega) hu
  have h₂ : 2 ≤ K := by
    have h := increasing (show q-1 < p-1 by omega)
    rw [hK] at h
    by_contra! hk
    have h' := Nat.mul_le_mul_right (a (q-1)) (by omega : K ≤ 1)
    rw [one_mul] at h'
    omega
  by_cases hn : 2 ≤ (L+w)*(K-1)
  · right
    obtain ⟨t,he,ht,ht',_⟩ := A211384LowPredecessor.extract (by omega) hu hb hr ho hd
    refine ⟨L+w,t,by omega,ht,ht',?_⟩
    rcases half hp hq hq3 hpq hK hn hb hr he ht with ⟨h₀,h₁,h₂'⟩|h
    · exact Or.inl ⟨h₀,h₁,h₂'.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) hm))⟩
    exact Or.inr h
  left
  have h₃ := Nat.le_mul_of_pos_left (K-1) (show 0 < L+w by omega)
  have h₄ := Nat.le_mul_of_pos_right (L+w) (show 0 < K-1 by omega)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q hq3 hq
  rw [show L+w=1 by omega,mul_one,← hx,← sq] at ha
  rw [show K=2 by omega] at hK
  exact A211384Largest.descent hp hq hq3 hpq ha (by omega)

/-- A prime factor of the normalized predecessor is uniformly small
when the doubling multiplier and the square multiplier are small. -/
theorem smooth {p q K H r e t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hpq : p+1=2*q)
    (hK : a (p-1) = K*a (q-1)) (hD : 2 ≤ H*(K-1))
    (hB : a (p^2-1) = a (p-1)*(a p*H+1))
    (hr : r.Prime) (he : 0 < e) (ht : a p*H+1 = r^e*t) :
    (r ∣ a q ∧ r < H*(K-1)) ∨ (¬ r ∣ a q ∧ r^e ≤ K^2*H) := by
  rcases half hp hq hq3 hpq hK hD hB hr he ht with ⟨h,h',_⟩|⟨h,_,h'⟩
  · have := Nat.le_of_dvd (by omega) h'
    exact Or.inl ⟨h,by omega⟩
  have ht' : 0 < t := Nat.pos_of_mul_pos_left (show 0 < r^e*t by omega)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q hq3 hq
  have hh : 0 < H := Nat.pos_of_mul_pos_right (show 0 < H*(K-1) by omega)
  have hk : 0 < K-1 := Nat.pos_of_mul_pos_left (show 0 < H*(K-1) by omega)
  have hk' : a p+1 ≤ K*a q := by rw [hx,hK,hq',mul_add,mul_one]; omega
  right
  refine ⟨h,Nat.le_of_mul_le_mul_right ?_ ht'⟩
  calc
    r^e*t = a p*H+1 := ht.symm
    _ ≤ (a p+1)*H := by rw [add_mul,one_mul]; omega
    _ ≤ K*(K*t)*H := Nat.mul_le_mul_right _ (hk'.trans (Nat.mul_le_mul_left K h'))
    _ = _ := by ring

/-- Remove the entire gcd with a(q) at once. -/
theorem cofactor {p q K H V : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hpq : p+1=2*q)
    (hK : a (p-1) = K*a (q-1)) (hh : 0 < H)
    (hB : a (p^2-1) = a (p-1)*V) (hv : V = a p*H+1) :
    V ≤ K^2*H*Nat.gcd V (a q) := by
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hq' := OMA.A211384.prime_increment q hq3 hq
  have hk : 2 ≤ K := by
    have h := increasing (show q-1 < p-1 by omega)
    rw [hK] at h
    by_contra! hn
    have h' := Nat.mul_le_mul_right (a (q-1)) (by omega : K ≤ 1)
    rw [one_mul] at h'
    omega
  have hk' : a p+1 ≤ K*a q := by rw [hx,hK,hq',mul_add,mul_one]; omega
  have hd := term_dvd (show q ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  rw [hB,hK,mul_right_comm] at hd
  have hc : (a q).Coprime (a (q-1)) := by
    rw [hq',Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have hd' := hc.dvd_of_dvd_mul_right hd
  have h₀ : a q ∣ K*Nat.gcd V (a q) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hd' (dvd_mul_left ..)
  have h₁ := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < K)
    (Nat.gcd_pos_of_pos_right V (positive _ hq.pos))) h₀
  calc
    V = a p*H+1 := hv
    _ ≤ (a p+1)*H := by rw [add_mul,one_mul]; omega
    _ ≤ K*(K*Nat.gcd V (a q))*H :=
      Nat.mul_le_mul_right _ (hk'.trans (Nat.mul_le_mul_left K h₁))
    _ = _ := by ring

end A211384LowSharp
