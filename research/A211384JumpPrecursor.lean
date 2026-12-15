import A211384JumpEndpoint

/-!
# A required jump at the predecessor of the prime
-/
namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem precursor {p D : ℕ} (hp : p.Prime) (hp₀ : 5≤p)
    (ha : a (p^2)=a p^2) (hd : 5≤D)
    (hy : a (p-1)=(D+1)*(D-2)) (hP : a (p+1)=(D+1)*(D-1)) :
    let U := a (p-2)
    let Y := a (p-1)
    let P := a (p+1)
    let C := p*(p-1)
    missing U P + D ≤ Y+1 ∧
      (∃ t, missing U P ∣ t ∧ t+D≤Y+1 ∧ a (C-2)=P*t ∧
        a C=a (C-2)+(Y+1-D-t)*P+(D+1)) := by
  intro U Y P C
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have h₀ : C-2=(p+1)*(p-2) := by
    rw [show C=p*(p-1) from rfl,Nat.mul_sub,mul_one,add_mul,one_mul,Nat.mul_sub]
    have := Nat.mul_le_mul_left p (show 2≤p by omega)
    omega
  have h₁ : a C=P*(Y+1-D)+(D+1) := by
    rw [show C=p*(p-1) from rfl,exact_start hp (by omega) ha,hx]
    unfold Y P
    rw [hy,hP]
    have h : D≤(D+1)*(D-2)+1 := by
      have := Nat.le_mul_of_pos_right (D+1) (show 0<D-2 by omega)
      omega
    have h' := congrArg (fun z => (D+1)*(D-1)*z) (Nat.sub_add_cancel h)
    rw [show D-1=D-2+1 by omega] at h' ⊢
    generalize he' : D-2=e at *
    have he : D=e+2 := by omega
    rw [he] at h' ⊢
    linarith only [h']
  have h₂ : D+1<P := by
    unfold P
    rw [hP]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<D-1 by omega) (by omega : 0<D+1)
  have h₃ : 0<C-2 := by rw [h₀];exact Nat.mul_pos (by omega) (by omega)
  have h₄ := increasing (show C-2<C by omega)
  have h₅ := term_dvd (show p-2∣C-2 by rw [h₀];exact dvd_mul_left ..)
  obtain ⟨t,ht⟩ := term_dvd (show p+1∣C-2 by rw [h₀];exact dvd_mul_right ..)
  change a (C-2)=P*t at ht
  rw [ht] at h₅
  have h₆ : missing U P∣t := (lift_iff (pos _ (by omega))).mp h₅
  have h₇ : 0<t := Nat.pos_of_mul_pos_left (by rw [←ht];exact pos _ h₃)
  have h₈ : t≤Y+1-D := by
    by_contra! h
    have := Nat.mul_le_mul_left P (show Y+1-D+1≤t by omega)
    rw [mul_add,mul_one] at this
    omega
  refine ⟨by have := Nat.le_of_dvd h₇ h₆;omega,t,h₆,by omega,ht,?_⟩
  rw [ht,Nat.sub_mul,mul_comm t,mul_comm (Y+1-D)]
  have := Nat.mul_le_mul_left P h₈
  omega

#print axioms precursor
end A211384Jump
