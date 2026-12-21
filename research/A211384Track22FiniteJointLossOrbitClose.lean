import A211384Track22FiniteJointLossOrbitRound

/-!
# Distinct primes have unequal powers within one percent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_close (hp : IsPrime p) (hr : IsPrime r) (he : p≠r) :
    ∃ i j, 0< i ∧ 0<j ∧ ((r^j<p^i ∧ 100*p^i≤101*r^j) ∨
      (p^i<r^j ∧ 100*r^j≤101*p^i)) := by
  have hp₀ := hp.large
  have hr₀ := hr.large
  obtain ⟨i,j,hi,hh⟩ := joint_orbit_round hp₀ hr₀
  let a := Nat.log r (p^i)
  let b := Nat.log r (p^j)
  have ha := Nat.pow_log_le_self r (Nat.pow_pos (n:=i) (by omega : 0<p)).ne'
  have hb := Nat.pow_log_le_self r (Nat.pow_pos (n:=j) (by omega : 0<p)).ne'
  have h₁ : a≤b := Nat.log_mono_right (Nat.pow_le_pow_right (by omega) hi.le)
  have h₂ := Nat.pow_pos (n:=a) (by omega : 0<r)
  have h₃ := Nat.pow_pos (n:=b) (by omega : 0<r)
  obtain ⟨h₄,h₅⟩ := joint_orbit_round_close h₂ h₃ ha hb hh
  have h₆ := Nat.mul_pos (Nat.pow_pos (n:=i) (by omega : 0<p)) h₂
  have h₇ : p^(j-i)*(p^i*r^a)=p^j*r^a := by rw [←Nat.mul_assoc,Nat.pow_sub_mul_pow p hi.le]
  have h₈ : r^(b-a)*(p^i*r^a)=p^i*r^b := by rw [Nat.mul_left_comm,Nat.pow_sub_mul_pow r h₁]
  have h₉ : 100*p^(j-i)≤101*r^(b-a) := by
    apply Nat.le_of_mul_le_mul_right _ h₆
    rw [Nat.mul_assoc,Nat.mul_assoc 101,h₇,h₈]
    exact h₅
  have h₁₀ : 100*r^(b-a)≤101*p^(j-i) := by
    apply Nat.le_of_mul_le_mul_right _ h₆
    rw [Nat.mul_assoc,Nat.mul_assoc 101,h₇,h₈]
    exact h₄
  have h₁₁ : p∣p^(j-i) := dvd_pow_self _ (by omega)
  have h₁₂ : p^(j-i)≠r^(b-a) := by
    intro he'
    rw [he'] at h₁₁
    exact he ((hr.factors _ ((prime_iff.mp hp).dvd_of_dvd_pow h₁₁)).resolve_left (by omega))
  have h₁₃ : 0<b-a := by
    have h₁₄ := Nat.le_of_dvd (Nat.pow_pos (by omega : 0<p)) h₁₁
    by_contra! hl
    rw [show b-a=0 by omega,Nat.pow_zero] at h₉
    omega
  exact ⟨j-i,b-a,by omega,h₁₃,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_close
