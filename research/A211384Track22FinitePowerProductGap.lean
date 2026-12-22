import A211384Track22FinitePowerProductFourth

/-!
# Simultaneous inequalities for all divisors of p−1

Let c j=p−1. Put L=j p(p+1), R=j(p²+p+1).
The intervals (L,R] are disjoint. A large square term forces
large total jumps on every interval, with no primality
condition on Φ and no assumption on the term factorizations.
-/

namespace A211384Rounding.PowerLoss

variable {p z j c L R J D h i : ℕ}

theorem cube_scaled_rows (hp : p.Prime) (hl : 7 ≤ p)
    (hs : c*j=p-1) :
    p^2 < j*(p*(p+1)) ∧ c*(j*(p*(p+1)))=p*(p^2-1) ∧
    c*(j*cyclo p)=p*p^2-1 ∧ j*cyclo p=j*(p*(p+1))+j := by
  obtain ⟨h₁,h₂,h₃⟩ := geometric_scale hp.one_lt (power_index hp.one_lt (by decide : 2 ≤ 2))
    (T:=p+1) (by rw [Nat.mul_comm,← Nat.pow_two_sub_pow_two,one_pow]) (H:=cyclo p) rfl
  have hj := Nat.pos_of_mul_pos_left (show 0<c*j by omega)
  exact ⟨h₁.trans_le (Nat.le_mul_of_pos_left _ hj),by rw [←Nat.mul_assoc,hs,h₂],
    by rw [←Nat.mul_assoc,hs,h₃],by rw [cyclo,Nat.mul_add,Nat.mul_one]⟩

theorem cube_disjoint (hp : 1 < p) (hi : i < j) (hj : j ≤ p-1) :
    i*cyclo p < j*(p*(p+1)) := by
  have h₁ := Nat.mul_le_mul_right (p*(p+1)) hi
  have h₂ := Nat.le_mul_of_pos_right p (by omega : 0 < p+1)
  rw [Nat.succ_mul] at h₁
  rw [cyclo,Nat.mul_add,Nat.mul_one]
  omega

theorem cube_rises (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p) (hh : 0 < h)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hj : a (p^2)=a (p^2-1)+J) (hc : c*j=p-1)
    (hL : L=j*(p*(p+1))) (hR : R=j*cyclo p)
    (hd : a R=a L+D)
    (hw : a p*((a p+h)*J) ≤ a L) :
    J < D ∧ a L + a p*((a p+h)*J) ≤ a p*(Q c R*D+1) ∧
    a L < a p*((a p+h)*(D-J)) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := cube_scaled_rows hp hl hc
  rw [←hL] at h₁ h₂
  rw [←hR] at h₃
  have hh' := Nat.pow_le_pow_left hl 2
  have h₄ : 1 < J := by
    by_contra! H
    have h₅ := strict_index (show p^2-1 < p^2 by omega)
    apply hn
    refine ⟨p^2,Nat.pow_lt_pow_right hp.one_lt (by decide),by omega,
      Nat.Prime.not_prime_pow (by decide),by omega,by omega,?_⟩
    rw [←a_eq,←a_eq];omega
  have he := cube_near hp hl ht hs hu hn
  rw [show p^3=p*p^2 from pow_succ' p 2] at hu
  have t := two_rows hp.one_lt (by omega) h₂ h₃ h₁ hu hj hd h₄
  rw [ht,he] at t
  exact t.rise (by omega) hw

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_rises
