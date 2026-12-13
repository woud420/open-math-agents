import A211384ExactNested

/-!
# The interval at half of the final indices

For p+1=2q put F=a(q−1), X=a(p)=KF+1. In the exact-square case let
A and B be the doubling multipliers at the indices (q−1)p and q(p−1).
Then A divides K, B divides X+1, and B ≤ A. Unless they coincide at
2 the drop is strict. With odd K the increase in sequence values is
therefore more than F². This includes both prime-term classifications.
-/

namespace A211384ExactMiddle
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2200000

private theorem compare {U V A B F X K : ℕ}
    (hX : X=K*F+1) (hU : U*A=K*F*X) (hV : V*B=K*F*(X+1))
    (h₀ : 0 < K*F) (h₁ : U < V) (h₂ : 2 ≤ A) (h₃ : 2 ≤ B)
    (hA : A ∣ K) (hB : B ∣ X+1) :
    B ≤ A ∧ ((A=2 ∧ B=2) ∨ (B < A ∧ U+F^2 < V)) := by
  have hK := Nat.pos_of_mul_pos_right h₀
  have hF := Nat.pos_of_mul_pos_left h₀
  have hak := Nat.le_of_dvd hK hA
  have h₄ := Nat.le_mul_of_pos_right K hF
  have h₅ : F*X ≤ U := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < A by omega)
    rw [hU,show F*X*A=A*(F*X) by ring,mul_assoc]
    exact Nat.mul_le_mul_right _ hak
  have h₆ := Nat.le_mul_of_pos_left X hF
  have h₇ : V*B = U*A + K*F := by rw [hU,hV,mul_add,mul_one]
  have hba : B ≤ A := by
    by_contra! hn
    have h₈ := Nat.mul_le_mul_left V (show A+1 ≤ B by omega)
    rw [mul_add,mul_one] at h₈
    have := Nat.mul_le_mul_right A h₁.le
    omega
  refine ⟨hba,?_⟩
  rcases eq_or_lt_of_le hba with h|h
  · subst B
    have hh := dvd_mul_of_dvd_left hA F
    rw [hX,add_assoc,Nat.dvd_add_right hh] at hB
    have := Nat.le_of_dvd (by decide : 0 < 1+1) hB
    left; omega
  right
  refine ⟨h,?_⟩
  have h₈ := Nat.mul_le_mul_left U (show B+1 ≤ A by omega)
  rw [mul_add,mul_one] at h₈
  have h₉ : F^2*B ≤ U := by
    apply le_trans _ h₅
    rw [hX,show F^2*B=F*(B*F) by ring]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (show B ≤ K by omega)).trans (Nat.le_succ _))
  apply Nat.lt_of_mul_lt_mul_right (a:=B)
  rw [add_mul]
  omega

theorem middle {p q K : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (h : p+1 = 2*q) (he : a (p^2) = (a p)^2)
    (hK : a (p-1) = K*a (q-1)) :
    ∃ A B, 2 ≤ A ∧ 2 ≤ B ∧ A ∣ K ∧ B ∣ a p+1 ∧
      a (p*(p-1)) = a ((q-1)*p)*A ∧ a (p^2-1) = a (q*(p-1))*B ∧
      ((A=2 ∧ B=2) ∨ (B<A ∧ a ((q-1)*p)+(a (q-1))^2 < a (q*(p-1)))) := by
  have hp₀ : 3 ≤ p := by omega
  have hp' := OMA.A211384.prime_increment p hp₀ hp
  obtain ⟨hl,hr,_⟩ := A211384SquareInterval.equality hp hp₀
    (A211384GapDescent.equality hp hp₀ he) he
  have h₀ : 0 < (q-1)*p := Nat.mul_pos (by omega) hp.pos
  have h₁ : 0 < q*(p-1) := Nat.mul_pos hq.pos (by omega)
  have h₂ : 2*((q-1)*p)=p*(p-1) := by
    rw [← mul_assoc,show 2*(q-1)=p-1 by omega,mul_comm]
  have h₃ : 2*(q*(p-1))=p^2-1 := by
    rw [← mul_assoc,← h]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  obtain ⟨A,hA⟩ := term_dvd (dvd_mul_left ((q-1)*p) 2)
  obtain ⟨B,hB⟩ := term_dvd (dvd_mul_left (q*(p-1)) 2)
  have h₄ := increasing (show (q-1)*p < 2*((q-1)*p) by omega)
  have h₅ := increasing (show q*(p-1) < 2*(q*(p-1)) by omega)
  have hA' : 2 ≤ A := Nat.lt_of_mul_lt_mul_left
    (show a ((q-1)*p)*1 < a ((q-1)*p)*A by omega)
  have hB' : 2 ≤ B := Nat.lt_of_mul_lt_mul_left
    (show a (q*(p-1))*1 < a (q*(p-1))*B by omega)
  rw [h₂] at hA
  rw [h₃] at hB
  have hcop : (a (q-1)).Coprime (a p) := by
    have h₆ : (a (p-1)).Coprime (a p) := by
      rw [hp',Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    exact h₆.coprime_dvd_left (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))
  have hd := hcop.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right (q-1) p))
    (term_dvd (dvd_mul_left p (q-1)))
  have hK₀ := positive (p-1) (by omega)
  have hA₀ : A ∣ K := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (positive _ (by omega : 0 < q-1)) (positive _ hp.pos))
    rw [show a (q-1)*a p*K = K*a (q-1)*a p by ring,← hK,← hl,hA]
    exact Nat.mul_dvd_mul hd dvd_rfl
  have hB₀ : B ∣ a p+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left hK₀
    rw [← hr,hB]
    exact Nat.mul_dvd_mul (term_dvd (dvd_mul_left ..)) dvd_rfl
  have h₇ := increasing (show (q-1)*p < q*(p-1) by
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
    have := Nat.le_mul_of_pos_left p hq.pos
    omega)
  refine ⟨A,B,hA',hB',hA₀,hB₀,hA,hB,?_⟩
  rw [hK] at hp' hK₀ hl hr
  exact (compare hp' (hA.symm.trans hl) (hB.symm.trans hr) hK₀ h₇ hA' hB' hA₀ hB₀).2

theorem odd {p q K : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (h : p+1 = 2*q) (he : a (p^2) = (a p)^2)
    (hK : a (p-1) = K*a (q-1)) (ho : ¬ 2 ∣ K) :
    a ((q-1)*p)+(a (q-1))^2 < a (q*(p-1)) := by
  obtain ⟨A,B,_,_,ha,_,_,_,hz⟩ := middle hp hq hq₀ h he hK
  rcases hz with ⟨h₂,_⟩|⟨_,h₂⟩
  · subst A
    exact (ho ha).elim
  exact h₂

theorem prime_term {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32 ≤ q)
    (h : p+1 = 2*q) (he : a (p^2) = (a p)^2) (hpr : (a q).Prime) :
    a ((q-1)*p)+(a (q-1))^2 < a (q*(p-1)) := by
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  have h₀ := hq₀.trans (increasing.id_le q)
  have h₁ : ¬ 2 ∣ a q := by
    intro h₂
    rcases (Nat.dvd_prime hpr).mp h₂ with h₂|h₂ <;> omega
  rcases A211384OrderPair.square_pair hp hq hq₀ h hpr he with ⟨hl,_⟩ | ⟨hl,_⟩ <;>
    rw [show a q-1 = a (q-1) by omega] at hl <;>
    exact odd hp hq (by omega) h he hl (by omega)

end A211384ExactMiddle
