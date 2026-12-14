import A211384GreedyDivide

/-!
# Descent or a gap below a prescribed residue in the quotient
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem stride_descent {d k : ℕ} (hk : 2≤k) (hd : 26≤d)
    (hc : ¬d.Prime) (hu : Bad (k*d)) :
    let L := mult k (d-1)
    let G := a d-a (d-1)
    let R := stride k d
    let t := L%R
    window k d < (R-t)*a d+2*L →
    L*G < t*a d+k → Earlier (k*d) := by
  intro L G R t hs hg
  by_contra hmin
  have h₀ := increasing (show d-1<d by omega)
  have h₁ : 2≤G := by
    by_contra! h
    unfold G at h
    exact hmin ⟨d,by nlinarith,by omega,hc,by omega,by omega,by omega⟩
  rcases adjacent_quotients hk (by omega) hu with h|h
  · have := (window_test (by omega) hk hu).1
    exact hg.not_ge ((Nat.add_le_add_left this (t*a d)).trans h.2)
  have h₂ := Nat.mul_le_mul_left L h₁
  rw [mul_comm _ 2] at h₂
  exact hs.not_ge ((Nat.add_le_add_left h₂ ((R-t)*a d)).trans h.2)

theorem unchanged {d k : ℕ} (hk : 2≤k) (hd : 3≤d) (hu : Bad (k*d)) :
    let K := mult k d
    let L := mult k (d-1)
    let G := a d-a (d-1)
    let R := stride k d
    let T := a (k*d)-a (left k d)
    window k d≤a d → L*G≤a d+k-1 →
      R∣L ∧ K=L ∧ T=L*G ∧ (M (k*d-1))∣L*a d-1 := by
  intro K L G R T hs hg
  have h₀ := increasing (show d-1<d by omega)
  have h₁ : a (left k d)+L*G=L*a d := by
    rw [left,mult_eq,←mul_add,show a (d-1)+G=a d from Nat.add_sub_of_le h₀.le]
  have h₂ := increasing (show left k d < k*d from Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have h₃ : a (left k d)+T=K*a d := (Nat.add_sub_of_le h₂.le).trans (mult_eq ..)
  have h₄ : 0<L*G := Nat.mul_pos ((show 0<k by omega).trans_le (mult_lower (by omega) _))
    (Nat.sub_pos_of_lt h₀)
  obtain ⟨h₅,h₆,_⟩ := window_test hd hk hu
  have h₇ : K=L := by
    rcases lt_trichotomy K L with h|h|h
    · have h₈ := Nat.mul_le_mul_right (a d) (show K+1≤L by omega)
      rw [add_mul,one_mul] at h₈
      omega
    · exact h
    have h₈ := Nat.mul_le_mul_right (a d) (show L+1≤K by omega)
    rw [add_mul,one_mul] at h₈
    omega
  refine ⟨h₇ ▸ stride_dvd hk (by omega),h₇,by rw [h₇] at h₃;omega,?_⟩
  rw [←h₇,←mult_eq,hu.2.2.2.2,Nat.add_sub_cancel]
  exact modulus_dvd (by have : 4≤k*d := by nlinarith
                        omega)

#print axioms stride_descent
#print axioms unchanged
end A211384Greedy
