import A211384GreedyAlternative

/-!
# Descent by halving a composite even index

Let K=a(2d)/a(d) and L=a(2d−2)/a(d−1).
The competing increases are constrained by the single intervening
odd rounding modulus. A drop in the multiplier costs an extra a(d−1).
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def mult (k d : ℕ) := a (k*d)/a d

theorem mult_eq (k d : ℕ) : a (k*d)=mult k d*a d := by
  rw [mult,mul_comm _ (a d),Nat.mul_div_cancel' (term_dvd (dvd_mul_left ..))]

theorem mult_lower {d : ℕ} (hd : 0<d) (k : ℕ) : k≤mult k d := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hd)
    rw [mult_eq k d,mult_eq (k+1) d] at h
    have := Nat.lt_of_mul_lt_mul_right h
    omega

theorem half_gap {d : ℕ} (hd : 3≤d) (hu : Bad (2*d)) :
    let K := mult 2 d
    let L := mult 2 (d-1)
    let G := a d-a (d-1)
    let R := a (2*d-1)-a (2*d-2)
    let Y := a (d-1)
    0<R ∧ R≤M (2*d-1) ∧
      ((L<K ∧ Y+K*G≤R+1) ∨
       (L=K ∧ K*G=R+1) ∨
       (K<L ∧ Y+R+1≤K*G)) := by
  intro K L G R Y
  have h := increasing (show 2*d-2<2*d-1 by omega)
  have h₀ := increasing (show d-1<d by omega)
  have h₁ : a (2*d-2)=L*Y := by rw [show 2*d-2=2*(d-1) by omega,mult_eq]
  have h₂ : a (2*d)=K*(Y+G) := by
    rw [mult_eq,show Y+G=a d from Nat.add_sub_of_le h₀.le]
  have h₃ : K*Y+K*G=L*Y+R+1 := by
    rw [←mul_add,←h₁,←h₂,hu.2.2.2.2,show a (2*d-2)+R=a (2*d-1) from Nat.add_sub_of_le h.le]
  have h₄ := greedy (2*d-1) (by omega)
  rw [show 2*d-1-1=2*d-2 by omega] at h₄
  refine ⟨Nat.sub_pos_of_lt h,h₄,?_⟩
  rcases lt_trichotomy L K with ht|ht|ht
  · have h₅ := Nat.mul_le_mul_right Y (show L+1≤K by omega)
    rw [add_mul,one_mul] at h₅
    exact .inl ⟨ht,by omega⟩
  · rw [ht] at h₃
    exact .inr (.inl ⟨ht,by omega⟩)
  have h₅ := Nat.mul_le_mul_right Y (show K+1≤L by omega)
  rw [add_mul,one_mul] at h₅
  exact .inr (.inr ⟨ht,by omega⟩)

theorem even_descent {d : ℕ} (hd : 26≤d) (hc : ¬d.Prime) (hu : Bad (2*d))
    (hs : M (2*d-1)+1 < 2*mult 2 d)
    (hg : mult 2 d*M d ≤ a (d-1)+1) :
    Earlier (2*d) := by
  obtain ⟨hr,hm,h⟩ := half_gap (by omega) hu
  have h₀ := Nat.mul_le_mul_left (mult 2 d) (greedy d (by omega))
  have h₁ : mult 2 d*(a d-a (d-1))≤M (2*d-1)+1 := by
    rcases h with h|h|h <;> omega
  have h₂ := increasing (show d-1<d by omega)
  have h₃ : a d=a (d-1)+1 := by
    by_contra! hn
    have h₄ := Nat.mul_le_mul_left (mult 2 d) (show 2≤a d-a (d-1) by omega)
    rw [mul_comm _ 2] at h₄
    omega
  exact ⟨d,by omega,by omega,hc,by omega,by omega,h₃⟩

#print axioms even_descent
end A211384Greedy
