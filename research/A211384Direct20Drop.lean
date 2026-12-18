import A211384GreedyEven

/-!
# Simultaneous control of quotient decreases

Every quotient Q_c(i) below a fixed ceiling T uses the same
decreasing integer floor T/a(i). Its weight can be chosen anew for
each c and i. In particular no divisibility relation between the
two endpoints of the interval is needed.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open Finset

variable {c z w T j : ℕ}

private theorem split (hi : 0 < i) (h : w*a (c*i) ≤ T) :
    T/a i=(T-w*a (c*i))/a i+w*mult c i := by
  have he := congrArg (fun x => x/a i) (Nat.sub_add_cancel h)
  rw [mult_eq c i,←mul_assoc,Nat.add_mul_div_right _ _ (pos i hi)] at he
  rw [mult_eq c i,←mul_assoc]
  exact he.symm

theorem drop (hi : 0 < i) (hij : i≤j) (h : w*a (c*j) ≤ T) :
    w*(mult c i-mult c j)+T/a j ≤ T/a i := by
  have h₀ := increasing.monotone hij
  have h₁ := Nat.mul_le_mul_left w (increasing.monotone (Nat.mul_le_mul_left c hij))
  have h₂ : (T-w*a (c*j))/a j ≤ (T-w*a (c*i))/a i :=
    (Nat.div_le_div_left h₀ (pos i hi)).trans (Nat.div_le_div_right (Nat.sub_le_sub_left h₁ _))
  have h₃ : T/a j ≤ T/a i := Nat.div_le_div_left h₀ (pos i hi)
  have h₄ := split hi (h₁.trans h)
  have h₅ := split (hi.trans_le hij) h
  rw [Nat.mul_sub]
  omega

/-- The largest weighted decrease paid at the step i → i+1. -/
def largest (T z i : ℕ) : ℕ :=
  (range (z+1)).sup fun c => T/a (c*(i+1))*(mult c i-mult c (i+1))

theorem largest_bound (hi : 0 < i) (T z : ℕ) :
    largest T z i ≤ T/a i-T/a (i+1) := by
  apply Finset.sup_le
  intro c _
  exact Nat.le_sub_of_add_le
    (drop hi (Nat.le_succ i) (Nat.div_mul_le_self T (a (c*(i+1)))))

theorem total (hp : 0<p) (ho : p≤q) (T z : ℕ) :
    (∑ i ∈ Ico p q, largest T z i)+T/a q ≤ T/a p := by
  induction q, ho using Nat.le_induction with
  | base => simp
  | succ q ho ih =>
    have h₁ := largest_bound (hp.trans_le ho) T z
    have h₂ : T/a (q+1) ≤ T/a q :=
      Nat.div_le_div_left (increasing.monotone (Nat.le_succ q)) (pos q (hp.trans_le ho))
    rw [sum_Ico_succ_top ho]
    omega

theorem total_forward (hu : Bad n) (hp : 0<p) (ho : p≤q)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (z : ℕ) :
    (∑ i ∈ Ico p q, largest (a (n-1)) z i)+V+1 ≤ U := by
  have h := total hp ho (a (n-1)) z
  have ht : a (n-1)/a q=V := by rw [hb,Nat.mul_div_cancel_left _ (pos q (hp.trans_le ho))]
  have hs : a (n-1)/a p+1=U := by
    have e : a (n-1)+1=a p*U := hu.2.2.2.2.symm.trans ha
    have d : a p∣a (n-1)+1 := ⟨U,e⟩
    have h₀ : (a (n-1)+1)/a p=U := by rw [e,Nat.mul_div_cancel_left _ (pos p hp)]
    rwa [Nat.succ_div,if_pos d] at h₀
  omega

theorem total_reverse (hu : Bad n) (hp : 2≤p) (ho : p≤q)
    (ha : a (n-1)=a p*U) (hb : a n=a q*V) (z : ℕ) :
    (∑ i ∈ Ico p q, largest (a n) z i)+V ≤ U := by
  have h := total (by omega) ho (a n) z
  have ht : a n/a q=V := by rw [hb,Nat.mul_div_cancel_left _ (pos q (by omega))]
  have hs : a n/a p=U := by
    rw [hu.2.2.2.2,ha,Nat.mul_add_div (pos p (by omega)),Nat.div_eq_of_lt
      (show 1<a p from hp.trans (increasing.id_le p)),add_zero]
  omega

end A211384Direct20
#print axioms A211384Direct20.total_forward
#print axioms A211384Direct20.total_reverse
