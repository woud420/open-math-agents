import A211384GreedyBlock

/-!
# A necessary condition depending only on earlier terms

L=a(k(d−1))/a(d−1). The possible increases up to kd are
congruent to L times the gap at d, modulo a(d).
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def left (k d : ℕ) := k*(d-1)
def window (k d : ℕ) := cost (left k d) (k-1)+1
def residue (k d : ℕ) := mult k (d-1)*(a d-a (d-1)) % a d

theorem window_test {d k : ℕ} (hd : 3≤d) (hk : 2≤k) (hu : Bad (k*d)) :
    let T := a (k*d)-a (left k d)
    let R := residue k d
    k≤T ∧ T≤window k d ∧ a k∣T ∧ T%a d=R ∧
      (T=R ∨ R+a d≤T) ∧ (R≠0 ∨ a d≤T) := by
  intro T R
  have h₀ : k*d=left k d+k := by
    rw [left,←Nat.mul_succ,show (d-1).succ=d by omega]
  have h₁ : 2≤left k d := hk.trans (Nat.le_mul_of_pos_right k (by omega))
  have h₂ := cost_bound h₁ (k-1)
  rw [show left k d+(k-1)=k*d-1 by omega] at h₂
  have h₃ := increasing (show left k d<k*d by omega)
  have h₄ := increasing (show d-1<d by omega)
  have h₅ := hu.2.2.2.2
  have h₆ : k≤T := by
    have h₈ : a (left k d)+k≤a (left k d+k) := by
      have aux (i : ℕ) : a (left k d)+i≤a (left k d+i) := by
        induction i with
        | zero => simp
        | succ i ih =>
          have ht : a (left k d+i)<a (left k d+i+1) := increasing (by omega)
          rw [←Nat.add_assoc (left k d) i 1]
          omega
      exact aux _
    rw [←h₀] at h₈
    unfold T
    omega
  have h₇ : T≤window k d := by unfold T window;omega
  have h₈ : a k∣T := Nat.dvd_sub (term_dvd (dvd_mul_right ..))
    (term_dvd (dvd_mul_right ..))
  have h₉ : T%a d=R := by
    have h₁₀ : a (left k d)+T=a (k*d) := Nat.add_sub_of_le h₃.le
    have h₁₁ : a (left k d)+mult k (d-1)*(a d-a (d-1))=mult k (d-1)*a d := by
      rw [left,mult_eq,←mul_add,Nat.add_sub_of_le h₄.le]
    apply Nat.ModEq.add_left_cancel' (a (left k d))
    rw [h₁₀,h₁₁]
    exact (term_dvd (dvd_mul_left d k)).modEq_zero_nat.trans (dvd_mul_left ..).modEq_zero_nat.symm
  have h₁₀ := Nat.mod_add_div T (a d)
  rw [h₉] at h₁₀
  refine ⟨h₆,h₇,h₈,h₉,?_⟩
  change T%a d=R at h₉
  have hpos : 0<T := by omega
  by_cases h : T/a d=0
  · rw [h,mul_zero] at h₁₀;omega
  have h₁₁ := Nat.le_mul_of_pos_right (a d) (Nat.pos_of_ne_zero h)
  omega

#print axioms window_test
end A211384Greedy
