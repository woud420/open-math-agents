import A211384JumpDivisor

/-!
# A source bound on greedy increases and a test for every divisor
-/
namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

/-- This product includes only steps before i. -/
def allowance (x i : ℕ) := x * ∏ j ∈ i.properDivisors, source x j

theorem allowance_dvd {x i : ℕ} (hi : 0< i) : M i ∣ allowance x i :=
  (lift_iff (Nat.pos_of_dvd_of_pos (modulus_all hi) (pos _ hi))).mpr (inherit _ hi)

theorem allowance_bound {x i : ℕ} (hx : 0<x) (hi : 0< i) : M i ≤ allowance x i :=
  Nat.le_of_dvd (Nat.mul_pos hx (Finset.prod_pos (fun _ h =>
    source_pos x (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp h).1 hi)))) (allowance_dvd hi)

theorem stride_budget {k d : ℕ} (hk : 2≤k) (hd : 2≤d) :
    let S := (k*d).properDivisors.filter (fun j => ¬j∣d ∧ M j<a j)
    stride k d ∣ ∏ j ∈ S, source (a d) j := by
  intro S
  have h₀ : 0<k*d := by nlinarith
  have h₁ := allowance_dvd (x:=a d) h₀
  rw [allowance,stride_eq hk hd] at h₁
  rw [Finset.prod_subset (show S ⊆ (k*d).properDivisors from Finset.filter_subset ..) ?_]
  · exact Nat.dvd_of_mul_dvd_mul_left (pos _ (by omega)) h₁
  intro i hi he
  have hi₀ := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hi).1 h₀
  by_cases ht : i∣d
  · exact source_one hi₀ (term_dvd ht)
  have := Nat.le_of_dvd (pos _ hi₀) (modulus_all hi₀)
  exact source_reset hi₀ (by
    by_contra h
    exact he (Finset.mem_filter.mpr ⟨hi,ht,by omega⟩))

theorem source_rise {v t : ℕ} (hv : 2≤v) (x : ℕ) (hx : 0<x) :
    a (v+t)≤a v+∑ i ∈ Finset.range t, allowance x (v+i+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := (greedy (v+t+1) (by omega)).trans (allowance_bound hx (by omega))
    rw [Nat.add_sub_cancel] at h
    rw [Finset.sum_range_succ,←Nat.add_assoc v t 1]
    omega

theorem divisor_cost {p j k D : ℕ} (hp : p.Prime) (hp₀ : 5≤p) (he : p-1=2*j)
    (hd : 5≤D) (hy : a (p-1)=(D+1)*(D-2)) (hP : a (p+1)=(D+1)*(D-1))
    (hx : a (p*j)=(D-2)*a p) (hz : a (p*j+j)=(D-1)*a (p-1))
    (hk : k∣j) (hk₀ : 0<k) :
    let B := mult k p
    let U := mult k (p+1)
    let W := cost (k*p) k
    B∣D-2 ∧ U∣D-2 ∧ a k∣B ∧ a k∣3*U ∧ B≤U ∧
    B*D≤W ∧ (B=U ∨ (B*U≤(U-B)*(D-2) ∧ a k∣3*(U-B) ∧ a p*a k≤3*W)) := by
  intro B U W
  obtain ⟨hb,hu,hb',hu',hle,h⟩ := outer_divisors hp hp₀ he hd hy hP hx hz hk hk₀
  have h₀ := cost_bound (show 2≤k*p by nlinarith) k
  rw [←Nat.mul_succ,Nat.succ_eq_add_one] at h₀
  have h₁ := OMA.A211384.prime_increment p (by omega) hp
  have h₂ : a (p+1)=a p+D := by
    rw [hP,h₁,hy,show D-1=D-2+1 by omega];ring
  have h₃ := Nat.mul_le_mul_right (a (p+1)) hle
  rw [←mult_eq k (p+1),h₂,mul_add,←mult_eq] at h₃
  refine ⟨hb,hu,hb',hu',hle,by unfold B W;omega,?_⟩
  exact h.imp_right (fun h' => ⟨h'.1,h'.2.1,by have := h'.2.2;unfold W;omega⟩)

#print axioms stride_budget
#print axioms source_rise
#print axioms divisor_cost
end A211384Jump
