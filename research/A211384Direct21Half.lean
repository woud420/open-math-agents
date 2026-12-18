import A211384Direct21Shared

/-!
# The endpoint alternatives at an odd member of a unit step

Fix m=kp, p=2j+1, and suppose the row Q_k is steady at the prime
step p. Let b=kj and let 2e be the even neighbour of m. A strict
decrease in Q₂ forces a large jump from b to e. Equality forces
Q₂ to be constant on the entire interval. The argument also works
for rows Q_d when d divides both p−1 and the adjacent index.
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple A211384Direct20
variable {m e j w r s z c b : ℕ}

structure Endpoints (k p d j e : ℕ) : Prop where
  base : 2≤j
  scale : 0<d
  pos : 0<k
  primeStep : a p=a (d*j)+1
  steady : mult k (d*j)=mult k p
  above : k*j<e
  unit : a (d*e)+1=a (k*p) ∨ a (d*e)=a (k*p)+1

namespace Endpoints

theorem width (h : Endpoints k p d j e) :
    a (d*(k*j))=mult k p*a (d*j) ∧
    a (d*e) ≤ a (d*(k*j))+mult k p+1 ∧
    a (d*(k*j))+mult k p ≤ a (d*e)+1 := by
  have h₀ : a (d*(k*j))=mult k p*a (d*j) := by
    rw [mul_left_comm,mult_eq k,h.steady]
  have h₁ := h.unit
  rw [mult_eq k p,h.primeStep,mul_add,mul_one] at h₁
  exact ⟨h₀,by omega,by omega⟩

theorem coprime (h : Endpoints k p d j e) : (a (k*p)).Coprime (a (d*e)) := by
  rcases h.unit with h₀|h₀
  · rw [←h₀];simp
  rw [h₀];simp

theorem top (h : Endpoints k p d j e) (ht : mult d (k*j)< mult d e) :
    a (d*j)< mult d (k*j) := by
  have h₀ := increasing h.above
  obtain ⟨h₁,h₂,_⟩ := h.width
  rw [mult_eq d e,mult_eq d (k*j)] at h₂
  rw [mult_eq d (k*j)] at h₁
  have h₃ := Nat.mul_le_mul_right (a e) ht
  have h₄ := Nat.mul_le_mul_left (mult d (k*j)) h₀
  rw [Nat.succ_mul] at h₃
  rw [Nat.mul_succ] at h₄
  have h₅ := mult_lower (Nat.mul_pos h.pos (by have := h.base;omega : 0 < j)) d
  have h₆ : 0< mult d (k*j) := h.scale.trans_le h₅
  have h₇ : a (k*j)< mult k p := by omega
  have h₈ := Nat.mul_lt_mul_of_pos_left h₇ h₆
  rw [h₁,mul_comm (mult k p)] at h₈
  exact Nat.lt_of_mul_lt_mul_right h₈

theorem bottom (h : Endpoints k p d j e) (ht : mult d e< mult d (k*j)) :
    mult k p*a (d*j)< mult d (k*j)^2*(a e-a (k*j)) := by
  obtain ⟨h₁,_,_⟩ := h.width
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left h.above h.scale)
  rw [mult_eq d (k*j),mult_eq d e] at h₂
  have h₃ := Nat.mul_le_mul_right (a e) ht
  rw [Nat.succ_mul] at h₃
  rw [←h₁,mult_eq d (k*j),sq,mul_assoc,Nat.mul_sub]
  exact Nat.mul_lt_mul_of_pos_left (by have := increasing h.above;omega)
    ((by omega : 0< mult d (k*j)))

theorem constant (h : Endpoints k p d j e) (ht : mult d (k*j)=mult d e) :
    mult d (k*j)∣mult d j ∧
    ∀ i, k*j≤ i → i≤e → mult d i=mult d (k*j) := by
  have hj := h.base
  have hb : mult d (k*j)∣a (d*e) := by rw [mult_eq d e,←ht];exact dvd_mul_right ..
  have h₀ := shared h.coprime (by omega : 0 < j) rfl h.steady dvd_rfl hb
  have h₁ := Nat.le_of_dvd (h.scale.trans_le (mult_lower (by omega : 0 < j) _)) h₀
  have h₂ : 0< mult k p := by
    rw [←h.steady]
    exact h.pos.trans_le (mult_lower (Nat.mul_pos h.scale (by omega)) _)
  have h₃ : mult k p*a j≤a (k*j) := by
    apply Nat.le_of_mul_le_mul_left _ (h.scale.trans_le (mult_lower (by omega : 0 < j) _))
    rw [←mul_assoc,mul_comm (mult d j),mul_assoc,←mult_eq,h.width.1.symm,mult_eq d (k*j)]
    exact Nat.mul_le_mul_right _ h₁
  have h₄ := Nat.mul_le_mul_left (mult k p) (hj.trans (increasing.id_le j))
  have h₅ : mult k p<a (k*j) := by omega
  obtain ⟨_,h₆,_⟩ := h.width
  rw [mult_eq d e,mult_eq d (k*j),←ht] at h₆
  refine ⟨h₀,?_⟩
  intro i hi hi'
  rcases hi.eq_or_lt with rfl|hi
  · rfl
  rcases hi'.eq_or_lt with rfl|hi'
  · exact ht.symm
  have h₇ := increasing hi
  have h₈ := increasing hi'
  have h₉ := increasing (Nat.mul_lt_mul_of_pos_left hi h.scale)
  have h₁₀ := increasing (Nat.mul_lt_mul_of_pos_left hi' h.scale)
  rw [mult_eq d (k*j),mult_eq d i] at h₉
  rw [mult_eq d e,mult_eq d i,←ht] at h₁₀
  rcases lt_trichotomy (mult d i) (mult d (k*j)) with hh|hh|hh
  · have h₁₁ := Nat.mul_le_mul_right (a i) hh
    have h₁₂ := Nat.mul_le_mul_left (mult d (k*j)) h₈.le
    rw [Nat.succ_mul] at h₁₁
    omega
  · exact hh
  have h₁₁ := Nat.mul_le_mul_right (a i) hh
  have h₁₂ := Nat.mul_le_mul_left (mult d (k*j)) h₇.le
  rw [Nat.succ_mul] at h₁₁
  omega

end Endpoints
end A211384Direct21
#print axioms A211384Direct21.Endpoints.top
#print axioms A211384Direct21.Endpoints.bottom
#print axioms A211384Direct21.Endpoints.constant
