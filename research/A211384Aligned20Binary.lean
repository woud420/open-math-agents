import A211384Aligned20Rectangle

/-!
# The common predecessor forces a binary equality near the top and near the base
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

private theorem equal_swap (hx : 0<x) (_hy : 0<y) (ht : 0<t)
    (hh : mult x (y*t)=mult x t) : mult y (x*t)=mult y t := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos hx ht))
  apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
  rw [←mult_eq,mul_right_comm,←mult_eq,mul_left_comm y,mult_eq x (y*t),hh,
    mul_right_comm,←mult_eq x t,mul_comm]

theorem binary_left (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p))
    (hx : 2*x∣l) (hy : s*y∣l+1) :
    mult 2 (s*((q-p)*x*y))=mult 2 ((q-p)*x*y) :=
  h.rectangle_full he hx hy

theorem binary_right (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p))
    (hx : 2*x∣l+1) (hy : s*y∣l) :
    mult 2 (s*((q-p)*x*y))=mult 2 ((q-p)*x*y) := by
  have h₀ := Nat.pos_of_dvd_of_pos hx (by omega : 0<l+1)
  have h₁ := Nat.pos_of_dvd_of_pos hy h.size
  rw [mul_right_comm (q-p)]
  exact equal_swap (Nat.pos_of_mul_pos_right h₁) (by decide)
    (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt h.order) (Nat.pos_of_mul_pos_left h₁))
      (Nat.pos_of_mul_pos_left h₀)) (h.rectangle_full he hy hx)

theorem binary_prime (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p)) :
    ∃ s z, Nat.Prime s ∧ s≠2 ∧ (q-p)∣z ∧
      2*s*z+(l+1)=n ∧ mult 2 (s*z)=mult 2 z ∧ mult 2 (s*(q-p))=mult 2 (q-p) := by
  have hk := h.limits.2.1
  have aux : (l+1)*l*(q-p)+(l+1)=n := by
    rw [mul_assoc,←h.cofactor.1,←Nat.mul_succ,h.first,show (p-1).succ=p by have := h.odd;omega]
  by_cases ho : 2∣l
  · obtain ⟨x,hx⟩ := ho
    obtain ⟨s,hs,y,hy⟩ := Nat.exists_prime_and_dvd (by omega : l+1≠1)
    refine ⟨s,(q-p)*x*y,hs,?_,dvd_mul_of_dvd_left (dvd_mul_right ..) _,?_,
      h.binary_left he (dvd_of_eq hx.symm) (dvd_of_eq hy.symm),?_⟩
    · rintro rfl;omega
    · rw [←aux,show 2*s*((q-p)*x*y)=(l+1)*l*(q-p) by rw [hy,hx];ring]
    simpa using h.binary_left he (x:=1) (s:=s) (y:=1) (by simp;omega) (by simpa using
      (show s∣l+1 from ⟨y,hy⟩))
  obtain ⟨x,hx⟩ := (show 2∣l+1 by omega)
  obtain ⟨s,hs,y,hy⟩ := Nat.exists_prime_and_dvd (by omega : l≠1)
  refine ⟨s,(q-p)*x*y,hs,?_,dvd_mul_of_dvd_left (dvd_mul_right ..) _,?_,
    h.binary_right he (dvd_of_eq hx.symm) (dvd_of_eq hy.symm),?_⟩
  · rintro rfl;omega
  · rw [←aux,show 2*s*((q-p)*x*y)=(l+1)*l*(q-p) by rw [hx,hy];ring]
  simpa using h.binary_right he (x:=1) (s:=s) (y:=1) (by simp;omega) (by simpa using
    (show s∣l from ⟨y,hy⟩))

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.binary_left
#print axioms A211384Reflect19.Aligned.binary_right
#print axioms A211384Reflect19.Aligned.binary_prime
