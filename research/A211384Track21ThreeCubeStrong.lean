import A211384Track21ThreeCubeGap

/-!
# A large increase at the prime base unless all divisor quotients agree
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


theorem First.cube_refined (h : First p p p) :
    mult p (p-1) ∣ (mult p (p*p-1)-mult p (p-1))*
      (mult (p+1) (p-1)-mult p (p-1)) := by
  have hp := h.cube_floor.1
  have hs : (p+1)*(p-1)=p*p-1 := by
    rw [mul_comm,Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have hd : p-1∣p*p-1 := by rw [←hs];exact dvd_mul_left ..
  have h₁ := term_dvd (Nat.mul_dvd_mul_left p hd)
  rw [mult_eq p (p-1),mult_eq p (p*p-1),←hs,mult_eq (p+1) (p-1),←mul_assoc,hs] at h₁
  have h₂ := (Nat.mul_dvd_mul_iff_right (pos _ (by omega : 0<p-1))).mp h₁
  have h₃ := Nat.dvd_sub h₂ (dvd_mul_right (mult p (p-1)) (mult (p+1) (p-1)))
  rw [←Nat.sub_mul] at h₃
  rw [Nat.mul_sub]
  exact Nat.dvd_sub h₃ (dvd_mul_left ..)

theorem First.cube_refined_gap (h : First p p p)
    (hw : mult p (p-1)< mult p (p*p-1)) :
    mult p (p-1)*a (p-1) < (mult p (p*p-1)-mult p (p-1))*
      ((mult p p- mult p (p-1))*a p + mult p (p-1)) := by
  have hp := h.cube_floor.1
  have hn := h.far le_rfl
  have hs : (p+1)*(p-1)=p*p-1 := by
    rw [mul_comm,Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p)
    (by omega : 0<p-1))
  rw [mult_eq p (p-1),mult_eq (p+1) (p-1)] at h₀
  have h₁ := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hw)
    (Nat.sub_pos_of_lt (Nat.lt_of_mul_lt_mul_right h₀))) h.cube_refined
  have h₂ := Nat.mul_le_mul_right (a (p-1)) h₁
  rw [mul_assoc,Nat.sub_mul (mult (p+1) (p-1)),←mult_eq (p+1),hs] at h₂
  refine h₂.trans_lt (Nat.mul_lt_mul_of_pos_left ?_ (Nat.sub_pos_of_lt hw))
  have h₃ := increasing (by omega : p*p-1<p*p)
  have h₄ : mult p (p-1)*a p=mult p (p-1)*a (p-1)+mult p (p-1) := by
    rw [OMA.A211384.prime_increment _ (by omega : 3≤p) h.hp,mul_add,mul_one]
  rw [←mult_eq (p+1) (p-1),hs] at h₀
  rw [Nat.sub_mul,←mult_eq p p]
  omega

private theorem huge_gap {X Y T D E : ℕ} (hy : 2^122≤Y)
    (ht : 2^122*X≤3*T) (hd : E≤D)
    (hc : T*Y<E*(D*X+T)) : 2^120<D := by
  by_contra! hh
  have h₀ := Nat.mul_le_mul_right T hy
  have h₁ := Nat.mul_le_mul_right T (hd.trans hh)
  have h₂ := Nat.mul_le_mul (hd.trans hh) hh
  have h₃ := Nat.mul_le_mul_right X h₂
  have h₄ := Nat.mul_le_mul_left (2^118) ht
  rw [mul_comm Y T] at h₀
  rw [←mul_assoc] at h₄
  rw [mul_add,←mul_assoc] at hc
  omega

theorem First.cube_strong (h : First p p p) :
    2^120< mult p p- mult p (p-1) ∨
      ∀ k : ℕ, k∣p+1 → mult p (k*(p-1))=mult p (p-1) ∧
        mult k (p*(p-1))=mult k (p-1) := by
  rcases h.cube_order.1.eq_or_lt with hs|hs
  · exact .inr (fun _ => h.cube_flat hs.symm)
  obtain ⟨hp,hm,hg⟩ := h.cube_floor
  have hy : 2^122≤a (p-1) := by
    have h₀ : 2^122≤a 15120 := by
      rw [←table_eq _ (by decide) (by decide)]
      decide +kernel
    exact h₀.trans (increasing.monotone (by omega))
  obtain ⟨_,hv,hu⟩ := h.cube_order
  exact .inl (huge_gap hy ((Nat.mul_le_mul_right _ hm).trans hg) (by omega) (h.cube_refined_gap hs))

end A211384Track20
#print axioms A211384Track20.First.cube_refined
#print axioms A211384Track20.First.cube_refined_gap
#print axioms A211384Track20.First.cube_strong
