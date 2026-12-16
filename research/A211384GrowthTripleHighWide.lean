import A211384GrowthTripleHighRatio

/-!
# A stronger two-window bound
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}
variable {c G C a₁ b₁ a₂ b₂ : ℕ}
theorem wide_overlap (he : ¬Decrease N)
    (h₁ : G*a b₁ ≤ C*a a₁) (h₂ : G*a b₂ ≤ C*a a₂)
    (ht : 48000≤a₁) (hs : a₂≤b₁) (hl : 3*a₁<b₂) (hu : b₂<N) (hg : 0<G) :
    2^128*G^2 < C^2 := by
  have hh := Nat.mul_le_mul_right (a a₁) (high_triple he ht (by omega))
  rw [←mult_eq] at hh
  have h₃ := hh.trans_lt (increasing hl)
  have h₄ := h₂.trans (Nat.mul_le_mul_left _ (increasing.monotone hs))
  apply Nat.lt_of_mul_lt_mul_right (a:=a a₁)
  calc
    _ = G*(G*(2^128*a a₁)) := by ring
    _ < G*(G*a b₂) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h₃ hg) hg
    _ ≤ G*(C*a b₁) := Nat.mul_le_mul_left _ h₄
    _ = C*(G*a b₁) := by ring
    _ ≤ C*(C*a a₁) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring


theorem wide_window (hp : 2≤p) (hq : ratio p*k<q) (hr : 1<r)
    (hk : 0<k) (ho : ¬2∣p) (hx : 0<x) (hl : 0<l) (hl' : l≤ratio p)
    (hx' : x*(ratio p+l) ≤ 2*p*ratio p)
    (hx₀ : ¬2∣x) (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C) :
    G*a (x*(l*k)*r) ≤ C*a (p*(l*k)*r) := by
  let m := l*k
  let y := (q+m-1)/m
  have hm : 0 < m := Nat.mul_pos hl hk
  have hb : q ≤ y*m ∧ y*m < q+m := by
    have h₀ := Nat.div_mul_le_self (q+m-1) m
    have h₁ := Nat.mod_lt (q+m-1) hm
    have h₂ := Nat.mod_add_div (q+m-1) m
    rw [mul_comm m] at h₂
    unfold y
    omega
  have hh : x*y*m < 2*p*q := by
    have h₀ := Nat.mul_le_mul_right q hx'
    have h₁ := Nat.mul_lt_mul_of_pos_left hq hl
    have h₂ := Nat.mul_lt_mul_of_pos_left (hb.2.trans_le (show q+m ≤ q+l*k by rfl))
      (show 0<ratio p by omega)
    have h₃ : ratio p * (y*m) < (ratio p+l)*q := by
      rw [mul_add] at h₂
      rw [add_mul]
      rw [show ratio p*(l*k) = l*(ratio p*k) by ring] at h₂
      omega
    apply Nat.lt_of_mul_lt_mul_right (a:=ratio p)
    apply lt_of_lt_of_le _ (show x*(ratio p+l)*q ≤ 2*p*q*ratio p by rwa [mul_right_comm (2*p) q])
    rw [show x*y*m*ratio p=x*(ratio p*(y*m)) by ring, mul_assoc x (ratio p+l)]
    exact Nat.mul_lt_mul_of_pos_left h₃ hx
  rw [←mul_assoc 2,←mul_assoc 2] at he h
  have hq' := (Nat.mul_le_mul_right k hl').trans_lt hq
  have hh' : 0 < y*(l*k) := by change 0 < y*m;omega
  exact interval he h (by omega) hr hm hx
    (Nat.pos_of_mul_pos_right hh') (.inl ho) (.inl hx₀)
    (Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
    (Nat.mul_lt_mul_of_pos_right hh (by omega)) hb.1
end A211384GrowthTriple
#print axioms A211384GrowthTriple.wide_overlap
#print axioms A211384GrowthTriple.wide_window
