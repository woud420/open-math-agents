import A211384AdjacentPlateau
import A211384ScaleTransfer
import A211384GreedyProducts
import A211384DilationSixthMiddle
import A211384ScaleDensity

/-!
# Simultaneous monotonicity across the prime pair

At a bad unit step n=(l+1)p with n−1=lq and consecutive
quotients U=V+1, every row Q_c(i) with c≤l is nondecreasing
on [p−1,q]. This holds regardless of the existence of
earlier bad indices.
-/

namespace A211384Reflect19

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 2500000

variable {n p q l V c i j r s R k : ℕ}

structure Aligned (n p q l V : ℕ) : Prop where
  bad : Bad n
  left : p.Prime
  right : q.Prime
  odd : 3≤p
  order : p<q
  size : 1≤l
  first : n=(l+1)*p
  second : n-1=l*q
  top : a n=a p*(V+1)
  prior : a (n-1)=a q*V

namespace Aligned

theorem cofactor (h : Aligned n p q l V) :
    p-1=l*(q-p) ∧ q-1=(l+1)*(q-p) ∧ l+1<p := by
  have h₀ := h.first
  have h₁ := h.second
  have h₂ := h.bad.1
  have h₃ := h.left.eq_two_or_odd.resolve_left (by have := h.odd;omega)
  have h₄ := h.right.eq_two_or_odd.resolve_left (by have := h.order;have := h.odd;omega)
  have h₅ := Nat.mul_le_mul_left l (show 2≤q-p by have := h.order;omega)
  rw [add_mul,one_mul] at h₀
  rw [Nat.mul_sub] at h₅
  rw [add_mul,one_mul,Nat.mul_sub]
  have := h.size
  have := h.order
  have := h.odd
  omega

theorem quotients (h : Aligned n p q l V) :
    mult (l+1) p=V+1 ∧ mult l q=V ∧
    mult (l+1) (p-1)=V+1 ∧ mult l (q-1)=V ∧
    a (l+1)∣V+1 ∧ a l∣V := by
  have h₀ : mult (l+1) p=V+1 :=
    Nat.eq_of_mul_eq_mul_right (pos _ h.left.pos)
      (by rw [←mult_eq,←h.first,h.top,mul_comm])
  have h₁ : mult l q=V :=
    Nat.eq_of_mul_eq_mul_right (pos _ h.right.pos)
      (by rw [←mult_eq,←h.second,h.prior,mul_comm])
  obtain ⟨_,h₂,h₃,_⟩ := consecutive_transfer (by have := h.size;omega : 2≤l+1)
    h.odd (by rw [←h.first,h.second,Nat.add_sub_cancel]) (h.first ▸ h.bad)
    (by rw [Nat.add_sub_cancel,h₀,h₁]) (OMA.A211384.prime_increment p h.odd h.left)
  rw [Nat.add_sub_cancel] at h₂
  exact ⟨h₀,h₁,h₃.trans h₀,h₂.trans h₁,
    h₀ ▸ scale_constant_dvd h.odd h.left h₃,h₁ ▸ scale_constant_dvd
      (by have := h.odd;have := h.order;omega) h.right h₂⟩

theorem cap (h : Aligned n p q l V) (hc : c≤l) (hi : p≤ i) (hj : i≤q) :
    mult c i ≤ V := by
  have h₀ : 0< i := h.left.pos.trans_le hi
  exact ((mult_increasing h₀).monotone hc).trans
    (A211384Adjacent.upper h.bad h.second h.top hi hj)

theorem width (h : Aligned n p q l V) :
    V*(a q-a p)=a (p-1) ∧ V<a p := by
  have h₀ := h.odd
  have h₁ := increasing h.order
  have h₂ := h.bad.2.2.2.2
  rw [h.top,h.prior,mul_add,mul_one,mul_comm (a q),mul_comm (a p)] at h₂
  have h₃ := OMA.A211384.prime_increment p h₀ h.left
  have h₄ := Nat.mul_le_mul_right V h₁
  rw [Nat.succ_mul,mul_comm (a p),mul_comm (a q)] at h₄
  rw [Nat.mul_sub]
  omega

private theorem row_move (hc : mult c j≤V) (hij : i≤j)
    (hw : V*(a j-a i)<a i) : mult c i≤ mult c j := by
  have h₂ := increasing.monotone (Nat.mul_le_mul_left c hij)
  rw [mult_eq c i,mult_eq c j] at h₂
  have h₃ := Nat.mul_le_mul_right (a j-a i) hc
  rw [Nat.mul_sub] at h₃
  by_contra! hh
  have h₈ := Nat.mul_le_mul_right (a i) hh
  rw [Nat.succ_mul] at h₈
  omega

theorem monotone (h : Aligned n p q l V) (hc : c≤l) (hi : p-1≤ i)
    (hij : i≤j) (hj : j≤q) : mult c i≤ mult c j := by
  have h₀ := h.odd
  by_cases hh : j<p
  · rw [show i=j by omega]
  have h₁ := h.cap hc (by omega) hj
  have h₂ (k : ℕ) (hk : p≤k) (hk' : k≤j) : mult c k≤ mult c j := by
    apply row_move h₁ hk'
    have h₃ := increasing.monotone hj
    have h₄ := increasing.monotone hk
    have h₅ := increasing (show p-1<k by omega)
    exact (Nat.mul_le_mul_left V (show a j-a k≤a q-a p by omega)).trans_lt
      (h.width.1.trans_lt h₅)
  rcases lt_or_ge i p with h₃|h₃
  · apply le_trans _ (h₂ p le_rfl (by omega))
    have h₄ := h.width.1
    have h₅ := increasing (show p<q-1 by
      have := h.left.eq_two_or_odd.resolve_left (by omega)
      have := h.right.eq_two_or_odd.resolve_left (by have := h.order;omega)
      have := h.order
      omega)
    have h₆ := increasing (show q-1<q by have := h.order;omega)
    have h₇ := Nat.mul_le_mul_left V (show 2≤a q-a p by omega)
    rw [mul_two] at h₇
    have h₈ : 0<V := by rw [←h.quotients.2.1];exact h.size.trans (mult_lower h.right.pos _)
    rw [show i=p-1 by omega]
    apply row_move (h.cap hc le_rfl h.order.le) (by omega)
    rw [OMA.A211384.prime_increment p h.odd h.left,Nat.add_sub_cancel_left,mul_one]
    omega
  exact h₂ i h₃ hij

end Aligned
end A211384Reflect19
#print axioms A211384Reflect19.Aligned.quotients
#print axioms A211384Reflect19.Aligned.monotone
