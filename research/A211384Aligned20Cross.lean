import A211384Aligned20Cap

/-!
# An unconditional comparison on the divisors of the two cofactors
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

/-- A strict drop with both primes and the base restricted to the original rectangle. -/
def Cross (l k t : ℕ) : Prop :=
  ∃ r s x y, Nat.Prime r ∧ Nat.Prime s ∧ r*x∣l ∧ s*y∣k ∧
    mult r (s*(t*x*y)) < mult r (t*x*y)

theorem switch_row (_hx : 0<x) (hy : 0<y) (ht : 0<t)
    (hh : mult x (y*t) < mult x t) : mult y (x*t) < mult y t := by
  have h₀ := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right hh (pos _ ht)) (pos _ (Nat.mul_pos hy ht))
  rw [←mult_eq x t,mul_right_comm,←mult_eq x (y*t)] at h₀
  apply Nat.lt_of_mul_lt_mul_right (a:=a (x*t))
  apply Nat.lt_of_mul_lt_mul_right (a:=a t)
  rw [←mult_eq,mul_right_comm,←mult_eq,mul_left_comm y,mul_comm (a (y*t))]
  exact h₀

theorem find_cross (hl : 0<l) (hk : 0<k) (ht : 0<t)
    (h : mult l (k*t)< mult l t) : Cross l k t := by
  rw [mul_comm k] at h
  obtain ⟨s,y,hs,hy,hh⟩ := local_drop hk h
  have hy' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hy hk)
  rw [mul_comm _ s] at hh
  have h₀ := switch_row hl hs.pos (Nat.mul_pos ht hy') hh
  rw [mul_comm l] at h₀
  obtain ⟨r,x,hr,hx,h₁⟩ := local_drop hl h₀
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hx hl)
  rw [mul_comm _ r,mul_right_comm t y] at h₁
  exact ⟨r,s,x,y,hr,hs,hx,hy,switch_row hs.pos hr.pos
    (Nat.mul_pos (Nat.mul_pos ht hx') hy') h₁⟩

theorem cross_decrease (h : Aligned n p q l V) (hh : Cross l (l+1) (q-p)) : Decrease n := by
  obtain ⟨r,s,x,y,hr,hs,hx,hy,h₁⟩ := hh
  have hx₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hx h.size)
  have hk : 0<l+1 := by omega
  have hy₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hy hk)
  refine ⟨r,s,(q-p)*x*y,hr,hs,?_,?_,?_,h₁⟩
  · by_contra! h'
    have : 2∣l := h'.1 ▸ (dvd_mul_right r x).trans hx
    have : 2∣l+1 := h'.2 ▸ (dvd_mul_right s y).trans hy
    omega
  · exact (h.grid_gap.1.trans (Nat.le_mul_of_pos_right _ hx₀)).trans (Nat.le_mul_of_pos_right _ hy₀)
  rw [show r*s*((q-p)*x*y)=(s*y)*(r*x)*(q-p) by ring]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.le_of_dvd hk hy) (Nat.le_of_dvd h.size hx))).trans_lt h.grid_gap.2

theorem cross_split (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p)) :
    a q-a p=a (q-p) ∧ mult l (q-p)=V ∧ mult (l+1) (q-p)=V+1 := by
  obtain ⟨B,f,hB⟩ := h.grid
  have h₀ := le_of_not_gt (mt (find_cross h.size (by omega : 0<l+1)
    (Nat.sub_pos_of_lt h.order)) he)
  rw [f.left,f.across] at h₀
  have hv : 0<V := by
    rw [←h.quotients.2.1];exact h.size.trans (mult_lower h.right.pos _)
  have h₁ := Nat.le_of_mul_le_mul_left (show V*B≤V*1 by omega) hv
  have h₂ := f.factor
  have h₃ := f.left
  have h₄ := f.right
  rw [show B=1 by omega,mul_one] at hB h₃ h₄
  exact ⟨hB,h₃,h₄⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.cross_decrease
#print axioms A211384Reflect19.Aligned.cross_split
