import A211384Track22FiniteSquareDilationRecord

/-!
# Quotients at the first boundary from short rational dilations
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


/-- The extra room at multipliers at least three allows the large
doubling quotient to be placed on an odd multiple before the boundary. -/
theorem Prior.dilation_quot (h : Prior n) (hp : 3≤p) (hn : p*x≤n)
    (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k) (hx : 2^(k+20*H+3)≤x) :
    2^(k-24*H)<Q p x^(20*H+1) := by
  obtain ⟨d,hd,hd',hr⟩ := dilation_record hh hk hu
  have h₀ := Nat.mul_le_mul_right x hp
  rw [show k+20*H+3=k+20*H+1+2 by omega,Nat.pow_add] at hx
  obtain ⟨i,hi,ho,ha,hb⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have hv := h.row (by decide : 0<2) hi hd (.inr ho) (by omega)
  have hm := Nat.mul_le_mul hv (term_mono ha)
  rw [quot] at hm
  have hq : Q 2 d≤Q p x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    exact Nat.le_trans hm (term_mono (by omega))
  exact Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_left hq _)

theorem Prior.dilation_interval (h : Prior n)
    (hy : 0<y) (hn : x<n) (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k)
    (hv : 2^(k+20*H+3)≤y) (hx : 2^(m+1)*y≤x) :
    2^((k-24*H)*m)*a y^(20*H+1)≤a x^(20*H+1) := by
  obtain ⟨d,hd,hd',hr⟩ := dilation_record hh hk hu
  rw [show k+20*H+3=k+20*H+1+2 by omega,Nat.pow_add] at hv
  obtain ⟨i,hi,ho,ha,hb⟩ := odd_above (by omega : 0<d) hy
  have he : 2^m*((i+1)*d)≤x+d := by
    rw [Nat.pow_succ,Nat.mul_assoc] at hx
    have h₀ : (i+1)*d≤2*y := by rw [Nat.succ_mul];omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₀) (Nat.le_trans hx (Nat.le_add_right _ _))
  have h₁ := h.repeat_odd hd hi ho he hn
  have h₂ := Nat.pow_le_pow_left (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono ha)) h₁) (20*H+1)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm m,Nat.pow_mul] at h₂
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr.le _)) h₂

theorem Prior.dilation_height (h : Prior n)
    (hn : x<n) (hh : 10≤H) (hk : k<2^H) (hu : 24*H≤k) (hx : 2^(k+20*H+2+m)≤x) :
    2^((k-24*H)*m)≤a x^(20*H+1) := by
  obtain ⟨d,hd,hd',hr⟩ := dilation_record hh hk hu
  have h₀ : 2^m*((1+1)*d)≤x+d := by
    have h₀ := Nat.mul_le_mul_left (2^m) (Nat.mul_le_mul_left 2 hd')
    rw [←Nat.pow_succ',←Nat.pow_add,show m+(k+20*H+1).succ=k+20*H+2+m by omega] at h₀
    exact Nat.le_trans h₀ (Nat.le_trans hx (Nat.le_add_right _ _))
  have h₁ := h.repeat_odd hd (by decide : 0<1) (by decide) h₀ hn
  have h₂ := Nat.pow_le_pow_left (Nat.le_trans (Nat.le_mul_of_pos_right _
    (positive (by omega : 0<1*d))) h₁) (20*H+1)
  rw [←Nat.pow_mul,Nat.mul_comm m,Nat.pow_mul] at h₂
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hr.le _) h₂

end A211384Rounding
#print axioms A211384Rounding.Prior.dilation_quot
#print axioms A211384Rounding.Prior.dilation_interval
#print axioms A211384Rounding.Prior.dilation_height
