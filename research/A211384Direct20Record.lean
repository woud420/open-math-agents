import A211384Aligned20Cap

/-!
# Simultaneous records for the quotients at the aligned gap

At an aligned pair with no earlier prime-scale decrease, the gap
t=q-p maximizes Q_r over all j>1 with a multiple in [p-1,q-1].
This holds for every divisor r of l when the chosen multiplier is
odd and for every odd divisor without any restriction. In particular,
every odd divisor has this maximum on 2≤j≤⌊(l+1)t/l⌋.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple A211384Reflect19
variable {r s j : ℕ}

theorem multiple_record (h : Aligned n p q l V) (he : ¬Decrease n)
    (hr : r∣l) (hj : 1<j) (ho : ¬2∣r ∨ ¬2∣s)
    (hs : p-1≤ s*j) (ht : s*j≤q-1) :
    mult r j ≤ mult r (q-p) := by
  have hr' := Nat.pos_of_dvd_of_pos hr h.size
  have hr₀ := Nat.le_of_dvd h.size hr
  have hp := h.odd
  have hs' := Nat.pos_of_mul_pos_right (show 0 < s*j by omega)
  have h₁ := Nat.mul_le_mul hr₀ ht
  have h₂ := h.grid_gap.2
  rw [h.cofactor.2.1,←mul_assoc l,mul_comm l (l+1)] at h₁
  have h₃ := mono_product he hr' hj hs' ho (by rw [mul_assoc];exact h₁.trans_lt h₂)
  rw [←h.row_at_right he hr]
  exact h₃.trans (h.monotone hr₀ hs ht (Nat.sub_le q 1))

private theorem multiple_exists (h : Aligned n p q l V) (hj : 1<j)
    (hb : l*j≤q-1) : ∃ s, p-1≤ s*j ∧ s*j≤q-1 := by
  by_cases hh : q-p≤j
  · have h₀ := Nat.mul_le_mul_left l hh
    rw [←h.cofactor.1] at h₀
    exact ⟨l,h₀,hb⟩
  let s := (p-1)/j
  have h₀ : s*j≤p-1 := Nat.div_mul_le_self _ _
  have h₁ : p-1<(s+1)*j := by
    by_contra! hh
    have h₂ : s+1 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr hh
    omega
  have hp := h.odd
  refine ⟨s+1,h₁.le,?_⟩
  rw [add_mul,one_mul]
  omega

theorem simultaneous_record (h : Aligned n p q l V) (he : ¬Decrease n)
    (hr : r∣l) (ho : ¬2∣r) (hj : 1<j) (hb : l*j≤q-1) :
    mult r j ≤ mult r (q-p) := by
  obtain ⟨s,hs,ht⟩ := multiple_exists h hj hb
  exact multiple_record h he hr hj (.inl ho) hs ht

theorem even_record (h : Aligned n p q l V) (he : ¬Decrease n)
    (hr : r∣l) (hj : 1<j) (hb : 2*j≤q-p) :
    mult r j ≤ mult r (q-p) := by
  let s := (p-1)/j
  have h₀ : s*j≤p-1 := Nat.div_mul_le_self _ _
  have h₁ : p-1<(s+1)*j := by
    by_contra! hh
    have h₂ : s+1 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr hh
    omega
  have hp := h.odd
  rw [add_mul,one_mul] at h₁
  by_cases hh : 2∣s+1
  · exact multiple_record h he hr hj (.inr (show ¬2∣s+2 by omega))
      (by rw [add_mul];omega) (by rw [add_mul];omega)
  exact multiple_record h he hr hj (.inr hh)
    (by rw [add_mul,one_mul];omega) (by rw [add_mul,one_mul];omega)

end A211384Direct20
#print axioms A211384Direct20.multiple_record
#print axioms A211384Direct20.simultaneous_record
#print axioms A211384Direct20.even_record
