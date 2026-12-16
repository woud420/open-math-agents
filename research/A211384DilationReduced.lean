import A211384DilationHalf

/-!
# Two complementary divisors of the reduced term at the first failed row
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {i x z P A W g : ℕ}

/-- Remove the part of the term accounted for by the threshold, and
the part of the column accounted for by the common predecessor gcd. -/
def overlap (i x z P : ℕ) := (missing (a i) P).gcd (a z/common x)

theorem FirstRow.factor (h : FirstRow i x P) (hz : z=x ∨ z=x-1) :
    missing (missing (a i) P) (a z/common x) ∣ mult i z := by
  have hi := h.base
  have ha := pos _ (show 0 < i by omega)
  have hg : common x∣a z := by
    rcases hz with rfl|rfl
    · exact Nat.gcd_dvd_left ..
    exact Nat.gcd_dvd_right ..
  have hg' : common x∣P :=
    (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).trans h.step
  apply (lift_iff (missing_pos _ ha)).mp
  apply (lift_iff ha).mp
  obtain ⟨k,hk⟩ := hg'
  rw [hk,show common x*k*(a z/common x*mult i z)=mult i z*(common x*(a z/common x))*k by ring,
    Nat.mul_div_cancel' hg,←mult_eq]
  exact dvd_mul_of_dvd_left (term_dvd (dvd_mul_right ..)) _

theorem FirstRow.overlap_floor (h : FirstRow i x P) (hz : z=x ∨ z=x-1) :
    let R := overlap i x z P
    P<(a i).gcd P*R ∧ a i≤(a i-mult i z*P)*R ∧ a i/M i<R := by
  intro R
  have hi := h.base
  have hx := h.small
  have hp := h.level
  have ha := pos _ (show 0 < i by omega)
  have hl := (h.column hz).1
  let L := missing (a i) P
  let B := missing L (a z/common x)
  have h₀ : B*R=L := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have h₁ : L*(a i).gcd P=a i := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have h₂ : 0<B := missing_pos _ (missing_pos _ ha)
  have h₃ : B∣mult i z := h.factor hz
  have h₄ : B≤mult i z := Nat.le_of_dvd ((show 0 < i by omega).trans_le
    (mult_lower (by omega) _)) h₃
  have h₅ : 0<mult i z*P := Nat.mul_pos (h₂.trans_le h₄) (by omega)
  have h₆ : a i∣(a i-mult i z*P)*R := by
    rw [Nat.sub_mul]
    apply Nat.dvd_sub (dvd_mul_right ..)
    obtain ⟨b,hb⟩ := h₃
    rw [hb,show B*b*P*R=P*(B*R*b) by ring,h₀]
    exact (lift_iff ha).mpr (dvd_mul_right ..)
  have h₇ := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hl)
    (show 0<R from Nat.gcd_pos_of_pos_left _ (missing_pos _ ha))) h₆
  have h₈ := h.prior (i-1) (by omega) (by omega)
  have h₉ : mult (i-1) x<mult i z := by
    rcases hz with rfl|rfl
    · exact mult_increasing (by omega) (by omega)
    exact predecessor_order (by omega) (by omega)
  have h₁₀ := h₈.trans_lt (Nat.mul_lt_mul_of_pos_right h₉ (by omega))
  have h₁₁ := greedy i hi
  refine ⟨Nat.lt_of_mul_lt_mul_left (a:=B) ?_,h₇,?_⟩
  · rw [mul_comm ((a i).gcd P),←mul_assoc,h₀,h₁]
    exact (Nat.mul_le_mul_right P h₄).trans_lt hl
  have h₁₂ : a i < M i*R := h₇.trans_lt (Nat.mul_lt_mul_of_pos_right
    (show a i-mult i z*P<M i by omega)
    (Nat.gcd_pos_of_pos_left _ (missing_pos _ ha)))
  exact Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_div_cancel' (modulus_dvd hi)];exact h₁₂)

theorem FirstRow.overlap_coprime (h : FirstRow i x P) :
    (overlap i x x P).Coprime (overlap i x (x-1) P) := by
  have hi := h.base
  have hx := h.small
  have hg : 0<common x := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  exact Nat.Coprime.of_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
    (Nat.coprime_div_gcd_div_gcd hg)

theorem FirstRow.overlap_product (h : FirstRow i x P) :
    overlap i x x P * overlap i x (x-1) P ∣ missing (a i) P :=
  h.overlap_coprime.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)

end A211384Global
#print axioms A211384Global.FirstRow.overlap_floor
#print axioms A211384Global.FirstRow.overlap_product
