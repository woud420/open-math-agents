import A211384Track22ActualShiftDrop

/-!
# Disjoint intervals for small divisors with no base-size restriction
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem deletion_separate (hx : z=x*d) (hy : z=y*b)
    (hz : 1 < z) (ho : p ≠ 2 ∨ ¬2 ∣ d) (hv : p ≠ 2 ∨ ¬2 ∣ b)
    (hd : d < b) (hq : d*b ≤ q) :
    q*y + (if p=2 then 2 else 1)*z ≤ q*x := by
  let t := if p=2 then 2 else 1
  have ht : d+t ≤ b := by unfold t;split <;> omega
  have h₁ := Nat.pos_of_mul_pos_left (show 0 < x*d by omega)
  have h₂ := Nat.pos_of_mul_pos_left (show 0 < y*b by omega)
  have hl := Nat.mul_le_mul_left (q*z) ht
  rw [Nat.mul_add] at hl
  have hg := Nat.mul_le_mul_left (t*z) hq
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos h₁ h₂)
  rw [Nat.add_mul,show q*y*(d*b)=q*z*d by rw [hy];ac_rfl,
    show q*x*(d*b)=q*z*b by rw [hx];ac_rfl]
  rw [show t*z*q=q*z*t by ac_rfl] at hg
  change q*z*d+t*z*(d*b) ≤ q*z*b
  omega

open Finset

def smallDeletes (p q z : ℕ) : Finset ℕ :=
  z.divisors.filter fun d => (p ≠ 2 ∨ ¬2 ∣ d) ∧ (p+2)*d ≤ q ∧ d*d ≤ q

theorem count_small (h : Peak p q z) (hw : Widest p q z) :
    (smallDeletes p q z).card ≤ (largeFalls p z (q*z)).card := by
  classical
  have spec (d) (hd : d ∈ smallDeletes p q z) :
      z=z/d*d ∧ (p ≠ 2 ∨ ¬2 ∣ d) ∧ (p+2)*d ≤ q ∧ d*d ≤ q := by
    have hf := mem_filter.mp hd
    exact ⟨(Nat.div_mul_cancel (Nat.mem_divisors.mp hf.1).1).symm,hf.2⟩
  have hex (d : ℕ) : ∃ i, d ∈ smallDeletes p q z → WindowHit p z (q*(z/d)) i := by
    by_cases hd : d ∈ smallDeletes p q z
    · obtain ⟨he,ho,hk,_⟩ := spec d hd
      obtain ⟨i,hi⟩ := short_window h hw ho hk he
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => False.elim (hd h')⟩
  choose f hf using hex
  have ord (d b) (hd : d ∈ smallDeletes p q z) (hb : b ∈ smallDeletes p q z) (hl : d < b) :
      f b < f d := by
    obtain ⟨hx,ho,_,_⟩ := spec d hd
    obtain ⟨hy,hv,_,ht⟩ := spec b hb
    have he := deletion_separate hx hy h.base ho hv hl ((Nat.mul_le_mul_right _ hl.le).trans ht)
    have := (hf b hb).2.1
    have := (hf d hd).2.2.1
    omega
  refine card_le_card_of_injOn f ?_ ?_
  · intro d hd
    obtain ⟨hz,hi,_,g,hp,hl,_⟩ := hf d hd
    have ht := Nat.mul_le_mul_left q (Nat.div_le_self z d)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hz,hp,g.low _ le_rfl hi,g.high,hl⟩
  intro d hd b hb he
  rcases Nat.lt_trichotomy d b with hl|hl|hl
  · exact False.elim ((ord _ _ hd hb hl).ne he.symm)
  · exact hl
  exact False.elim ((ord _ _ hb hd hl).ne he)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.deletion_separate
#print axioms A211384Rounding.LastFall.count_small
