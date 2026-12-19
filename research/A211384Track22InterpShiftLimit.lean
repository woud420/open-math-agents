import A211384Track22InterpShiftTable

/-!
# Modulus estimates at a first small doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ShiftLimit (x : Nat) := ∀ d y, 1<d → ¬2∣d → x=d*y → y≤28

theorem ShiftLimit.odd (h : ShiftLimit x) (hl : 339≤x) (ho : ¬2∣x) :
    modulus x≤a 28*a 28 := by
  have ha := positive (by decide : 0<28)
  by_cases hp : IsPrime x
  · have ht : modulus x∣1 := by
      apply (part_spec ..).mpr
      intro d _ hd hh
      have he := (hp.factors d hh).resolve_right (by omega)
      rw [he,show a 1=1 by decide]
      exact Nat.dvd_refl _
    have := Nat.eq_one_of_dvd_one ht
    have := Nat.mul_pos ha ha
    omega
  obtain ⟨r,y,hr,he,hy,hv⟩ := big_factor (by omega : 1<x) hp
  have h₁ := h r y hr.large (by intro hh; exact ho (Nat.dvd_trans hh ⟨y,he⟩)) he
  have h₂ := h y r hy (by intro hh;exact ho (Nat.dvd_trans hh ⟨r,by rwa [Nat.mul_comm]⟩))
    (by rwa [Nat.mul_comm])
  have h₃ : IsPrime y := by
    apply Classical.byContradiction
    intro hc
    obtain ⟨s,z,hs,hz,hz',hm⟩ := big_factor hy hc
    have h₄ : x=s*(r*z) := by rw [he,hz,Nat.mul_left_comm]
    have h₅ := h s (r*z) hs.large (by intro hh;exact ho (Nat.dvd_trans hh ⟨r*z,h₄⟩)) h₄
    have h₆ : 6≤z := by
      apply Nat.le_of_not_lt
      intro hu
      have h₇ := Nat.mul_le_mul (by omega : z≤5) (by omega : z≤5)
      have h₈ := Nat.le_of_mul_le_mul_right (by rwa [←hz] : s*z≤z*z) (by omega : 0<z)
      have h₉ := Nat.mul_le_mul (by omega : s≤5) h₅
      omega
    have h₈ := Nat.mul_le_mul_left s h₆
    have h₉ := Nat.mul_le_mul (by rw [Nat.mul_comm s 6] at h₈;omega : s≤5) h₅
    omega
  rw [he]
  exact Nat.le_trans (semi_mod hr h₃) (Nat.mul_le_mul (term_mono h₂) (term_mono h₁))

theorem ShiftLimit.even (h : ShiftLimit (2*v)) (hl : 339≤2*v) :
    modulus (2*v)≤4*a v := by
  let b := if 8∣v then 4 else if 2∣v ∧ ¬4∣v then 2 else 3
  have hp : 0<b ∧ b≤4 := by unfold b; split <;> first | decide | split <;> decide
  have hh : K 2 v ∣ b := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨r,x,hr,ho,he,hd⟩ := factor_missing twoPrime (by omega) hn
    have hi := odd_prime_not_even hr (by have := hr.large;omega)
    have hx := h r (2*x) hr.large hi (by rw [he,Nat.mul_left_comm])
    have ht : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
    have no (d j : Nat) (hd : 1<d) (ho : ¬2∣d) (hf : x=d*j) : False := by
      have hv := h d (2*(r*j)) hd ho (by rw [he,hf,Nat.mul_left_comm r d,
        Nat.mul_left_comm 2 d])
      have hd' : d≤13 := by
        have h₁ := Nat.le_mul_of_pos_right d (Nat.pos_of_mul_pos_left (by omega : 0<d*j))
        omega
      have h₁ : 2*v=d*(2*(r*j)) := by rw [he,hf,Nat.mul_left_comm r d,Nat.mul_left_comm 2 d]
      have h₃ : 13≤d := by
        apply Nat.le_of_not_lt
        intro hs
        have := Nat.mul_le_mul (by omega : d≤12) hv
        omega
      have h₄ : j=1 := by
        have := Nat.pos_of_mul_pos_left (by omega : 0<d*j)
        have := Nat.mul_le_mul_right j h₃
        omega
      rw [h₄,Nat.mul_one] at hv h₁
      have h₅ := Nat.mul_le_mul hd' (by omega : 2*r≤26)
      omega
    have hg : x=1 ∨ x=2 ∨ x=4 ∨ x=8 := by
      by_cases hu : 2∣x
      · by_cases hv : 4∣x
        · by_cases hw : x=12
          · exact False.elim (no 3 4 (by decide) (by decide) hw)
          omega
        by_cases hw : x=2
        · omega
        exact False.elim (no (x/2) 2 (by omega) (by omega) (by omega))
      by_cases hw : x=1
      · omega
      exact False.elim (no x 1 (by omega) hu (by omega))
    apply hd
    apply Nat.dvd_trans (residual_dvd ..)
    rcases hg with rfl|rfl|rfl|rfl
    · rw [show Q 2 1=3 by decide,show b=3 by unfold b;split <;> first | omega | split <;> omega];decide
    · rw [show Q 2 2=2 by decide,show b=2 by unfold b;split <;> first | omega | split <;> omega];decide
    · rw [show Q 2 4=3 by decide,show b=3 by unfold b;split <;> first | omega | split <;> omega];decide
    · rw [show Q 2 8=4 by decide,show b=4 by unfold b;split <;> omega];decide
  rw [←pitch (by decide : 1<2) (by omega : 0<v)]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_dvd hp.1 hh) hp.2)

end A211384Rounding
#print axioms A211384Rounding.ShiftLimit.odd
#print axioms A211384Rounding.ShiftLimit.even
