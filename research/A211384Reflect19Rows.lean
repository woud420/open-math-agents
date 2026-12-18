import A211384Reflect19Adjacent

/-!
# Earlier unit steps from a quotient at the opposite prime

Let r≤l be an odd prime and suppose r−1 divides p−1.
At an aligned pair, Q_r(p)≥a(r), and equality makes rp bad.
If Q_r(p)>a(r), the two offsets Q_r(p)−a(r), Q_r(q)−a(r)
have product divisible by a(r). Any prime power dividing a(r)
divides at least one offset. These give descent criteria
requiring only Q_r(q) and small terms.
-/

namespace A211384Reflect19

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 2500000

variable {n p q l V c i j r s R k : ℕ}

namespace Aligned

theorem coprime (h : Aligned n p q l V) :
    (a p).Coprime (a q) ∧ (a p).Coprime (a l) ∧ (a q).Coprime (a (l+1)) := by
  have h₀ : (a n).Coprime (a (n-1)) := by rw [h.bad.2.2.2.2];simp
  have h₁ := term_dvd (show p∣n by rw [h.first];exact dvd_mul_left ..)
  have h₂ := term_dvd (show q∣n-1 by rw [h.second];exact dvd_mul_left ..)
  exact ⟨(h₀.of_dvd_left h₁).of_dvd_right h₂,
    (h₀.of_dvd_left h₁).of_dvd_right (term_dvd (by rw [h.second];exact dvd_mul_right ..)),
    (h₀.symm.of_dvd_left h₂).of_dvd_right (term_dvd (by rw [h.first];exact dvd_mul_right ..))⟩

private theorem split_offsets {A X Y B C : ℕ} (he : X.Coprime Y)
    (h₀ : A∣B*X) (h₁ : A∣C*Y) :
    A∣(B-A)*(C-A) ∧ ∀ s j, Nat.Prime s → s^j∣A → s^j∣B-A ∨ s^j∣C-A := by
  have h₂ : A∣(B-A)*X := by
    rw [Nat.sub_mul]
    exact Nat.dvd_sub h₀ (dvd_mul_right ..)
  have h₃ : A∣(C-A)*Y := by
    rw [Nat.sub_mul]
    exact Nat.dvd_sub h₁ (dvd_mul_right ..)
  constructor
  · have h₄ := dvd_mul_of_dvd_left h₂ (C-A)
    have h₅ := dvd_mul_of_dvd_left h₃ (B-A)
    rw [mul_right_comm,mul_comm ((B-A)*(C-A))] at h₄
    rw [mul_right_comm,mul_comm (C-A),mul_comm ((B-A)*(C-A))] at h₅
    have h₇ := Nat.dvd_gcd h₄ h₅
    rwa [Nat.gcd_mul_right,he.gcd_eq_one,one_mul] at h₇
  intro s j hs hd
  rcases em (s∣X) with h|h
  · exact Or.inr (((he.of_dvd_left h).pow_left _).dvd_of_dvd_mul_right (hd.trans h₃))
  exact Or.inl (((hs.coprime_iff_not_dvd.mpr h).pow_left _).dvd_of_dvd_mul_right (hd.trans h₂))

theorem row_offsets (h : Aligned n p q l V) (c : ℕ) :
    a c∣(mult c p-a c)*(mult c q-a c) ∧
    ∀ s j, Nat.Prime s → s^j∣a c → s^j∣mult c p-a c ∨ s^j∣mult c q-a c := by
  exact split_offsets h.coprime.1 (by rw [←mult_eq];exact term_dvd (dvd_mul_right ..))
    (by rw [←mult_eq];exact term_dvd (dvd_mul_right ..))

theorem row_descent (h : Aligned n p q l V) (hr : r.Prime) (hr' : 3≤r)
    (hl : r≤l) (hd : r-1∣p-1) (ht : mult r p≤a r) : Bad (r*p) ∧ Earlier n := by
  have hp := h.cofactor.2.2
  have hv := previous_multiple h.left hr hr' (by omega) hd
    (by rw [mult_eq];exact Nat.mul_le_mul_right _ ht)
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left (show p-1<p by omega) hr.pos)
  rw [hv,mult_eq r p] at h₀
  have h₁ := OMA.A211384.prime_increment p h.odd h.left
  have h₂ := increasing (show r<p-1 by omega)
  have h₃ : a r≤ mult r p := by
    by_contra! hh
    have h₄ := Nat.mul_le_mul_right (a p) hh
    rw [Nat.succ_mul] at h₄
    have h₅ : a r*a p=a r*a (p-1)+a r := by rw [h₁,mul_add,mul_one]
    omega
  have ht' := product_unit h.left hr hr' (by omega) hd (by rw [mult_eq,le_antisymm ht h₃])
  have hr₀ := Nat.mul_lt_mul_of_pos_left (show 1<p by omega) hr.pos
  have h₄ : 11≤r*p := by have := Nat.mul_le_mul hr' (show 4≤p by omega);omega
  have h₅ : r*p≠25 := by
    intro hz
    have h₆ : r∣5*5 := by rw [show 5*5=r*p by omega];exact dvd_mul_right ..
    have h₇ := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp
      ((hr.dvd_mul.mp h₆).elim id id)
    rw [h₇] at hz;omega
  have h₆ : ¬(r*p).Prime := fun hh =>
    ((Nat.dvd_prime hh).mp (dvd_mul_right r p)).elim (by omega) (by omega)
  have h₇ : Bad (r*p) := ⟨by omega,h₆,by omega,h₅,ht'⟩
  exact ⟨h₇,r*p,by rw [h.first];exact Nat.mul_lt_mul_of_pos_right (by omega) h.left.pos,h₇⟩

theorem offset_lower (h : Aligned n p q l V) (hr : r.Prime) (hr' : 3≤r)
    (hl : r≤l) (hd : r-1∣p-1) (he : ¬Earlier n) :
    a r < mult r p ∧ mult r p≤ mult r q ∧
    a r < (mult r q-a r)^2 ∧ (∀ s j, Nat.Prime s → s^j∣a r → a r+s^j≤ mult r q) ∧
    (r∣l ∨ r∣l+1 → 2*a r≤ mult r q) := by
  have h₀ : a r < mult r p := lt_of_not_ge fun hh => he (h.row_descent hr hr' hl hd hh).2
  have h₁ := h.monotone hl (Nat.sub_le p 1) h.order.le le_rfl
  have h₂ := h.row_offsets r
  have h₃ := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt h₀)
    (Nat.sub_pos_of_lt (h₀.trans_le h₁))) h₂.1
  have h₄ := pos r hr.pos
  have h₅ : 3≤a r := hr'.trans (increasing.id_le _)
  have h₆ (t : ℕ) (ha : a r< mult r t) (hb : a r∣mult r t) : 2*a r≤ mult r t := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt ha) (Nat.dvd_sub hb dvd_rfl);omega
  refine ⟨h₀,h₁,?_,?_,?_⟩
  · rcases h₁.eq_or_lt with hh|hh
    · have h₇ := scale_constant_dvd (by have := h.odd;have := h.order;omega : 3≤q) h.right
        (le_antisymm (h.monotone hl (by have := h.order;omega) (Nat.sub_le q 1) le_rfl)
          (hh ▸ h.monotone hl (Nat.sub_le p 1) (by have := h.order;omega) (Nat.sub_le q 1)))
      have h₈ := h₆ q (h₀.trans_le h₁) h₇
      nlinarith [Nat.pow_le_pow_left (show a r≤ mult r q-a r by omega) 2]
    rw [sq]
    exact h₃.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  · intro s j hs hd'
    rcases h₂.2 s j hs hd' with hh|hh
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) hh;omega
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (h₀.trans_le h₁)) hh;omega
  rintro (hh|hh)
  · exact (h₆ p h₀ ((h.coprime.2.1.symm.of_dvd_left (term_dvd hh)).dvd_of_dvd_mul_right
      (by rw [←mult_eq];exact term_dvd (dvd_mul_right ..)))).trans h₁
  exact h₆ q (h₀.trans_le h₁) ((h.coprime.2.2.symm.of_dvd_left (term_dvd hh)).dvd_of_dvd_mul_right
    (by rw [←mult_eq];exact term_dvd (dvd_mul_right ..)))

end Aligned
end A211384Reflect19
#print axioms A211384Reflect19.Aligned.row_offsets
#print axioms A211384Reflect19.Aligned.row_descent
#print axioms A211384Reflect19.Aligned.offset_lower
