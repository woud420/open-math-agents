import A211384Track22FinitePowerProductEnd

/-!
# Reading off the forced prices for the sequence

If the second jump is one then the first jump J satisfies
J=1+h(Z−B). The square multiplier is determined by Z−B.
-/

namespace A211384Rounding.PowerLoss

variable {p h B Z J : ℕ}

theorem cube_prime_price (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hB : a (p^2)=a p*B) (hZ : a (p*(p+1))=a p*Z)
    (hj : a (p^2) = a (p^2-1)+J) :
    B < Z ∧ 2 ≤ J ∧ J ≤ a p ∧ 0 < h ∧
    Q (p-1) (cyclo p)+1=a p ∧ Q (p-1) (p*(p+1))+h=Q (p-1) (cyclo p) ∧
    h*(Z-B)+1 = J ∧ (a p-1)*(Z-B)+1=(h+1)*B := by
  have he := cube_near hp hl ht hs hu hn
  have hx := above hp.one_lt
  have h₁ := (geometric_scale hp.one_lt (power_index hp.one_lt (by decide : 2 ≤ 2))
    (T:=p+1) (by rw [Nat.mul_comm,← Nat.pow_two_sub_pow_two,one_pow]) (H:=cyclo p) rfl)
  have hz : B < Z := Nat.lt_of_mul_lt_mul_left
    (by rw [←hB,←hZ];exact strict_index h₁.1 : a p*B < a p*Z)
  have hi := Nat.pow_le_pow_left hl 2
  have h₂ := strict_index (show p^2-1 < p^2 by omega)
  have h₃ : 2 ≤ J := by
    by_contra! H
    apply hn
    refine ⟨p^2,Nat.pow_lt_pow_right hp.one_lt (by decide),by omega,
      Nat.Prime.not_prime_pow (by decide),by omega,by omega,?_⟩
    rw [←a_eq,←a_eq];omega
  have h₄ : J ≤ a p := by have := (square_bounds hp (by omega)).2;omega
  have h₅ : a p ≤ B := by
    have ha := single_chain hp (by omega) hu (show 1+1 ≤ 3 by decide)
    rw [pow_one,pow_one,show 1+1=2 by rfl,hB] at ha
    exact Nat.le_of_mul_le_mul_left ha (positive hp.pos)
  have h₆ : (a p+h)*(a p*B)=Q (p-1) (cyclo p)*(a p*Z+1)+1 := by
    rw [←hB,←ht,quot,←pow_succ',←hZ,←hd,quot,h₁.2.2,←pow_succ']
    exact hu
  have h₇ : Q (p-1) (p*(p+1))*Z+J=a p*B := by
    apply Nat.eq_of_mul_eq_mul_left (positive hp.pos)
    rw [Nat.mul_add,Nat.mul_left_comm,←hZ,quot,h₁.2.1,←quot,he,
      ←Nat.mul_add,←hj,←hB]
  have h₈ := cube_single_price (by omega) hs hz h₃ (by omega) h₆ h₇
  refine ⟨hz,h₃,h₄,?_,h₈⟩
  have := h₈.2.2.1
  by_contra! H
  rw [show h=0 by omega,Nat.zero_mul] at this
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_prime_price
