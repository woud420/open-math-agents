import A211384Track22FinitePowerProductClose

/-!
# Endpoint divisibility at the doubling scale

For the first and last quotient the underlying term is coprime
to 3. At the middle quotient the obstruction is reversed.
-/

namespace A211384Rounding.PowerLoss

variable {p h c x y z : ℕ}

theorem double_three {i : ℕ} (hi : ¬3 ∣ a i) : 3 ∣ Q 2 i := by
  have h := divides (Nat.dvd_mul_right 2 i)
  rw [show a 2=3 by decide,←quot] at h
  exact (Nat.prime_three.dvd_mul.mp h).resolve_right hi

theorem cube_three_rows (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+1)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hx : Q 2 (p^2)=x) (hy : Q 2 (p*(p+1))=y) (hz : Q 2 (cyclo p)=z) :
    3 ∣ x ∧ ¬ 3 ∣ y ∧ 3 ∣ z ∧ x+3 ≤ z ∧ x < y ∧ y < z ∧
    y*(x-1) ≤ (a p-2)*(y-x) ∧ z*(y+1) ≤ (a p-1)*(z-y) := by
  obtain ⟨c,hc⟩ := hp.odd_of_ne_two (by omega)
  have h₁ := divides (orbit_even_pred (prime_iff.mpr hp) (by omega))
  rw [show a 2=3 by decide] at h₁
  have := above hp.one_lt
  have h₂ := prime_step (prime_iff.mpr hp) (by omega)
  obtain ⟨h₃,h₄,_,h₅,_,h₆,h₇⟩ := cube_other_prices hp hl ht hu hn hd
    (show c*2=p-1 by omega) (by omega) (by decide) hx hy hz
  have hx' : 3 ∣ x := by
    rw [←hx]
    apply double_three
    intro h
    have hh := (power_coprime hp hu (by decide : 2 ≤ 3)).of_dvd_left h
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hh) h₁
  have hy' : ¬3 ∣ y := by intro he;have := he.trans h₅;omega
  have hz' : 3 ∣ z := by
    rw [←hz]
    apply double_three
    have he := divides (show 2 ∣ p*(p+1) from dvd_mul_of_dvd_right (by omega) _)
    rw [show a 2=3 by decide] at he
    omega
  exact ⟨hx',hy',hz',by omega,h₃,h₄,h₆,h₇⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_three_rows
