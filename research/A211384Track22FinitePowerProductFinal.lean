import A211384Track22FinitePowerProductPrice

/-!
# A single descent alternative for small excess

For h≤2 and prime Φ either a smaller exception exists or
the entire list of simultaneous tests holds. The gap between
the two endpoint doubling quotients is a positive multiple of six.
-/

namespace A211384Rounding.PowerLoss

variable {p h x y z : ℕ}

structure SmallCube (p h x y z : ℕ) : Prop where
  one : h=1
  residue : p%12=11
  left : a (p*(p-1))=a p*a (p-1)
  right : 24 ∣ a (p+1)
  rightDiv : 2*a (p+1) ∣ a p*(a p-1)
  even : 16 ∣ a p
  odd : 27 ∣ a p-1
  jump : 2*(a (p^2)-a (p^2-1))=a p
  square : 4*Q p p+3*a p=a p^2+4
  next : 4*Q (p+1) p=a p*(a p-1)
  first : x ∣ a p-1
  middle : y ∣ a p-2
  last : z ∣ a p-1
  increase : x < y ∧ y < z
  step : x+6 ≤ z ∧ 6 ∣ z-x
  gap : y*(x-1) ≤ (a p-2)*(y-x) ∧ z*(y+1) ≤ (a p-1)*(z-y)
  short : (2*cyclo p-1).Prime → z ≤ y+2 ∧ z*(y+1) ≤ 2*(a p-1)

theorem small_cube_descent (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h ≤ 2)
    (hu : a (p^3) = a (p^3-1)+1)
    (hd : (cyclo p).Prime)
    (hx : Q 2 (p^2)=x) (hy : Q 2 (p*(p+1))=y) (hz : Q 2 (cyclo p)=z) :
    Earlier (p^3) ∨ SmallCube p h x y z := by
  by_cases hn : Earlier (p^3)
  · exact Or.inl hn
  right
  have hi : 7 ≤ cyclo p := by unfold cyclo;rw [Nat.mul_succ];omega
  have hd' := prime_step (prime_iff.mpr hd) (by omega)
  have he : cyclo p-1=p*(p+1) := by simp [cyclo]
  rw [he] at hd'
  have hB : a (p^2)=a p*Q p p := by rw [Nat.mul_comm,quot,sq]
  have hZ : a (p*(p+1))=a p*Q (p+1) p := by
    rw [Nat.mul_comm (a p),quot,Nat.mul_comm p]
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := cube_one hp hl ht hs hu hn hd' hB hZ hJ
  subst h
  have hh := above hp.one_lt
  obtain ⟨hr,hw⟩ := even_prime_value hp hl (by omega)
  have ha := (neighbor_price hp hl ht (by omega) hu hn hd' hZ).1
  have hb := Nat.mul_dvd_mul_left 2 ha
  rw [←Nat.mul_assoc,show 2*(1+1)=4 by rfl,h₆] at hb
  obtain ⟨c,hc⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨_,_,h₈,h₉,h₁₀,_⟩ := cube_other_prices hp hl ht hu hn hd'
    (show c*2=p-1 by omega) (by omega) (by decide) hx hy hz
  obtain ⟨h₁₁,_,h₁₂,_,h₁₃,h₁₄,h₁₅,h₁₆⟩ := cube_three_rows hp hl ht hu hn hd' hx hy hz
  have h₁₇ : ¬ 2 ∣ x := fun h => by have := h.trans h₈;omega
  have h₁₈ : ¬ 2 ∣ z := fun h => by have := h.trans h₁₀;omega
  have h₁₉ : 6 ∣ z-x := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (by omega) (Nat.dvd_sub h₁₂ h₁₁)
  have h₂₀ := Nat.le_of_dvd (by omega : 0<z-x) h₁₉
  refine ⟨rfl,hr,h₄,hw,hb,h₂,h₃,by omega,h₇,h₆,h₈,h₉,h₁₀,⟨h₁₃,h₁₄⟩,⟨by omega,h₁₉⟩,
    ⟨h₁₅,h₁₆⟩,?_⟩
  intro ht'
  have h₂₁ := prime_step (prime_iff.mpr ht') (by omega)
  rw [show 2*cyclo p-1-1=2*(cyclo p-1) by omega,he] at h₂₁
  have h₂₂ := scaled_gt_one (by decide : 1<2)
    (Nat.mul_pos hp.pos (show 0<p+1 by omega))
  have h₂₃ := two_greedy_bill (x:=y) hd hi (by rw [he];exact hd') (by rw [he];exact hy) hz
    (by rw [he];omega)
  exact ⟨h₂₃,h₁₆.trans (by rw [Nat.mul_comm 2];exact Nat.mul_le_mul_left _ (by omega))⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.small_cube_descent
