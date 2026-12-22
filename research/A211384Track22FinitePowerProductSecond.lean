import A211384Track22FinitePowerProductCone

/-!
# The doubling quotient has a narrow range

For h=1,2 the width test applies to j=2. With Φ prime,
Q₂(Φ) divides X−1 and Q₂(Φ−1) divides X−1−h.
The strict fall at scale (p−1)/2 gives a quadratic bound.
-/

namespace A211384Rounding.PowerLoss

variable {p h i x y u v c : ℕ}

theorem two_cube_rows (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h ≤ 2)
    (hu : a (p^3) = a (p^3-1)+1) (hn : ¬ Earlier (p^3))
    (hd : a (cyclo p)=a (p*(p+1))+1)
    (hx : Q 2 (p*(p+1))=x) (hy : Q 2 (cyclo p)=y) :
    ∃ u v, h < v ∧ v < u ∧ x < y ∧ u*x+h=a p-1 ∧ v*y=a p-1 ∧
      x+h ≤ v*(y-x) ∧ (∀ k, y ≤ x+k → y*(x+h) ≤ k*(a p-1)) := by
  obtain ⟨B,hB⟩ := divides (dvd_pow_self p (by decide : 2 ≠ 0))
  obtain ⟨Z,hZ⟩ := divides (Nat.dvd_mul_right p (p+1))
  obtain ⟨J,hJ⟩ := Nat.exists_eq_add_of_le (term_mono (Nat.sub_le (p^2) 1))
  have h₁ := above hp.one_lt
  have h₂ := (Nat.pow_le_pow_left hs 2).trans (show 2^2 ≤ a p by omega)
  obtain ⟨_,_,_,hh,hb,hv,_⟩ := cube_prime_price hp hl ht h₂ hu hn hd hB hZ hJ
  obtain ⟨c,hc⟩ := hp.odd_of_ne_two (by omega)
  have hc' : c*2=p-1 := by omega
  let u := Q c (2*(p*(p+1)))
  let v := Q c (2*cyclo p)
  have h₃ := cube_band_width hp hl ht h₂ hu hn hc' (by rw [show a 2=3 by decide];omega)
    rfl rfl
  have h₄ : v ≤ u := band_antitone h₃ le_rfl (by unfold cyclo;omega) le_rfl
  have h₅ := row_factor hc' (Nat.mul_pos hp.pos (show 0<p+1 by omega))
  have h₆ := row_factor hc' (show 0<cyclo p by unfold cyclo;omega)
  rw [hx] at h₅
  rw [hy] at h₆
  have h₇ : u*x+h=a p-1 := by unfold u;omega
  have h₈ : v*y=a p-1 := by unfold v;omega
  have h₉ : h < v := by
    have he : ∀ d : ℕ, d ≤ Q d (2*cyclo p) := by
      intro d
      induction d with
      | zero => omega
      | succ d ih =>
        have := quotient_strict (by unfold cyclo;omega : 0<2*cyclo p) (Nat.lt_succ_self d)
        exact lt_of_le_of_lt ih this
    exact lt_of_lt_of_le (by omega : h < c) (he c)
  obtain ⟨hv',hx',he,hk⟩ := opposite_bill hh h₉ h₄ (h₇.trans h₈.symm) h₈
  exact ⟨u,v,h₉,hv',hx',h₇,h₈,he,hk⟩

theorem cube_double_descent (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h ≤ 2)
    (hu : a (p^3) = a (p^3-1)+1)
    (hd : (cyclo p).Prime) (hr : (2*cyclo p-1).Prime)
    (hx : Q 2 (p*(p+1))=x) (hy : Q 2 (cyclo p)=y)
    (hf : y ≤ x ∨ 2*(a p-1)<y*(x+h)) :
    Earlier (p^3) := by
  by_contra hn
  have hi : 7 ≤ cyclo p := by unfold cyclo;rw [Nat.mul_succ];omega
  have hd' := prime_step (prime_iff.mpr hd) (by omega)
  have he : cyclo p-1=p*(p+1) := by simp [cyclo]
  rw [he] at hd'
  obtain ⟨_,_,_,_,h₁,_,_,_,h₂⟩ := two_cube_rows hp hl ht hs hu hn hd' hx hy
  have h₃ := prime_step (prime_iff.mpr hr) (by omega)
  rw [show 2*cyclo p-1-1=2*(cyclo p-1) by omega,he] at h₃
  have h₄ := quotient_strict (Nat.mul_pos hp.pos (show 0<p+1 by omega)) (by decide : 1<2)
  have h₅ := q_pos (by decide : 0<1) (Nat.mul_pos hp.pos (show 0<p+1 by omega))
  have h₆ := two_greedy_bill (x:=x) hd hi (by rw [he];exact hd') (by rw [he];exact hx) hy
    (by rw [he];omega)
  have := h₂ 2 h₆
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_double_descent
