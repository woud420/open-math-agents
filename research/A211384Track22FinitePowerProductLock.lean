import A211384Track22FinitePowerProductCenter

/-!
# A descent criterion with observations through 2p

Only the candidate unit step and its excess involve sequence
values beyond 2p. The last four criteria use doubling at p−1 and p.
-/

namespace A211384Rounding.PowerLoss

variable {p h : ℕ}

theorem cube_early_descent (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h ≤ 2)
    (hu : a (p^3) = a (p^3-1)+1) (hd : (cyclo p).Prime)
    (hf : h ≠ 1 ∨ p%12 ≠ 11 ∨ ¬16 ∣ a p ∨ ¬27 ∣ a p-1 ∨
      ¬2*a (p+1) ∣ a p*(a p-1) ∨ Q 2 p ≤ Q 2 (p-1) ∨
      ¬ Q 2 p ∣ a p-1 ∨ ¬ Q 2 (p-1) ∣ (a p-2)*(a p/4) ∨
      ¬(Q 2 (p-1)).Coprime (Q 2 p)) :
    Earlier (p^3) := by
  rcases small_cube_descent hp hl ht hs hu hd rfl rfl rfl with h₁|s
  · exact h₁
  have h₁ := s.one
  rw [h₁] at ht
  obtain ⟨ha,hb,hc,he⟩ := s.twice hp hl ht hu rfl
  rcases hf with f|f|f|f|f|f|f|f|f
  · exact (f s.one).elim
  · exact (f s.residue).elim
  · exact (f s.even).elim
  · exact (f s.odd).elim
  · exact (f s.rightDiv).elim
  · exact (ha.not_ge f).elim
  · exact (f (hb.trans s.first)).elim
  · exact (f he).elim
  · exact (f (hc.of_dvd_right hb)).elim

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_early_descent
