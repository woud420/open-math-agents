import A211384Track22FinitePowerCubeNext

/-!
# A minimum multiplier forces a large composite jump

For a unit step at p³ with Q_p(p²)=X and no earlier exception,
D>X. For D≤X+Q_p(p) the two quotients must agree. Consequently
D divides X²−1 and D=X+1 or (D−X)(D−X+1)>X.
-/

namespace A211384Rounding.PowerLoss

variable {p D m b : ℕ}

theorem cube_forced (hp : p.Prime) (hp₇ : 7 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) (hj : a (cyclo p) = a (p*(p+1))+D) :
    a p < D ∧ ¬(cyclo p).Prime ∧ a p < modulus (cyclo p) ∧
    (D ≤ a p + Q p p →
      ∃ b, 0 < b ∧ b < a p ∧ b*D+1 = a p^2 ∧
        a (p^3-1) = b*a (cyclo p) ∧ a (p*(p^2-1)) = b*a (p*(p+1)) ∧
        (D=a p+1 ∧ b=a p-1 ∨ a p < (D-a p)^2+(D-a p))) := by
  obtain ⟨b,v,hb,hl,hv,he,hk,hh⟩ := cube_pair hp hp₇ ht hu hn hj
  have hx := hp.one_lt.trans (above hp.one_lt)
  have hz : Q p p*a p < a (p*(p+1)) := by
    rw [quot]
    exact strict_index (by rw [Nat.mul_succ];omega)
  have ht' := cube_dichotomy hx hl hv hz hh
  have hd : a p < D := by
    rcases ht' with h|h
    · omega
    exact (cube_factors hx hb (by omega) h.2).1
  have h₀ : 3 ≤ cyclo p := by unfold cyclo;rw [Nat.mul_succ];omega
  have h₁ : cyclo p-1 = p*(p+1) := by simp [cyclo]
  refine ⟨hd,?_,?_,?_⟩
  · intro h
    have := prime_step (prime_iff.mpr h) h₀
    rw [h₁] at this
    omega
  · have := step_le h₀
    rw [h₁] at this
    omega
  · intro hu'
    obtain ⟨rfl,h⟩ := ht'.resolve_left (fun h => hu'.not_gt h.1)
    exact ⟨_,hb,hv,h,he,hk,(cube_factors hx hb hv h).2⟩

theorem cube_one_more (hp : p.Prime) (hp₇ : 7 ≤ p)
    (ht : a (p^3) = a p*a (p^2)) (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) (hj : a (cyclo p) = a (p*(p+1))+(a p+1)) :
    a (p^3-1) = (a p-1)*a (cyclo p) ∧
      a (p*(p^2-1)) = (a p-1)*a (p*(p+1)) := by
  have hq := q_pos hp.pos hp.pos
  obtain ⟨b,_,_,_,he,hk,hh⟩ := (cube_forced hp hp₇ ht hu hn hj).2.2.2 (by omega)
  have hl := above hp.one_lt
  rw [Nat.add_sub_cancel_left] at hh
  rcases hh with ⟨_,rfl⟩|h
  · exact ⟨he,hk⟩
  · norm_num at h;omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_forced
#print axioms A211384Rounding.PowerLoss.cube_one_more
