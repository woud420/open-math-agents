import A211384Track22FiniteGreedyOriginEscape

/-!
# Every prime above the same earlier multiplier is small and must pay
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_block (hp : 0<p) (hz : 0<z)
    (hi : 0< i) (hv : i∣z) (he : 1<originPiece p (originCover p q z k) i) :
    ¬p∣z/i ∧
      ∀ r∈(z/i).primeFactors, r∈rungFront p z k ∧
        originPiece p (originCover p q z k) i∣spanRisePart p z r := by
  have hg : ¬a (p*i)∣originCover p q z k := by
    intro ha
    have hc := (residual_spec (positive (Nat.mul_pos hp hi))).mpr
      (show a (p*i)∣1*originCover p q z k by rwa [Nat.one_mul])
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide : 0<1)
      (Nat.dvd_trans (Nat.gcd_dvd_left ..) hc)) he
  have hn : ¬p∣z/i := fun hd=>hg (Nat.dvd_trans
    (divides (by simpa only [Nat.div_mul_cancel hv] using Nat.mul_dvd_mul_right hd i)) (origin_base ..))
  refine ⟨hn,?_⟩
  intro r hr
  have hr' := (Nat.mem_primeFactors.mp hr).2.1
  have hrz : r∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
    Nat.dvd_trans hr' (Nat.div_dvd_of_dvd hv), hz.ne'⟩
  have hu : i∣z/r := by
    obtain ⟨j,hj⟩ := hr'
    have hl : z=r*(j*i) := by rw [←Nat.mul_assoc,←hj,Nat.div_mul_cancel hv]
    rw [hl,Nat.mul_div_cancel_left _ (Nat.mem_primeFactors.mp hr).1.pos]
    exact Nat.dvd_mul_left ..
  have ha := divides (Nat.mul_dvd_mul_left p hu)
  have hh : r≤p^k := by
    by_contra! ht
    apply hg
    apply Nat.dvd_trans ha
    rw [←quot,originCover]
    exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (fun r=>Q p (z/r))
      (Finset.mem_filter.mpr ⟨hrz,ht⟩))
      (Nat.dvd_trans (divides (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hrz).2.1))
        (Nat.dvd_mul_left ..))
  exact ⟨Finset.mem_filter.mpr ⟨hrz,hh,fun h=>hn (h ▸ hr')⟩,Nat.dvd_trans
    (Nat.gcd_dvd_left ..) (corner_restrict (positive (Nat.mul_pos hp hi))
      (positive (Nat.mul_pos hp (tie_mass_div hrz).1)) ha (origin_base ..))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_block
