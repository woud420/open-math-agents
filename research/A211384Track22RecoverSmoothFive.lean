import A211384Track22RecoverSmoothSize

/-!
# Removing the final semiprime with a divisor on one of two power progressions
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.smooth_five (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hb : 4419 ≤ b)
    (he : x+1=2*3*b) (hc : cover 2 3 (3*b)) : ¬5 ∣ 3*b+1 := by
  have hh := (h.center_cover hp hq (by omega) he hc).1
  intro hd
  have ht : 10 ∣ x+3 := by obtain ⟨j,hj⟩ := hd;exact ⟨j,by omega⟩
  have ha : ¬64 ∣ 3*b := fun hv => check_factor_obstruction h hp hq hh
    (show 64 ∣ x+1 by rw [he,Nat.mul_assoc];exact hv.trans (Nat.dvd_mul_left ..)) ht
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have hu : ¬729 ∣ 3*b := fun hv => check_factor_obstruction h hp hq hh
    (show 729 ∣ x+1 by rw [he,Nat.mul_assoc];exact hv.trans (Nat.dvd_mul_left ..)) ht
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have := smooth_size hc ha hu
  omega

theorem BestTie.smooth_not_semi (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hb : 4419 ≤ b)
    (he : x+1=2*3*b) (hc : cover 2 3 (3*b))
    (hu : p.Prime) (hv : q.Prime) :
    3*b+1 ≠ p*q := by
  intro hf
  apply h.smooth_five hp hq hb he hc
  rcases le_total p q with hl|hl
  · exact (h.smooth_semi hp hq hb he hc hu hv hl hf.symm).2.2.1
  exact (h.smooth_semi hp hq hb he hc hv hu hl (by rw [Nat.mul_comm,←hf])).2.2.1

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.smooth_five
#print axioms A211384Rounding.LastFall.BestTie.smooth_not_semi
