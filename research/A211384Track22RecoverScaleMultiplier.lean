import A211384Track22RecoverScaleCenter

/-!
# The only two-prime central equality has multiplier two and coprime lower quotients
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.center_multiplier (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) : multiplier (x+1) ≤ 2 := by
  have hx := h.left
  have hz := h.after_two
  have hh := (h.twin_reset hp hq).1
  have ha := prime_step (prime_iff.mpr hp) (by omega)
  have := above (show 1 < x-1 by omega)
  exact multiplier_less (by omega) (by rw [Nat.add_sub_cancel];omega)

theorem BestTie.center_cover (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hb : 2 < b)
    (he : x+1=2*3*b) (hc : cover 2 3 (3*b)) :
    a (x+1)=2*a (x-1) ∧ multiplier (x+1)=2 ∧ G 2 3 b=1 ∧
    a (x-1)=L 2 3 b := by
  have ht := h.floor
  have hl := h.center_multiplier hp hq
  have hm := multiplier_eq (show 0 < x+1 by omega)
  have hn := positive (by omega : 0 < x+1)
  have hh : a (x+1) ≠ modulus (x+1) := by
    intro hh
    exact h.reset_cover Nat.prime_two le_rfl (by omega : 1 < b)
      (by omega) (by omega) (by rwa [←he]) hc
  have hu : multiplier (x+1)=2 := by
    by_contra! hu
    rcases (show multiplier (x+1)=0 ∨ multiplier (x+1)=1 by omega) with h₀|h₀
    · rw [h₀,Nat.zero_mul] at hm;omega
    rw [h₀,Nat.one_mul] at hm;omega
  have hd : modulus (2*3*b) ∣ L 2 3 b := by
    rw [Nat.mul_assoc]
    apply (part_spec _ _ _).mpr
    intro d _ hh ht
    rcases covered_divisors twoPrime (by decide) hc hh ht with hv|hv
    · exact (divides hv).trans (Nat.dvd_lcm_right ..)
    exact (divides hv).trans (Nat.dvd_lcm_left ..)
  have ha := Nat.dvd_antisymm hd (pair_mod (by decide) (by decide) (by omega))
  have hr := (h.twin_reset hp hq).2.resolve_right hh
  rw [hu,he,ha] at hm
  have hv := h.strict_product hb (by decide : 2 ≤ 2) (by decide : 3 ≤ 3) (by omega)
  rw [←pair_eq,←hm,←Nat.succ_mul] at hv
  have hg := Nat.le_of_mul_le_mul_right hv (pair_pos (by decide) (by decide) (by omega))
  have hi := Nat.gcd_pos_of_pos_left (Q 3 b) (q_pos (by decide : 0 < 2) (by omega : 0 < b))
  change 0 < G 2 3 b at hi
  rw [←he] at hm
  exact ⟨hr,hu,by omega,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.center_multiplier
#print axioms A211384Rounding.LastFall.BestTie.center_cover
