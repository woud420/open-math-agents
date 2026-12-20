import A211384Track22FiniteGreedyOriginShared

/-!
# Two single moves and one double move at every prime pair of the complements
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginEdges (p q z i j c : Nat) :=
  ∀ r∈(z/i).primeFactors, ∀ s∈(z/j).primeFactors,
    ∃ w, z=r*(s*w) ∧ c∣lossDiv p r (q*(s*w)) ∧ c∣lossDiv q s (p*(r*w)) ∧
      c∣lossDiv r s (p*(q*w))

theorem Peak.origin_transfer (h : Peak p q z) (hs₀ : SmallFour z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hl : Nat.lcm i j=z)
    (hn : ¬p∣z/i)
    (ht : IsPrime t) (hc : 1<t^(n+1)) (he : ¬OriginRise p q z (t^(n+1)))
    (hd : t^(n+(n+(n+1)))∣residual (cornerRaw p q z i j) (multiplier (p*q*z))) :
    OriginEdges p q z i j (t^(n+1)) := by
  intro r hr s hs
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  obtain ⟨hr,h₁,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs,h₂,_⟩ := Nat.mem_primeFactors.mp hs
  have hr' := prime_iff.mpr hr
  have hs' := prime_iff.mpr hs
  have hu := (hi.sep hj hl).2.2
  have h₃ := Nat.dvd_trans (Nat.mul_dvd_mul_right h₁ i)
    (show z/i*i∣z by rw [hi.complement.2.2])
  have h₄ := Nat.dvd_trans (Nat.mul_dvd_mul_right h₂ j)
    (show z/j*j∣z by rw [hj.complement.2.2])
  have hv := Nat.Coprime.of_dvd_left h₁ (Nat.Coprime.of_dvd_right h₂ hu)
  obtain ⟨w,hw⟩ := hv.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans h₁ hi.complement.2.1) (Nat.dvd_trans h₂ hj.complement.2.1)
  rw [Nat.mul_assoc] at hw
  have hw' : z=s*(r*w) := by rw [hw,Nat.mul_left_comm]
  have hi' : i∣s*w := Nat.dvd_of_mul_dvd_mul_left hr.pos (by rwa [←hw])
  have hj' : j∣r*w := Nat.dvd_of_mul_dvd_mul_left hs.pos
    (by rw [Nat.mul_left_comm,←hw];exact h₄)
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*(s*w))
  have hw₀ := Nat.pos_of_mul_pos_left hx
  have hy := Nat.mul_pos hr.pos hw₀
  have h₅ := (h.origin_first_cost (small_four_not_prime hr' hx (hw ▸ hs₀)).1
    (by rw [hw];exact lt_index hr'.large hx) (by rw [hw];exact Nat.dvd_mul_left ..) hc he).1
  have h₆ := (h.origin_first_cost (small_four_not_prime hs' hy (hw' ▸ hs₀)).1
    (by rw [hw'];exact lt_index hs'.large hy) (by rw [hw'];exact Nat.dvd_mul_left ..) hc he).2
  have h₇ := h.origin_second_cost hr' hs'.large hw₀ hw (fun hv=>hn (hv ▸ h₁)) hc he
  have hh := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi hj) (requirement_pos hp hq hz)
  have hg := Nat.dvd_trans (Nat.pow_dvd_pow t (by omega : n+(n+1)≤n+(n+(n+1)))) hd
  have hm := corner_row_move hq hp hj.1 hi.1 hz hi.2.2 hw' hj'
  rw [corner_link_swap] at hm
  refine ⟨w,hw,?_,?_,?_⟩
  · rw [need_greedy hp hr.pos (Nat.mul_pos hq hx),show p*r*(q*(s*w))=p*q*z by rw [hw];ac_rfl]
    exact origin_alloc_one hh (requirement_pos hp hr.pos (Nat.mul_pos hq hx))
      (corner_row_move hp hq hi.1 hj.1 hz hj.2.2 hw hi') ht hg h₅
  · rw [need_greedy hq hs.pos (Nat.mul_pos hp hy),show q*s*(p*(r*w))=p*q*z by rw [hw];ac_rfl]
    exact origin_alloc_one hh (requirement_pos hq hs.pos (Nat.mul_pos hp hy)) hm ht hg h₆
  rw [need_greedy hr.pos hs.pos (Nat.mul_pos hp (Nat.mul_pos hq hw₀)),
    show r*s*(p*(q*w))=p*q*z by rw [hw];ac_rfl]
  exact origin_alloc_two hh (requirement_pos hr.pos hs.pos (Nat.mul_pos hp (Nat.mul_pos hq hw₀)))
    (loss_pos hr.pos (Nat.mul_pos hq hw₀))
    (corner_both_move hp hq hi.1 hj.1 hz hw hi' hj') ht hd h₅ h₇

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_transfer
