import A211384Track22FiniteGreedyOriginWideRowsPort

/-!
# Constructing the required intersections from pairwise coprime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem origin_row_third (hc : 3≤K.card) (r s : Nat) :
    ∃ t∈K,r≠t ∧ s≠t := by
  by_contra! hh
  have h₁ : K⊆{r,s} := by
    intro t ht
    by_cases he : r=t
    · simp [he]
    simp [hh t ht he]
  have h₂ := Finset.card_le_card h₁
  have h₃ := Finset.card_insert_le r ({s} : Finset Nat)
  rw [Finset.card_singleton] at h₃
  omega

theorem origin_row_pair_fill (hz : 0<z) (hu : 3≤u) (hg : v*v≤u) (hp : u*u*u≤p)
    (ha : p<v*r) (hb : p<v*s) (hc : p<v*t)
    (hr : r∣z) (hs : s∣z) (ht : t∣z)
    (hrs : Nat.Coprime r s) (hrt : Nat.Coprime r t) (hst : Nat.Coprime s t) :
    p*p<u*Nat.lcm r s ∧ u≤z/Nat.lcm r s ∧ p*p<Nat.lcm (Nat.lcm r s) t ∧ p<z := by
  have hv := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt ha)
  have h₀ := Nat.le_mul_of_pos_right v hv
  have h₁ := Nat.le_mul_of_pos_right (u*u) (by omega : 0<u)
  have h₂ : u≤t := le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (le_trans (Nat.mul_le_mul_right u (show v≤u by omega)) (le_trans h₁ hp)) hc))
  have h₃ := Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [Nat.mul_mul_mul_comm] at h₃
  have h₄ := lt_of_lt_of_le h₃ (Nat.mul_le_mul_right _ hg)
  have h₅ := lt_of_lt_of_le h₄ (Nat.mul_le_mul_right _ h₂)
  rw [Nat.mul_comm t] at h₅
  have h₆ := hrs.mul_dvd_of_dvd_of_dvd hr hs
  have h₇ := hrt.mul_left hst
  have h₈ := h₇.mul_dvd_of_dvd_of_dvd h₆ ht
  have hr' := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ha)
  have hs' := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hb)
  have h₉ := Nat.le_of_dvd hz h₈
  rw [hrs.lcm_eq_mul,h₇.lcm_eq_mul]
  have h₁₀ := Nat.le_mul_of_pos_right u (by omega : 0<u)
  refine ⟨h₄,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_,h₅,?_⟩
  · rw [Nat.mul_comm];exact le_trans (Nat.mul_le_mul_left _ h₂) h₉
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right p (by omega)) (lt_of_lt_of_le h₅ h₉)

end A211384Rounding
#print axioms A211384Rounding.origin_row_third
#print axioms A211384Rounding.origin_row_pair_fill
