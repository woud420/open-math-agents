import A211384Track22ActualShiftRoutes

/-!
# At most one odd factor at an isolated final binary crossing
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem one_odd (hs : 0 < s) (ht : 4*z*z ≤ s)
    (hh : ∀ v x : ℕ, 1 < v → ¬2 ∣ v → v*x=2*s → x < 4*z) :
    ∃ k r : ℕ, s=r*2^k ∧ (r=1 ∨ (r.Prime ∧ ¬2 ∣ r ∧ 2^k < 2*z)) := by
  have extract (d : ℕ) (hd : 0 < d) : ∃ k r : ℕ, d=r*2^k ∧ ¬2 ∣ r := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases he : 2 ∣ d
      · obtain ⟨x,he⟩ := he
        have : x < d := by omega
        obtain ⟨k,r,hr,ho⟩ := ih x this (by omega)
        exact ⟨k+1,r,by rw [he,hr,Nat.pow_succ];ac_rfl,ho⟩
      exact ⟨0,d,by simp,he⟩
  obtain ⟨k,r,he,ho⟩ := extract s hs
  refine ⟨k,r,he,?_⟩
  by_cases hr : r=1
  · exact .inl hr
  have hl : 1 < r := by have := Nat.pos_of_mul_pos_left (show 0 < r*2^k by omega);omega
  have hk := hh r (2*2^k) hl ho (by rw [he];ac_rfl)
  refine .inr ⟨prime_iff.mp ⟨hl,?_⟩,ho,by omega⟩
  intro u hu
  obtain ⟨v,hv⟩ := hu
  by_cases h1 : u=1
  · exact .inl h1
  by_cases h2 : v=1
  · exact .inr (by rw [hv,h2,Nat.mul_one])
  have h3 := Nat.pos_of_mul_pos_left (show 0 < u*v by omega)
  have h4 := Nat.pos_of_mul_pos_right (show 0 < u*v by omega)
  have h5 : ¬2 ∣ u := fun h => ho (hv ▸ (Nat.dvd_trans h (Nat.dvd_mul_right u v)))
  have h6 : ¬2 ∣ v := fun h => ho (hv ▸ (Nat.dvd_trans h (Nat.dvd_mul_left v u)))
  have hm := hh u (2*(v*2^k)) (by omega) h5 (by rw [he,hv];ac_rfl)
  have hn := hh v (2*(u*2^k)) (by omega) h6 (by rw [he,hv];ac_rfl)
  have ht' := Nat.le_mul_of_pos_right u (Nat.pow_pos (n:=k) (by decide : 0 < 2))
  have hg := Nat.mul_lt_mul_of_lt_of_lt (by omega : u < 2*z) (by omega : v*2^k < 2*z)
  rw [←Nat.mul_assoc,←hv,←he,show 2*z*(2*z)=4*z*z by
    rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc]] at hg
  exact False.elim (hg.not_ge ht)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.one_odd
