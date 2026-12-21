import A211384Track22OrbitInsetRows

/-!
# Every index from five onward admits a seed with an odd cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_inset_factor (hx : 5 ≤ x) :
    ∃ v w, 5 ≤ v ∧ 0 < w ∧ ¬2 ∣ w ∧ x = w*v ∧
      ((∃ p k, IsPrime p ∧ v = p*p^k) ∨
        ∃ d p, IsPrime p ∧ (d=1 ∨ d=2 ∨ d=3 ∨ d=4) ∧ v = d*p) := by
  obtain ⟨p,k,w,hp,hw,ho,he⟩ := orbit_mesh_factor (by omega : 3 ≤ x)
  let d := p*p^k
  have hd : 1 < d := Nat.lt_of_lt_of_le hp.large
    (Nat.le_mul_of_pos_right p (Nat.pow_pos (by have := hp.large;omega)))
  have hf : x = w*d := he
  by_cases hl : 5 ≤ d
  · exact ⟨d,w,hl,hw,ho,hf,.inl ⟨p,k,hp,rfl⟩⟩
  have hw' : 1 < w := by
    by_cases hv : w=1
    · rw [hv,Nat.one_mul] at hf
      omega
    omega
  obtain ⟨r,hr,u,hu⟩ := prime_factor hw'
  have hs := hr.large
  have ht : 3 ≤ r := by
    by_cases hv : r=2
    · exact False.elim (ho ⟨u,by rw [hu,hv]⟩)
    omega
  have hi := Nat.mul_le_mul hd ht
  have hg := Nat.pos_of_mul_pos_left (by omega : 0 < r*u)
  have hb : ¬2 ∣ u := fun h => ho (Nat.dvd_trans h (by rw [hu];exact Nat.dvd_mul_left ..))
  refine ⟨d*r,u,by omega,hg,hb,?_,.inr ⟨d,r,hr,by omega,rfl⟩⟩
  rw [hf,hu,Nat.mul_comm r u,Nat.mul_assoc,Nat.mul_comm r d]

theorem Prior.orbit_inset_square (h : Prior n) (hx : 5 ≤ x) (hn : x*(x-1) < n) :
    2*(a x*a x) < a (x*(x-1)) := by
  obtain ⟨v,w,hv,hw,ho,rfl,hs⟩ := orbit_inset_factor hx
  have hi := Nat.le_mul_of_pos_left v hw
  have hh := Nat.mul_le_mul hi (Nat.sub_le_sub_right hi 1)
  have hg : 2*(a v*a v) < a (v*(v-1)) := by
    rcases hs with ⟨p,k,hp,hp'⟩|⟨d,p,hp,hd,he⟩
    · exact h.orbit_inset_power hv (by omega) hp hp'
    exact h.orbit_inset_side hv (by omega) hp hd he
  have ht := h.orbit_inset_extend (by omega : 1 < v) hw ho hn
    (b:=2) (c:=1) (by rw [Nat.one_mul];exact hg)
  rwa [Nat.one_mul] at ht

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_factor
#print axioms A211384Rounding.Prior.orbit_inset_square
