import A211384Track22FiniteOrbitPrivateFamily

/-!
# Passing to the maximal sources preserves reconstruction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_maximal {T : Finset Nat} (ht : ∀ v∈T,0<v) (hu : u∈T) :
    ∃ v∈T, u∣v ∧ ∀ w∈T,v∣w → v=w := by
  let A := T.filter fun v=>u∣v
  obtain ⟨v,hv,hl⟩ := A.exists_max_image id ⟨u,Finset.mem_filter.mpr ⟨hu,dvd_refl _⟩⟩
  obtain ⟨hv',hd⟩ := Finset.mem_filter.mp hv
  refine ⟨v,hv',hd,?_⟩
  intro w hw hh
  have h₀ : w≤v := hl w (Finset.mem_filter.mpr ⟨hw,dvd_trans hd hh⟩)
  exact le_antisymm (Nat.le_of_dvd (by have := ht _ hw;omega) hh) h₀

def orbitPrivateMax (T : Finset Nat) :=
  T.filter fun v=>∀ w∈T,v∣w → v=w

theorem orbit_private_exact {T : Finset Nat} (ht : ∀ v∈T,0<v) :
    (orbitPrivateMax T).lcm id=T.lcm id := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun _ hv=>Finset.dvd_lcm (Finset.mem_filter.mp hv).1
  apply Finset.lcm_dvd
  intro u hu
  obtain ⟨v,hv,hd,he⟩ := orbit_private_maximal ht hu
  exact dvd_trans hd (Finset.dvd_lcm (f:=id) (Finset.mem_filter.mpr ⟨hv,he⟩))

theorem orbit_private_width {T : Finset Nat} (hy : 1<y) (ht : ∀ v∈T,0<v)
    (he : T.lcm id=y) (hm : y∉T) : 2≤(orbitPrivateMax T).card := by
  rw [←orbit_private_exact ht] at he
  by_contra! hn
  rcases Nat.eq_zero_or_pos (orbitPrivateMax T).card with h|h
  · rw [Finset.card_eq_zero.mp h,Finset.lcm_empty] at he;omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (orbitPrivateMax T).card=1 by omega)
  rw [hv,Finset.lcm_singleton,normalize_eq,id_eq] at he
  subst v
  exact hm (Finset.mem_filter.mp (show y∈orbitPrivateMax T by simp [hv])).1

end A211384Rounding
#print axioms A211384Rounding.orbit_private_maximal
#print axioms A211384Rounding.orbit_private_exact
#print axioms A211384Rounding.orbit_private_width
