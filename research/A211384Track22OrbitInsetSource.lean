import A211384Track22OrbitInsetWitness
import A211384Track22BendLarge

/-!
# Locating an earlier nontrivial greedy multiplier with an odd complementary factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitInsetCap (k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => Nat.lcm acc (a (i+1))) 1

theorem orbit_inset_sup (k : Nat) :
    0 < orbitInsetCap k ∧ ∀ i, 0 < i → i ≤ k → a i ∣ orbitInsetCap k := by
  induction k with
  | zero =>
    exact ⟨by decide,fun i hi hu => by omega⟩
  | succ k ih =>
    have he : orbitInsetCap (k+1) = Nat.lcm (orbitInsetCap k) (a (k+1)) := by
      rw [orbitInsetCap,List.range_succ,List.foldl_append]
      rfl
    rw [he]
    refine ⟨Nat.lcm_pos ih.1 (positive (by omega)),?_⟩
    intro i hi hu
    by_cases hl : i ≤ k
    · exact Nat.dvd_trans (ih.2 i hi hl) (Nat.dvd_lcm_left ..)
    rw [show i=k+1 by omega]
    exact Nat.dvd_lcm_right ..

theorem orbit_inset_source (hx : 0 < x) (ha : ¬a x ∣ b)
    (ht : ∀ i, 0 < i → i ≤ k → a i ∣ b)
    (he : ∀ i, 0 < i → 2*i ∣ x → a i ∣ b) (hk : 2 ≤ k) :
    ∃ i w, k < i ∧ 0 < w ∧ ¬2 ∣ w ∧ x = w*i ∧ a i ≠ modulus i ∧
      a i ≤ 2*a (i-1) ∧ ¬a i ∣ b ∧ modulus i ∣ b := by
  obtain ⟨i,⟨hi,hd,hb⟩,hm⟩ := least_of_exists
    (P:=fun i => 0 < i ∧ i ∣ x ∧ ¬a i ∣ b) ⟨x,hx,Nat.dvd_refl _,ha⟩
  have hl := Nat.lt_of_not_ge fun hh => hb (ht i hi hh)
  have hs : modulus i ∣ b := by
    apply (part_spec _ _ _).mpr
    intro j hj hv hh
    exact Classical.byContradiction fun hn => hm j hv ⟨hj,Nat.dvd_trans hh hd,hn⟩
  have hn : a i ≠ modulus i := fun hg => hb (by rw [hg];exact hs)
  obtain ⟨w,hw⟩ := hd
  rw [Nat.mul_comm] at hw
  have ho : ¬2 ∣ w := fun h => hb (he i hi (by rw [hw];exact Nat.mul_dvd_mul_right h _))
  exact ⟨i,w,hl,Nat.pos_of_mul_pos_right (by omega : 0 < w*i),ho,hw,hn,
    Nat.le_of_not_lt fun h => hn (reset_large (by omega) h),hb,hs⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_sup
#print axioms A211384Rounding.orbit_inset_source
