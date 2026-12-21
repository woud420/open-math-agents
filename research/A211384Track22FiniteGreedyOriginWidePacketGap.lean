import A211384Track22FiniteGreedyOriginWidePacket

/-!
# Grouping any mixture of very small and admissible divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S : Finset Nat}

def OriginPacketSize (p r : Nat) := (3*r)^3≤p ∨ (p*p<r^3 ∧ 3*r≤p)

theorem origin_packet_gap (hp : 0<p) (hs : ∀ r∈S,OriginPacketSize p r)
    (hh : p*p<(∏ r∈S,r)^3) :
    ∃ T⊆S,p*p<(∏ r∈T,r)^3 ∧ 3*(∏ r∈T,r)≤p := by
  by_cases hv : ∀ r∈S,(3*r)^3≤p
  · exact origin_packet hp hv hh
  push Not at hv
  obtain ⟨r,hr,hl⟩ := hv
  refine ⟨{r},Finset.singleton_subset_iff.mpr hr,?_⟩
  rw [Finset.prod_singleton]
  exact (hs r hr).resolve_left (Nat.not_le_of_gt hl)

theorem origin_packet_coprime {T : Finset Nat}
    (he : ∀ r∈S,∀ s∈S,r≠s → Nat.Coprime r s) (ht : T⊆S) :
    Nat.Coprime (∏ r∈T,r) (∏ r∈S \ T,r) := by
  apply Nat.Coprime.prod_left
  intro r hr
  apply Nat.Coprime.prod_right
  intro s hs
  obtain ⟨hs,hs'⟩ := Finset.mem_sdiff.mp hs
  exact he _ (ht hr) _ hs (fun h=>hs' (h ▸ hr))

theorem origin_packet_one (hp : 0<p) (hh : p*p<r^3) : 1<r := by
  by_contra! h
  exact Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_left h 3)
    (show 1^3≤p*p from Nat.mul_pos hp hp)) hh

end A211384Rounding
#print axioms A211384Rounding.origin_packet_gap
#print axioms A211384Rounding.origin_packet_coprime
#print axioms A211384Rounding.origin_packet_one
