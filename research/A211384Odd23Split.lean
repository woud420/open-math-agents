import A211384Odd23Gain

namespace A211384Odd23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}

/-- A predecessor at which the needed doubling floor fails. -/
def Low (p q : ℕ) : Prop :=
  (27≤p ∧ mult 2 (p-1)<8) ∨ (41≤q ∧ mult 2 (q-1)<14)

theorem Low.drop (h : Low p q) (ho : p≤q) :
    2500000<q-1 ∧ SmallDrop (2*(q-1)+1) := by
  have aux (x : ℕ) (hx : 26≤x) (h' : x≤q-1) (hh : mult 2 x<8 ∨ (40≤x ∧ mult 2 x<14)) :
      2500000<q-1 ∧ SmallDrop (2*(q-1)+1) := by
    have hs : SmallDrop (2*x+1) := by
      by_contra he
      rcases hh with h|⟨h,h'⟩
      · exact h.not_ge (eight (n:=2*x+1) (fun _ => he) hx (by omega))
      exact h'.not_ge (fourteen (n:=2*x+1) (fun _ => he) h (by omega))
    obtain ⟨r,s,z,hr,hs,ho',hz,hl,h⟩ := hs
    refine ⟨?_,r,s,z,hr,hs,ho',hz,by omega,h⟩
    by_contra! h₀
    by_cases hx' : 155≤x
    · have h₁ := initial_forty hx' (by omega)
      rw [mult_eq] at h₁
      have := Nat.lt_of_mul_lt_mul_right h₁
      omega
    rcases hh with h|⟨h,h'⟩
    · exact h.not_ge (eight (n:=2*x+1) (by omega) hx (by omega))
    exact h'.not_ge (fourteen (n:=2*x+1) (by omega) h (by omega))
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact aux (p-1) (by omega) (by omega) (.inl h')
  exact aux (q-1) (by omega) (by omega) (.inr ⟨by omega,h'⟩)

theorem corners (hp : p.Prime) (hq : q.Prime) (hp' : 5≤p) (hq' : 41≤q) (ho : p≤q)
    (he : ¬Low p q) :
    ∃ x y u v, 0<x ∧ 0<y ∧ (¬2∣x ∨ ¬2∣y) ∧ (u=q-1 ∨ u=q+1) ∧
      (v=p-1 ∨ (p<27 ∧ v=p-3)) ∧ x∣v ∧ y∣u ∧ x*y*8=v*u ∧
      a p*a q*a 4<a (x*4)*a (y*4) := by
  have h₁ := hp.eq_two_or_odd
  have h₂ := hq.eq_two_or_odd
  unfold Low at he
  by_cases hl : p<27 ∨ 4∣p-1
  · let x := (p-1)/4
    obtain ⟨u,y,hu,hy,hy'⟩ : ∃ u y, (u=q-1 ∨ u=q+1) ∧ 2*y=u ∧ ¬2∣y := by
      by_cases h : 4∣q-1
      · exact ⟨q+1,(q+1)/2,.inr rfl,by omega,by omega⟩
      exact ⟨q-1,(q-1)/2,.inl rfl,by omega,by omega⟩
    refine ⟨x,y,u,4*x,by unfold x;omega,by omega,.inr hy',hu,by unfold x;omega,
      dvd_mul_left ..,by rw [←hy]; exact dvd_mul_left ..,?_,
      right_gain hp hq hp' hq' hl rfl hy hu (by omega)⟩
    rw [←hy];ring
  obtain ⟨x,hx⟩ := show 2∣p-1 by omega
  obtain ⟨u,y,hu,hy⟩ : ∃ u y, (u=q-1 ∨ u=q+1) ∧ 4*y=u := by
    by_cases h : 4∣q-1
    · exact ⟨q-1,(q-1)/4,.inl rfl,by omega⟩
    exact ⟨q+1,(q+1)/4,.inr rfl,by omega⟩
  refine ⟨x,y,u,p-1,by omega,by omega,.inl (by omega),hu,.inl rfl,
    by rw [hx]; exact dvd_mul_left ..,by rw [←hy];exact dvd_mul_left ..,?_,
    left_gain hp hq (by omega) ho hx.symm hy hu (by omega)⟩
  rw [←hy,hx];ring

end A211384Odd23
#print axioms A211384Odd23.Low.drop
#print axioms A211384Odd23.corners
