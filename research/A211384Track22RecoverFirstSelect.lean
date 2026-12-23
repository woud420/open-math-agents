import A211384Track22RecoverFirstTie

/-!
# Every failed prime comparison gives a first contact after twelve
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem LateTie.first (h : LateTie n z x y) (hl : 12 < n) :
    ∃ i j u v, i ≤ n ∧ FirstTie i j u v := by
  classical
  let P (i : ℕ) := 12 < i ∧ ∃ j u v, LateTie i j u v
  have hp : ∃ i, P i := ⟨n,hl,z,x,y,h⟩
  let i := Nat.find hp
  have hi : i ≤ n := Nat.find_min' hp ⟨hl,z,x,y,h⟩
  have he : P i := Nat.find_spec hp
  let F (j : ℕ) := ∃ u v, LateTie i j u v
  let j := Nat.findGreatest F i
  have hb (d : ℕ) (hd : F d) : d ≤ i := by
    obtain ⟨u,v,hg⟩ := hd
    have := hg.floor
    omega
  obtain ⟨d,hd⟩ := he.2
  have hj : F j := Nat.findGreatest_spec (hb d hd) hd
  obtain ⟨u,v,ht⟩ := hj
  refine ⟨i,j,u,v,hi,ht,he.1,?_,?_⟩
  · exact fun i' j' u' v' hl' hi' hh => Nat.find_min hp hi' ⟨hl',j',u',v',hh⟩
  intro j' u' v' hg
  have hd' : F j' := ⟨u',v',hg⟩
  exact Nat.le_of_not_lt fun hl' =>
    Nat.findGreatest_is_greatest (P:=F) hl' (hb j' hd') hd'

theorem Tilt.contact (h : Tilt n z x y) : LateTie n z x y :=
  ⟨h.base,h.left,h.right,h.fit,h.loss.le⟩

theorem earliest_tie (hd : ¬ Prior n) : ∃ i z x y, i < n ∧ FirstTie i z x y := by
  obtain ⟨i,j,u,v,hi,h,_⟩ := bounded_failure hd
  have hl : 12 < i := Nat.lt_of_not_ge fun he =>
    h.loss.ne (h.toTilt.contact.initial he).2.2.2.2
  obtain ⟨r,z,x,y,hr,hg⟩ := h.toTilt.contact.first hl
  exact ⟨r,z,x,y,hr.trans_lt hi,hg⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.LateTie.first
#print axioms A211384Rounding.LastFall.Tilt.contact
#print axioms A211384Rounding.LastFall.earliest_tie
