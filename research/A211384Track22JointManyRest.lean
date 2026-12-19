import A211384Track22SpreadRow
import A211384Track22JointTailFlat

/-!
# Distinct centers on the two deletion rows share a large prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l : List Nat}

theorem SpreadRow.distinct (f : SpreadRow n b p A w)
    (hs : l.Pairwise (fun i j=>j<i)) (hl : ∀ i∈l, Removed p A i) :
    (manyRows p A l).Nodup := by
  have hn : l.Nodup := hs.imp (fun h=>Nat.ne_of_gt h)
  have hp := f.hi
  rw [manyRows,List.nodup_cons,List.nodup_append]
  refine ⟨?_,hs.map (p*·) (fun i j h=>Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_left h
    (by omega))),hn,?_⟩
  · intro ht
    rcases List.mem_append.mp ht with hi|hi
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hi
      exact Nat.ne_of_lt (f.less (hl i hi)) he
    exact Nat.lt_irrefl A ((hl A hi).lt f.pos)
  intro i hi j hj
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
  exact Ne.symm ((hl _ hd).not_multiple (hl _ hj) f.pos f.prime.large)

theorem live_remaining (hd : Live p A d) :
    ∃ r, ∀ s, Factor A s → s≠r → s∣d := by
  have remain {i} (hi : Removed p A i) : ∃ r, ∀ s, Factor A s → s≠r → s∣i := by
    obtain ⟨r,hr,_,he⟩ := hi
    exact ⟨r,fun s hs hne=>(hs.coprime (show Factor A r from ⟨hr,_,he⟩) hne).dvd_of_dvd_mul_left
      (by rw [←he];exact hs.dvd)⟩
  rcases hd with rfl|he|⟨x,hx,rfl⟩
  · exact ⟨p,fun _ hs _=>hs.dvd⟩
  · exact remain he
  obtain ⟨r,hr⟩ := remain hx
  exact ⟨r,fun s hs hne=>Nat.dvd_mul_left_of_dvd (hr s hs hne) p⟩

theorem SpreadRow.common (f : SpreadRow n b p A w) (hi : Live p A i) (hj : Live p A j) :
    ∃ s, 17≤s ∧ s∣i ∧ s∣j := by
  obtain ⟨r,hr⟩ := live_remaining hi
  obtain ⟨t,ht⟩ := live_remaining hj
  obtain ⟨s,hs,_,hsr,hst,_⟩ := f.spare r t t
  exact ⟨s,f.least _ ⟨hs.prime,Nat.dvd_mul_left_of_dvd hs.dvd _⟩,hr _ hs hsr,ht _ hs hst⟩

theorem SpreadRow.space (f : SpreadRow n b p A w) (hi : Live p A i)
    (hj : Live p A j) (he : i<j) : 2*i≤j ∧ (j%3=1 → 6*i<j) := by
  obtain ⟨s,hs,⟨u,hu⟩,⟨v,hv⟩⟩ := f.common hi hj
  obtain ⟨hx,_,h₁⟩ := f.live hi
  obtain ⟨_,ha,h₂⟩ := f.live hj
  have hh := lt_index f.prime.large f.pos
  have := f.large
  subst i j
  have hl := Nat.lt_of_mul_lt_mul_left he
  have ht := Nat.mul_le_mul_left s (show u+1≤v from hl)
  rw [Nat.mul_add,Nat.mul_one] at ht
  refine ⟨Nat.le_of_lt (f.spread _ _ h₁ h₂ (by omega) (by omega)),?_⟩
  intro hf
  apply Nat.lt_of_not_ge
  intro hz
  rw [Nat.mul_left_comm 6] at hz
  have := f.multiple h₁ h₂ (by omega) hx (by omega) hl
    (Nat.le_of_mul_le_mul_left hz (by omega))
  omega

end A211384Rounding
#print axioms A211384Rounding.SpreadRow.distinct
#print axioms A211384Rounding.live_remaining
#print axioms A211384Rounding.SpreadRow.common
#print axioms A211384Rounding.SpreadRow.space
