import A211384Track22FourBoundOneColor

/-!
# Deletion columns containing the large common prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def SingleColumn (p A s r d : Nat) := IsPrime r ∧ r≠p ∧ A=r*d ∧ s∣d
def SingleMember (p A s i : Nat) :=
  i=A ∨ ∃ r d, SingleColumn p A s r d ∧ (i=d ∨ i=p*d)

theorem SingleColumn.ne (h : SingleColumn p A s r d) (f : SingleRow n b p A w s) : r≠s := by
  intro he
  apply f.once
  rw [h.2.2.1,he]
  exact Nat.mul_dvd_mul_left _ h.2.2.2

theorem SingleColumn.factor (h : SingleColumn p A s r d) : Factor A r := ⟨h.1,d,h.2.2.1⟩

theorem SingleRow.less (f : SingleRow n b p A w s) (hd : Removed p A d) : p*d<A := by
  have hv := Nat.pos_of_dvd_of_pos hd.dvd f.pos
  obtain ⟨r,hr,he,hm⟩ := hd
  have hh := f.first r ⟨hr,Nat.dvd_trans ⟨d,hm⟩ (Nat.dvd_mul_left ..)⟩
  rw [hm]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hv

theorem SingleRow.member (f : SingleRow n b p A w s) (hi : SingleMember p A s i) :
    i∣p*A ∧ s∣i ∧ 2*w≤i ∧ i<p*A := by
  have hb : i∣p*A ∧ s∣i ∧ i≤A := by
    rcases hi with rfl|⟨r,d,⟨hr,hn,he,hd⟩,hi⟩
    · exact ⟨Nat.dvd_mul_left ..,f.partA,Nat.le_refl _⟩
    have hh : Removed p A d := ⟨r,hr,hn,he⟩
    rcases hi with rfl|rfl
    · exact ⟨Nat.dvd_mul_left_of_dvd hh.dvd p,hd,Nat.le_of_lt (hh.lt f.pos)⟩
    exact ⟨Nat.mul_dvd_mul_left p hh.dvd,Nat.dvd_mul_left_of_dvd hd p,Nat.le_of_lt (f.less hh)⟩
  exact ⟨hb.1,hb.2.1,f.ge hb.1 hb.2.1,
    Nat.lt_of_le_of_lt hb.2.2 (lt_index f.prime.large f.pos)⟩

theorem single_member (hl : ∀ i∈l, Removed p A i ∧ s∣i)
    (hi : i∈manyRows p A l) : SingleMember p A s i := by
  have hk (i) (hi : i∈l) : ∃ r, SingleColumn p A s r i := by
    obtain ⟨⟨r,hr,hn,he⟩,hs⟩ := hl _ hi
    exact ⟨r,hr,hn,he,hs⟩
  rcases List.mem_cons.mp hi with he|he
  · exact .inl he
  rcases List.mem_append.mp he with hh|hh
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hh
    obtain ⟨r,hr⟩ := hk _ hd
    exact .inr ⟨r,d,hr,.inr rfl⟩
  obtain ⟨r,hr⟩ := hk _ hh
  exact .inr ⟨r,i,hr,.inl rfl⟩

theorem SingleRow.distinct (f : SingleRow n b p A w s)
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

end A211384Rounding
#print axioms A211384Rounding.SingleColumn.ne
#print axioms A211384Rounding.SingleColumn.factor
#print axioms A211384Rounding.SingleRow.less
#print axioms A211384Rounding.SingleRow.member
#print axioms A211384Rounding.single_member
#print axioms A211384Rounding.SingleRow.distinct
