import A211384Track22FiniteSpanProjectPrice

/-!
# Multiplying an adjacent pair by an unrelated prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z i j : Nat} {e : Finset Nat}

def SpanNeighbor (z r s : Nat) := SpanOddDiv z s ∧ s≠r ∧ s<2*r ∧ r<2*s

def SpanFriend (z r s : Nat) :=
  Factor z r ∧ Factor z s ∧ 2<r ∧ 2<s ∧ r≠s ∧ s<2*r ∧ r<2*s

theorem SpanFriend.symm (h : SpanFriend z r s) : SpanFriend z s r :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.1.symm,h.2.2.2.2.2.2,h.2.2.2.2.2.1⟩

theorem SpanFriend.start (h : SpanFriend z r s) : SpanOddDiv z r :=
  ⟨by have := h.2.2.1;omega,odd_prime_not_even h.1.prime h.2.2.1,h.1.dvd⟩

theorem SpanFriend.neighbor (h : SpanFriend z r s) : SpanNeighbor z r s :=
  ⟨h.symm.start,h.2.2.2.2.1.symm,h.2.2.2.2.2⟩

theorem SpanFriend.lift (h : SpanFriend z r s) (fp : Factor z p)
    (hp : 2<p) (he : p≠s) : SpanNeighbor z (p*r) (p*s) := by
  obtain ⟨_,fs,_,hs,hh,h₁,h₂⟩ := h
  refine ⟨span_packet_pair fp fs hp hs he,
    fun hk=>hh.symm (Nat.mul_left_cancel (by omega : 0<p) hk),?_,?_⟩
  · rw [Nat.mul_left_comm 2 p]
    exact Nat.mul_lt_mul_of_pos_left h₁ (by omega)
  rw [Nat.mul_left_comm 2 p]
  exact Nat.mul_lt_mul_of_pos_left h₂ (by omega)

theorem SpanFriend.lift_right (h : SpanFriend z r s) (fp : Factor z p)
    (hp : 2<p) (he : p≠s) : SpanNeighbor z (r*p) (s*p) := by
  rw [Nat.mul_comm r p,Nat.mul_comm s p]
  exact h.lift fp hp he

theorem SpanPacket.friend (h : SpanPacket z e) (hr : r∈e) (hs : s∈e)
    (hh : r≠s) : SpanFriend z r s :=
  ⟨(h.1 _ hr).1,(h.1 _ hs).1,(h.1 _ hr).2,(h.1 _ hs).2,hh,h.2 _ hs _ hr,h.2 _ hr _ hs⟩

theorem span_project_triple (h₁ : SpanNeighbor z p r)
    (h₂ : SpanNeighbor z p s) (h₃ : SpanNeighbor z p t)
    (hr : r≠s) (hs : r≠t) (ht : s≠t) :
    ∃ e : Finset Nat, (∀ i∈e, SpanNeighbor z p i) ∧ e.card=3 := by
  refine ⟨{r,s,t},?_,by simp [hr,hs,ht]⟩
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃

def SpanCeiling (z k : Nat) := ∀ p, SpanOddDiv z p →
  ∀ e : Finset Nat, (∀ i∈e, SpanNeighbor z p i) → e.card<k

theorem SpanCeiling.third (h : SpanCeiling z 3) (hp : SpanOddDiv z p)
    (h₁ : SpanNeighbor z p r) (h₂ : SpanNeighbor z p s)
    (h₃ : SpanNeighbor z p t) (hr : r≠s) (hs : r≠t) (ht : s≠t) : False := by
  obtain ⟨e,he,hd⟩ := span_project_triple h₁ h₂ h₃ hr hs ht
  have := h p hp e he
  omega

theorem SpanCeiling.second (h : SpanCeiling z 2) (hp : SpanOddDiv z p)
    (h₁ : SpanNeighbor z p r) (h₂ : SpanNeighbor z p s) (hr : r≠s) : False := by
  have hc : ({r,s}: Finset Nat).card=2 := by simp [hr]
  have := h p hp {r,s} (by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact h₁
    · exact h₂)
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanFriend.lift
#print axioms A211384Rounding.SpanCeiling.third
#print axioms A211384Rounding.SpanCeiling.second
