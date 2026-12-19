import A211384Track22JointManyFourOrders

/-!
# Separation at four distinct primes without residue restrictions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l : List Nat}

structure FourDelete (n b p A : Nat) extends OddBand n b (p*A) where
  large : 10^10≤p
  least : ∀ q, Factor (p*A) q → p≤q
  spare : ∀ i j, ∃ s, Factor A s ∧ s≠p ∧ s≠i ∧ s≠j
  spread : DivSpread (p*A)

theorem FourDelete.positive (h : FourDelete n b p A) : 0<A :=
  Nat.pos_of_mul_pos_left (Nat.lt_trans Nat.zero_lt_one h.low.1)

theorem FourDelete.left (h : FourDelete n b p A) (hd : Removed p A d) :
    p*d<A := by
  have hv := Nat.pos_of_dvd_of_pos hd.dvd h.positive
  obtain ⟨r,hr,he,hm⟩ := hd
  have hh := h.least r ⟨hr,Nat.dvd_trans ⟨d,hm⟩ (Nat.dvd_mul_left ..)⟩
  rw [hm]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hv

theorem FourDelete.distinct (h : FourDelete n b p A)
    (hs : l.Pairwise (fun i j=>j<i)) (hl : ∀ i∈l, Removed p A i) :
    (manyRows p A l).Nodup := by
  have hn : l.Nodup := hs.imp (fun e=>Nat.ne_of_gt e)
  have hp := h.large
  rw [manyRows,List.nodup_cons,List.nodup_append]
  refine ⟨?_,hs.map (p*·) (fun i j he=>Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_left he
    (by omega))),hn,?_⟩
  · intro ht
    rcases List.mem_append.mp ht with hi|hi
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hi
      exact Nat.ne_of_lt (h.left (hl i hi)) he
    exact Nat.lt_irrefl A ((hl A hi).lt h.positive)
  intro i hi j hj
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
  exact Ne.symm ((hl _ hd).not_multiple (hl _ hj) h.positive (by omega))

theorem FourDelete.live (h : FourDelete n b p A) (hd : Live p A d) :
    0<d ∧ d≤A ∧ d∣p*A := by
  have hp := h.large
  rcases hd with rfl|he|⟨x,hx,rfl⟩
  · exact ⟨h.positive,Nat.le_refl _,Nat.dvd_mul_left ..⟩
  · exact ⟨Nat.pos_of_dvd_of_pos he.dvd h.positive,Nat.le_of_lt (he.lt h.positive),
      Nat.dvd_trans he.dvd (Nat.dvd_mul_left ..)⟩
  exact ⟨Nat.mul_pos (by omega) (Nat.pos_of_dvd_of_pos hx.dvd h.positive),
    Nat.le_of_lt (h.left hx),Nat.mul_dvd_mul_left _ hx.dvd⟩

theorem FourDelete.common (h : FourDelete n b p A) (hi : Live p A i) (hj : Live p A j) :
    ∃ s, 10^10≤s ∧ s∣i ∧ s∣j := by
  obtain ⟨r,hr⟩ := live_remaining hi
  obtain ⟨t,ht⟩ := live_remaining hj
  obtain ⟨s,hs,_,hsr,hst⟩ := h.spare r t
  exact ⟨s,Nat.le_trans h.large (h.least _ ⟨hs.prime,Nat.dvd_mul_left_of_dvd hs.dvd _⟩),
    hr _ hs hsr,ht _ hs hst⟩

theorem FourDelete.limits (h : FourDelete n b p A) (hi : Live p A i) :
    10^10≤i ∧ i≤A ∧ Q 2 i≤b := by
  obtain ⟨s,hs,hd,_⟩ := h.common hi hi
  obtain ⟨hh,ha,he⟩ := h.live hi
  have ht := Nat.le_trans hs (Nat.le_of_dvd hh hd)
  exact ⟨ht,ha,(h.part he (by omega)).2.2⟩

theorem FourDelete.gap (h : FourDelete n b p A) (hi : Live p A i)
    (hj : Live p A j) (he : i<j) : 2*i≤j := by
  obtain ⟨s,hs,⟨u,hu⟩,⟨v,hv⟩⟩ := h.common hi hj
  obtain ⟨hx,_,h₁⟩ := h.live hi
  have h₂ := (h.live hj).2.2
  have ht := (h.limits hi).1
  subst i j
  have hl := Nat.lt_of_mul_lt_mul_left he
  have hh := Nat.mul_le_mul_left s (show u+1≤v from hl)
  rw [Nat.mul_add,Nat.mul_one] at hh
  exact Nat.le_of_lt (h.spread _ _ h₁ h₂ (by omega) (by omega))

theorem FourDelete.spacing (h : FourDelete n b p A)
    (hs : l.Pairwise (fun i j=>j<i)) (hl : ∀ i∈l, Removed p A i) :
    FiveSpaced (manyRows p A l) := by
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (h.distinct hs hl))
  intro i j hi hj he
  rcases Nat.lt_or_gt_of_ne he with ht|ht
  · exact .inl (h.gap (live_rows hl hi) (live_rows hl hj) ht)
  exact .inr (h.gap (live_rows hl hj) (live_rows hl hi) ht)

end A211384Rounding
#print axioms A211384Rounding.FourDelete.common
#print axioms A211384Rounding.FourDelete.limits
#print axioms A211384Rounding.FourDelete.spacing
