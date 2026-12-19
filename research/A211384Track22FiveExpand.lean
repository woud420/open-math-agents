import A211384Track22FivePlaceGap

/-!
# Appending a selection of low thirds to a list of large divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

theorem FiveRules.spaced (h : FiveRules n b y t) (hl : l.Nodup)
    (ha : ∀ i∈l, Anchor y i) : FiveSpaced l :=
  List.Pairwise.imp_of_mem (fun hi hj he => h.apart_base (ha _ hi) (ha _ hj) he) hl

theorem FiveRules.expand (h : FiveRules n b y t) (hl : l.Nodup) (hs : s.Nodup)
    (ha : ∀ i∈l, Anchor y i) (hb : ∀ i∈s, i∈l ∧ i%3=1) :
    FiveSpaced (l++s.map thirdAt) := by
  apply List.pairwise_append.mpr
  refine ⟨h.spaced hl ha, List.pairwise_map.mpr ?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ hs
    intro i j hi hj he
    exact h.apart_both (ha i (hb i hi).1) (ha j (hb j hj).1)
      (hb i hi).2 (hb j hj).2 he
  intro i hi z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact h.apart_shift (ha i hi) (ha j (hb j hj).1) (hb j hj).2

def pickAt (p i : Nat) := if i%3=1 then i else i/p

theorem pick_mem (p i : Nat) : pickAt p i=i ∨ pickAt p i=i/p := by
  unfold pickAt;split <;> simp

theorem FiveRules.pick (h : FiveRules n b y t) (hp : p%3=2)
    (hi : Anchor y i) (hd : p∣i) : (pickAt p i)%3=1 := by
  have ha := h.no_three hi.dvd
  have hb : (i/p)%3<3 := Nat.mod_lt _ (by decide)
  have hc : i%3=2*((i/p)%3)%3 := by
    have hh := congrArg (· % 3) (Nat.mul_div_cancel' hd)
    rw [Nat.mul_mod,hp] at hh
    exact hh.symm
  unfold pickAt
  split <;> omega

theorem FiveRules.pick_bound (h : FiveRules n b y t) (hp : p%3=2)
    (hi : Anchor y i) (hj : Anchor y (i/p)) (hd : p∣i) (hx : i≤x) :
    i/p≤4*thirdAt (pickAt p i) ∧
    1<thirdAt (pickAt p i) ∧ thirdAt (pickAt p i)≤x ∧ Q 2 (thirdAt (pickAt p i))≤b := by
  have ht := h.large
  have hl := Nat.div_le_self i p
  have ha := h.pick hp hi hd
  have hh := pick_mem p i
  have hb : Anchor y (pickAt p i) := by rcases hh with he|he <;> rw [he] <;> assumption
  obtain ⟨hc,hu,_,hv⟩ := hb.third h ha
  exact ⟨by omega,by omega,by omega,hv⟩

end A211384Rounding
#print axioms A211384Rounding.FiveRules.spaced
#print axioms A211384Rounding.FiveRules.expand
#print axioms A211384Rounding.pick_mem
#print axioms A211384Rounding.FiveRules.pick
#print axioms A211384Rounding.FiveRules.pick_bound
