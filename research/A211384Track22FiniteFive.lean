import A211384Track22ListBack
import A211384Track22FiniteGrowth

/-!
# The factor count in ordered prefixes and at a first binary decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

theorem PrimesOver.lower (h : PrimesOver l t) (hh : 0<l.length) (hd : l.prod∣x) (hx : 0<x) :
    t≤x := by
  cases l with
  | nil => simp at hh
  | cons p s =>
    have hp : p∣(p::s).prod := by rw [List.prod_cons];exact Nat.dvd_mul_right ..
    exact Nat.le_trans (h p (List.mem_cons_self ..)).2 (Nat.le_of_dvd hx (Nat.dvd_trans hp hd))

theorem finite_five (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x →
      l.length≤5 ∧ (l.length=5 → l.prod%15=1 ∧ a l.prod≤b*modulus l.prod) := by
  rcases above_or_bounded with hg|⟨w,h⟩
  · obtain ⟨t,ht⟩ := hg.five_product b
    refine ⟨t,?_⟩
    intro n x l hx hs hd
    obtain ⟨hl,he⟩ := ht n x l hx hs hd
    exact ⟨hl,fun hv => ⟨(he hv).1,(he hv).2.1⟩⟩
  refine ⟨w,?_⟩
  intro n x l hx hs hd
  obtain ⟨hl,hn,_⟩ := hx.low
  have := h n hx.before
  have hi := Nat.le_of_not_lt fun he => Nat.not_le_of_lt (show x<w by omega)
    (hs.lower he hd (by omega))
  omega

theorem shorter_prod {s : List Nat} (hs : s.Sublist l) (hl : s.length<l.length)
    (hp : PrimesOver l t) (hv : 0<l.prod) : s.prod<l.prod := by
  obtain ⟨u,hu⟩ := hs.exists_perm_append
  cases u with
  | nil => have := hu.length_eq; simp at this;omega
  | cons p u =>
    have hh := (hp p (hu.mem_iff.mpr (List.mem_append_right _ (List.mem_cons_self ..)))).1.large
    have hx := Nat.pos_of_dvd_of_pos (list_product_divides hs) hv
    rw [list_perm_product hu,List.prod_append] at hv ⊢
    have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left hv)
      (show p∣(p::u).prod by rw [List.prod_cons];exact Nat.dvd_mul_right ..)
    rw [Nat.mul_comm]
    exact lt_index (by omega) hx

theorem AboveTwo.binary_five (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ q z l, Peak 2 q z → ¬2∣z → Q 2 z≤b → PrimesOver l t → l.prod∣q*z →
      l.length≤5 ∧ (l.length=5 → l.prod%15=1) := by
  obtain ⟨t,ht⟩ := hg.residues b
  refine ⟨t,?_⟩
  intro q z l h ho hb hs hd
  by_cases hf : l.length<5
  · omega
  have hq := h.pair.right.large
  have hz := h.base
  have hq' := h.pair.odd.resolve_left (by decide)
  have hu := offset_not_even (odd_prime_not_even h.pair.right (by omega)) ho
  let r := l.mergeSort residueOrder
  have hh : r.Perm l := List.mergeSort_perm l residueOrder
  have hr : PrimesOver r t := fun p hp => hs p (hh.mem_iff.mp hp)
  have hd' : r.prod∣q*z := by rw [list_perm_product hh];exact hd
  have hv := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  have hx := Nat.pos_of_dvd_of_pos hd' hv
  have hw := hh.length_eq
  have H (s : List Nat) (he : s.Sublist r) (hl : 0<s.length) (hi : s.length≤4) :
      (s.map (· % 15)) ⊆ units15 ∧ clear15 (s.map (· % 15)) := by
    have hv' := Nat.lt_of_lt_of_le (shorter_prod he (by omega) hr hx) (Nat.le_of_dvd hv hd')
    have ha := Nat.dvd_trans (list_product_divides he) hd'
    have hp : PrimesOver s t := fun p hp => hr p (he.subset hp)
    have hs' : 1<s.prod := by
      have hs'' : PrimesOver s 2 := fun p h => ⟨(hp p h).1,(hp p h).1.large⟩
      exact hs''.lower hl (Nat.dvd_refl _) (Nat.pos_of_dvd_of_pos ha hv)
    exact ht _ _ s ⟨h.before,⟨hs',by rw [Nat.mul_assoc];omega,h.joint_all ho hb _ hs' ha⟩,
      fun hh => hu (Nat.dvd_trans hh ha)⟩ hp (Nat.dvd_refl _)
  have hs'' : r.map (· % 15) ⊆ units15 := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (H [v] (List.singleton_sublist.mpr hv) (by simp) (by simp)).1 (by simp)
  have hc : clear15 (r.map (· % 15)) := by
    intro s hs hl hi
    obtain ⟨v,hv,rfl⟩ := List.sublist_map_iff.mp hs
    have ha := H v hv (by simpa using hl) (by simpa using hi)
    exact ha.2 _ (List.Sublist.refl _) hl hi
  obtain ⟨hl,he⟩ := residue_ending hs'' hc (residues_sorted l)
  rw [List.length_map,hw] at hl he
  refine ⟨hl,?_⟩
  intro hv
  have := maximal15_one (he hv)
  rwa [prod_mod_map,list_perm_product hh] at this

theorem finite_binary_five (b : Nat) :
    ∃ t, ∀ q z l, Peak 2 q z → ¬2∣z → Q 2 z≤b → PrimesOver l t → l.prod∣q*z →
      l.length≤5 ∧ (l.length=5 → l.prod%15=1) := by
  rcases above_or_bounded with hg|⟨w,h⟩
  · exact hg.binary_five b
  refine ⟨w,?_⟩
  intro q z l hp _ _ hs hd
  have hn := h _ hp.before
  rw [Nat.mul_assoc] at hn
  have hv := Nat.mul_pos (by have := hp.pair.right.large;omega : 0<q)
    (by have := hp.base;omega : 0<z)
  have := Nat.le_of_not_lt fun he => Nat.not_le_of_lt (show q*z<w by omega)
    (hs.lower he hd hv)
  omega

end A211384Rounding
#print axioms A211384Rounding.PrimesOver.lower
#print axioms A211384Rounding.finite_five
#print axioms A211384Rounding.shorter_prod
#print axioms A211384Rounding.AboveTwo.binary_five
#print axioms A211384Rounding.finite_binary_five
