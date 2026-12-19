import A211384Track22SmallList

/-!
# No short product of large prime factors is one modulo fifteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

def clear15 (l : List Nat) : Prop :=
  ∀ s : List Nat, s.Sublist l → 0<s.length → s.length≤4 → s.prod%15≠1

def units15 : List Nat := [2,4,7,8,11,13,14]

theorem prod_mod_map (l : List Nat) : (l.map (· % 15)).prod%15=l.prod%15 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,List.prod_cons,List.prod_cons,Nat.mul_mod,ih,Nat.mod_mod,←Nat.mul_mod]

theorem AboveTwo.avoid_short (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x →
      0<l.length → l.length≤4 → l.prod%15≠1 := by
  obtain ⟨i,hi⟩ := hg.odd_four_distinct b b
  obtain ⟨j,hj⟩ := hg.four_odd_least b b
  obtain ⟨k,hk⟩ := hg.forced_fifteen b
  refine ⟨i+j+k+6,?_⟩
  intro n x l h hs hd hl hu he
  have ht : i+j+k+6≤l.prod := by
    cases l with
    | nil => simp at hl
    | cons p s =>
      have hv := (hs p (List.mem_cons_self ..)).2
      have hp : p∣(p::s).prod := by rw [List.prod_cons];exact Nat.dvd_mul_right ..
      exact Nat.le_trans hv (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd
        (by have := h.low.1;omega : 0<x)) hp)
  obtain ⟨_,hn,hc⟩ := h.part hd (by omega)
  have hm := hk n l.prod h.before (by omega) hn hc he
  obtain ⟨p,q,r,s,hp,hq,hr,hs',_,hl,hl',hl'',ha⟩ := hi n l.prod h.before
    (by omega) hn (fun hv => h.odd (Nat.dvd_trans hv hd)) hc hm
  obtain ⟨hv,hv'⟩ := hs.four hu hp hq hr hs' ha
  rw [hv'] at hm hn hc
  have := hj n p q r s h.before hp.prime hq.prime hr.prime hs'.prime hl hl' hl'' hn hc hm
  omega

theorem AboveTwo.residues (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x →
      (l.map (· % 15)) ⊆ units15 ∧ clear15 (l.map (· % 15)) := by
  obtain ⟨u,hu⟩ := hg.avoid_short b
  obtain ⟨v,hv⟩ := hg.good_classes b
  refine ⟨u+v,?_⟩
  intro n x l h hs hd
  constructor
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hi,ht⟩ := hs p hp
    have hh : p∣x := Nat.dvd_trans (show p∣l.prod from by
      rw [list_perm_product (List.perm_cons_erase hp),List.prod_cons];exact Nat.dvd_mul_right ..) hd
    have := (hv n x (u+v) h (by omega)).single p ⟨hi,hh⟩ ht
    simp [units15]
    unfold Single Group at this
    omega
  intro s ha hl ht
  obtain ⟨r,hr,rfl⟩ := List.sublist_map_iff.mp ha
  rw [prod_mod_map]
  rw [List.length_map] at hl ht
  exact hu n x r h (fun p hp => ⟨(hs p (hr.subset hp)).1,
    Nat.le_trans (by omega) (hs p (hr.subset hp)).2⟩) (Nat.dvd_trans (list_product_divides hr) hd) hl ht

end A211384Rounding
#print axioms A211384Rounding.prod_mod_map
#print axioms A211384Rounding.AboveTwo.avoid_short
#print axioms A211384Rounding.AboveTwo.residues
