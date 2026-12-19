import A211384Track22ListCap

/-!
# An earlier composite with a bounded greedy multiplier at equality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

theorem maximal15_one (hl : maximal15 l=true) : l.prod%15=1 := by
  simp [maximal15] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem AboveTwo.five_product (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x →
      l.length≤5 ∧ (l.length=5 → l.prod%15=1 ∧ a l.prod≤b*modulus l.prod ∧
        ∃ p q r s, Factor l.prod p ∧ Factor l.prod q ∧ Factor l.prod r ∧
          Factor l.prod s ∧ t≤p ∧ p<q ∧ q<r ∧ r<s ∧ p*(q*(r*s))∣l.prod) := by
  obtain ⟨u,hu⟩ := hg.five_large b
  obtain ⟨v,hv⟩ := hg.forced_fifteen b
  obtain ⟨w,hw⟩ := hg.odd_four_distinct b b
  refine ⟨u+v+w+6,?_⟩
  intro n x l h hs hd
  obtain ⟨hl,ht⟩ := hu n x l h (fun p hp =>
    ⟨(hs p hp).1,Nat.le_trans (by omega) (hs p hp).2⟩) hd
  refine ⟨hl,?_⟩
  intro he
  have hh := maximal15_one (ht he)
  rw [prod_mod_map,list_perm_product (List.mergeSort_perm l residueOrder)] at hh
  have ht' : u+v+w+6≤l.prod := by
    cases l with
    | nil => simp at he
    | cons p s =>
      have hp : p∣(p::s).prod := by rw [List.prod_cons];exact Nat.dvd_mul_right ..
      exact Nat.le_trans (hs p (List.mem_cons_self ..)).2 (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd
        (by have := h.low.1;omega : 0<x)) hp)
  obtain ⟨_,hn,hc⟩ := h.part hd (by omega)
  have hm := hv n l.prod h.before (by omega) hn hc hh
  obtain ⟨p,q,r,s,hp,hq,hr,hs',_,hl,hl',hl'',ha⟩ := hw n l.prod h.before
    (by omega) hn (fun hv => h.odd (Nat.dvd_trans hv hd)) hc hm
  exact ⟨hh,hm,p,q,r,s,hp,hq,hr,hs',(hs p (hs.mem hp.prime hp.dvd)).2,hl,hl',hl'',ha⟩

end A211384Rounding
#print axioms A211384Rounding.maximal15_one
#print axioms A211384Rounding.AboveTwo.five_product
