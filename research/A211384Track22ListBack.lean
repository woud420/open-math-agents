import A211384Track22MaximalProduct

/-!
# Low predecessors for all products of up to four large primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat}

theorem AboveTwo.four_terms (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x →
      0<l.length → l.length≤4 → b*modulus l.prod<a l.prod := by
  obtain ⟨i,hi⟩ := hg.odd_four_distinct b b
  obtain ⟨j,hj⟩ := hg.four_odd_least b b
  refine ⟨i+j+6,?_⟩
  intro n x l h hs hd hl hu
  have ht : i+j+6≤l.prod := by
    cases l with
    | nil => simp at hl
    | cons p s =>
      have hv := (hs p (List.mem_cons_self ..)).2
      have hp : p∣(p::s).prod := by rw [List.prod_cons];exact Nat.dvd_mul_right ..
      exact Nat.le_trans hv (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd
        (by have := h.low.1;omega : 0<x)) hp)
  obtain ⟨_,hn,hc⟩ := h.part hd (by omega)
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨p,q,r,s,hp,hq,hr,hs',_,hl,hl',hl'',ha⟩ := hi n l.prod h.before
    (by omega) hn (fun hv => h.odd (Nat.dvd_trans hv hd)) hc hm
  obtain ⟨hv,hv'⟩ := hs.four hu hp hq hr hs' ha
  rw [hv'] at hm hn hc
  have := hj n p q r s h.before hp.prime hq.prime hr.prime hs'.prime hl hl' hl'' hn hc hm
  omega

theorem AboveTwo.four_back (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x →
      1<l.prod → l.length≤4 → Q 2 (l.prod-1)≤Q 2 l.prod := by
  obtain ⟨u,hu⟩ := hg.four_terms b
  refine ⟨u,?_⟩
  intro n x l h hl hd hv ht
  obtain ⟨_,_,hc⟩ := h.part hd hv
  have ho : ¬2∣l.prod := fun he => h.odd (Nat.dvd_trans he hd)
  have hi : 0<l.length := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [List.eq_nil_of_length_eq_zero he,List.prod_nil] at hv
    omega
  have hm := hu n x l h hl hd hi ht
  exact Nat.le_of_not_lt (fun hh => Nat.not_le_of_lt hm (Nat.le_trans
    (step_small (by omega : 3≤l.prod) (Nat.le_refl _) hh) (Nat.mul_le_mul_right _ hc)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.four_terms
#print axioms A211384Rounding.AboveTwo.four_back
