import A211384Track22SquareChain

/-!
# Other deleted primes still divide the first cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat}

def Supports (p x d : Nat) (l : List Nat) := ∀ t∈l, ∃ r, IsPrime r ∧ r≠p ∧ x=r*t ∧ r∣d

theorem supports_tail (hx : 0<x) (ho : (d::l).Pairwise (· < ·))
    (hl : ∀ y∈d::l, Removed p x y) : Supports p x d l := by
  intro t ht
  obtain ⟨r,hr,hn,he⟩ := hl t (.tail _ ht)
  have hh := (List.pairwise_cons.mp ho).1 t ht
  exact ⟨r,hr,hn,he,(hl d (.head _)).divides_other hr he (by omega) hx⟩

theorem Supports.peel (h : Supports p x d (t::l)) (ho : (t::l).Pairwise (· < ·))
    (hd : 0<d) : ∃ r e, IsPrime r ∧ r≠p ∧ d=r*e ∧ 0<e ∧ e<d ∧ Supports p x e l := by
  obtain ⟨r,hr,hn,he,e,hh⟩ := h t (.head _)
  subst d
  have hp := Nat.pos_of_mul_pos_left hd
  refine ⟨r,e,hr,hn,rfl,hp,lt_index hr.large hp,?_⟩
  intro v hv
  obtain ⟨s,hs,hn',he',hh'⟩ := h v (.tail _ hv)
  have hg : ¬s∣r := by
    intro hc
    have := (hr.factors s hc).resolve_left (by have := hs.large;omega)
    subst s
    have := Nat.mul_left_cancel (by have := hr.large;omega : 0<r) (he.symm.trans he')
    have := (List.pairwise_cons.mp ho).1 v hv
    omega
  exact ⟨s,hs,hn',he',(hs.coprime_of_not_dvd hg).dvd_of_dvd_mul_left hh'⟩

theorem Supports.length (h : Supports p x d l) (ho : l.Pairwise (· < ·))
    (hd : 0<d) : l.length<d := by
  induction l generalizing d with
  | nil => exact hd
  | cons t l ih =>
    obtain ⟨r,e,_,_,_,hp,hl,ht⟩ := h.peel ho hd
    have := ih ht (List.pairwise_cons.mp ho).2 hp
    rw [List.length_cons]
    omega

theorem LowThree.step (h : LowThree n b (r*d)) (hr : IsPrime r)
    (hn : r≠3) (hd : 5≤d) : Q 3 d*Q 3 d≤b^5*Q 3 (r*d) := by
  have ht : Removed 3 (r*d) d := ⟨r,hr,hn,rfl⟩
  exact h.wide ht.dvd (Nat.dvd_refl _) hd (ht.top h.odd)

end A211384Rounding
#print axioms A211384Rounding.supports_tail
#print axioms A211384Rounding.Supports.peel
#print axioms A211384Rounding.Supports.length
#print axioms A211384Rounding.LowThree.step
