import A211384Track22DeletionList

/-!
# A telescoping estimate on the ordered list of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat} {D : Nat}

def Links (p x D : Nat) := ∀ d y, Removed p x d → (Removed p x y ∨ y=x) → d<y →
  Q p d*Q p d≤D*Q p y

theorem AboveTwo.links (hg : AboveTwo) (b : Nat) :
    ∃ D, 1≤D ∧ b^5≤D ∧ ∀ n x, LowThree n b x → Links 3 x D := by
  obtain ⟨w,hw⟩ := hg.deleted_square b
  let c := a (3*(w+5))
  refine ⟨1+b^5+c*c,by omega,by omega,?_⟩
  intro n x h d y hd hy hl
  have hh := Nat.pos_of_dvd_of_pos hd.dvd h.pos
  by_cases he : d<w+5
  · have hv := bounded_transfer (p:=3) hh (by omega : d≤w+5)
    have hu := Nat.mul_le_mul hv hv
    have hf := Nat.le_mul_of_pos_right (1+b^5+c*c)
      (q_pos (by decide : 0<3) (by omega : 0<y))
    unfold c at *
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right (Q 3 y) (by omega : b^5≤1+b^5+c*c))
  rcases hy with hy|rfl
  · exact hw n x d y h hd hy (by omega) hl
  exact h.wide hd.dvd (Nat.dvd_refl _) (by omega) (hd.top h.odd)

theorem link_chain (hc : Links p x D) (hx : 0<x)
    (ho : (d::l).Pairwise (· < ·)) (hl : ∀ y∈d::l, Removed p x y) :
    Q p d*fee p (d::l)≤D^(l.length+1)*Q p x := by
  induction l generalizing d with
  | nil =>
    have hd := hl d (by simp)
    rw [fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact hc d x hd (.inr rfl) (hd.lt hx)
  | cons y l ih =>
    obtain ⟨hd,hu⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ht,hv⟩ := List.pairwise_cons.mp ho
    have hs := hc d y hd (.inl (hu y (by simp))) (ht y (by simp))
    have hh := ih hv hu
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ',Nat.mul_assoc D]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hh

theorem head_cost (hp : 0<p) (hc : Links p x D) (hx : 0<x)
    (ho : (d::l).Pairwise (· < ·)) (hl : ∀ y∈d::l, Removed p x y)
    (hm : Q p x≤b*fee p (d::l)) : Q p d≤b*D^(l.length+1) := by
  apply Nat.le_of_mul_le_mul_right _ (fee_pos hp hx hl)
  rw [Nat.mul_comm b,Nat.mul_assoc]
  exact Nat.le_trans (link_chain hc hx ho hl) (Nat.mul_le_mul_left _ hm)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.links
#print axioms A211384Rounding.link_chain
#print axioms A211384Rounding.head_cost
