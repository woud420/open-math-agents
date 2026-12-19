import A211384Track22FourBoundOnePurePrice

/-!
# Summing the deletion prices between consecutive low centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SinglePure.chain (f : SinglePure n b p A t) (hu : p≤4*3^m)
    (ht : t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i) :
    halfQ (p*d)^(m+1)*fee p (d::l) ≤
      (b^(3*(m+1)+1))^(l.length+1)*halfQ A^(m+1) := by
  induction l generalizing d with
  | nil =>
    have hd := hl d (.head _)
    rw [fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact f.price hd ht hu (f.last hd ht)
  | cons y l ih =>
    obtain ⟨hd,hy⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho
    have hv := ha y (.head _)
    have hs := f.price hd ht hu (f.step hd (hy _ (.head _)) hv ht)
    have hh := ih (by omega) hb hy
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(3*(m+1)+1)),
      Nat.mul_assoc (b^(3*(m+1)+1))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hh

theorem AboveTwo.pure_head (hg : AboveTwo) (hp : IsPrime p) (hh : 17≤p) (b c : Nat) :
    ∃ u, ∀ n A t d l, SinglePure n b p A t → t≤d → (d::l).Pairwise (· < ·) →
      (∀ i∈d::l, Removed p A i) → Q p A≤c*fee p (d::l) → d<u := by
  obtain ⟨m,h₀,h₁⟩ := pure_exponent hp hh
  obtain ⟨i,hi⟩ := hg.mixed_length b
  let B := (b^(3*(m+1)+1))^i*(b*c)
  obtain ⟨u,hu⟩ := hg.triples.isolated (B+b)
  refine ⟨2*u,?_⟩
  intro n A t d l f ht ho hl hm
  have hr := f.large
  have hd := hl d (.head _)
  have hf := f.finish (Nat.le_trans ht (Nat.le_of_lt (hd.lt f.pos))) h₀
  have hj := hi n p A f.toOddBand _ ho hl
  rw [List.length_cons] at hj
  obtain ⟨_,hc,hn⟩ := f.part_pair hd.dvd (by omega)
  have he := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<p*d)) hc
  have h₂ := Nat.le_trans (f.chain h₁ ht ho hl) (Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.pow_pos hb) hj) (Nat.le_trans hf (Nat.mul_le_mul_left _ hm)))
  rw [←Nat.mul_assoc b c,←Nat.mul_assoc] at h₂
  have h₃ : halfQ (p*d)≤B :=
    Nat.le_trans (Nat.le_self_pow (by omega : m+1≠0) _)
      (Nat.le_of_mul_le_mul_right h₂ (fee_pos (by omega) f.pos hl))
  unfold halfQ at h₃
  apply Nat.lt_of_not_ge
  intro h
  exact hu n ((p*d+1)/2) (p*d) f.before (by omega) (by omega) (by omega) hn (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.SinglePure.chain
#print axioms A211384Rounding.AboveTwo.pure_head
