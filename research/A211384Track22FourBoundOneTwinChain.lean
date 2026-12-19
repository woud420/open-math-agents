import A211384Track22FourBoundOneTwinRate

/-!
# Summing charges from all nonmaximal deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleTwin.chain (f : SingleTwin n b p A t) (g : TwinRate p k)
    (ht : t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (hc : l=[] → (p*d)%3=1)
    (hs : B*Q p d≤b^(2*(k+1))*halfQ (p*d)^(2*(k+1))) :
    B*fee p (d::l)≤(b^(4*(k+1)+1))^(l.length+1)*Q p A := by
  induction l generalizing d B with
  | nil =>
    have hd := hl d (.head _)
    rw [fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    apply Nat.le_trans hs
    apply Nat.le_trans (Nat.mul_le_mul_left _ (f.flex_last g hd ht (hc rfl)))
    rw [←Nat.mul_assoc,←Nat.pow_add,show 2*(k+1)+(2*(k+1)+1)=4*(k+1)+1 by omega]
    exact Nat.le_refl _
  | cons y l ih =>
    obtain ⟨hd,hy⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    have hv := ha y (.head _)
    obtain ⟨he,hf⟩ := f.step hd (hy _ (.head _)) hv ht
    have hh := ih (by omega) hr hy (fun _=>hf) (f.price g (hy _ (.head _)) (by omega) hf)
    have hb := Nat.lt_of_lt_of_le (q_pos (by decide)
      (Nat.lt_trans Nat.zero_lt_one f.low.1)) f.low.2.2
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(4*(k+1)+1)),
      Nat.mul_assoc (b^(4*(k+1)+1))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hs)
    rw [Nat.pow_mul (halfQ (p*d))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left he (k+1))))
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) hh

theorem AboveTwo.twin_head (hg : AboveTwo) (g : TwinRate p k) (b c : Nat) :
    ∃ u, ∀ n A t d l, SingleTwin n b p A t → t≤d → (d::l).Pairwise (· < ·) →
      (∀ i∈d::l, Removed p A i) → Q p A≤c*fee p (d::l) → d<u := by
  obtain ⟨i,hi⟩ := hg.mixed_length b
  let B := (b^(4*(k+1)+1))^i*c
  obtain ⟨u,hu⟩ := hg.triples.isolated (B+b)
  by_cases h₀ : IsPrime p ∧ 17≤p
  · obtain ⟨j,hq⟩ := hg.quotients (by omega : 3≤p) (b^(5*p+7)*c)
    refine ⟨2*u+j,?_⟩
    intro n A t d l f ht ho hl hm
    have hr := f.large
    have hd := hl d (.head _)
    have hh := f.lo
    have hj := hi n p A f.toOddBand _ ho hl
    rw [List.length_cons] at hj
    obtain ⟨_,hc,hn⟩ := f.part_pair hd.dvd (by omega)
    have he := Nat.le_mul_of_pos_left d (by omega : 0<p)
    have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<p*d)) hc
    by_cases hs : l=[]
    · obtain ⟨a,v,hv⟩ := off_five_plan h₀.1 h₀.2
      have hh := f.link hv hd (.inr rfl) (hd.lt f.pos) (by omega) (by
        intro hh
        have := hh.1
        have := f.top hd (by omega)
        omega)
      rw [hs,fee_cons,fee_nil,Nat.mul_one] at hm
      have := Nat.le_trans hh (Nat.mul_le_mul_left _ hm)
      rw [Nat.pow_two,←Nat.mul_assoc] at this
      have ht' := Nat.le_of_mul_le_mul_right this (q_pos (by omega) (by omega))
      exact Nat.lt_of_not_ge fun h=>Nat.not_le_of_lt (hq d (by omega)) ht'
    have h₂ := Nat.le_trans (f.chain g ht ho hl (fun h=>(hs h).elim) (f.head g hd ht))
      (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos hb) hj) hm)
    rw [←Nat.mul_assoc] at h₂
    have h₃ : halfQ (p*d)≤B :=
      Nat.le_of_mul_le_mul_right h₂ (fee_pos (by omega) f.pos hl)
    unfold halfQ at h₃
    apply Nat.lt_of_not_ge
    intro h
    exact hu n ((p*d+1)/2) (p*d) f.before (by omega) (by omega) (by omega) hn (by omega) (by omega)
  exact ⟨0,fun _ _ _ _ _ f=>(h₀ ⟨f.prime,f.lo⟩).elim⟩

end A211384Rounding
#print axioms A211384Rounding.SingleTwin.chain
#print axioms A211384Rounding.AboveTwo.twin_head
