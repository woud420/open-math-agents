import A211384Track22Supports

/-!
# Many distinct factors force a large tripling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat} {D : Nat}

/-- Each extra prime gives two powers of D as soon as the multiplier
available at the smaller cofactor is at least D squared. -/
theorem LowThree.many (h : LowThree n b d) (hs : Supports x d l)
    (ho : l.Pairwise (· < ·)) (ht : 5≤t) (hp : 0<D)
    (hg : ∀ e, t≤e → b^5*(D*D)+b<Q 3 e)
    (hl : t+k≤l.length) : b*D^(2*k)<Q 3 d := by
  induction k generalizing d l with
  | zero =>
    have := hs.length ho h.pos
    have := hg d (by omega)
    rw [Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    omega
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons v l =>
      obtain ⟨r,e,hr,hn,he,hv,_,hu⟩ := hs.peel ho h.pos
      subst d
      rw [List.length_cons] at hl
      have he := h.part (Nat.dvd_mul_left e r)
      have hh := ih he hu (List.pairwise_cons.mp ho).2 (by omega)
      have := hu.length (List.pairwise_cons.mp ho).2 hv
      have hx := hg e (by omega)
      have ha := h.step hr hn (by omega)
      have hm : b^5*(D*D*Q 3 e)<b^5*Q 3 (r*e) := by
        rw [←Nat.mul_assoc]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega)
          (q_pos (by decide) hv)) ha
      rw [Nat.mul_succ,Nat.pow_add,Nat.pow_two,←Nat.mul_assoc,Nat.mul_comm _ (D*D)]
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hh (Nat.mul_pos hp hp))
        (Nat.lt_of_mul_lt_mul_left hm)

theorem AboveTwo.count_deletions (hg : AboveTwo) (b D : Nat) (hp : 0<D) :
    ∃ w, ∀ n x d l, LowThree n b x → Links x D → (d::l).Pairwise (· < ·) →
      (∀ y∈d::l, Removed x y) → Q 3 x≤b*fee (d::l) → l.length+1≤w := by
  obtain ⟨t,ht⟩ := hg.quotients (by decide : 3≤3) (b^5*(D*D)+b)
  refine ⟨2*(t+6),?_⟩
  intro n x d l h hc ho hl hm
  have hh := head_cost hc h.pos ho hl hm
  have hs := supports_tail h.pos ho hl
  have hd := h.part (hl d (.head _)).dvd
  let k := l.length/2+1
  apply Nat.le_of_not_lt
  intro he
  have hv := hd.many hs (List.pairwise_cons.mp ho).2 (by omega : 5≤t+5) hp
    (fun e h => ht e (by omega)) (by unfold k;omega : t+5+k≤l.length)
  exact Nat.not_lt_of_le (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hp (by unfold k;omega)))) hv

end A211384Rounding
#print axioms A211384Rounding.LowThree.many
#print axioms A211384Rounding.AboveTwo.count_deletions
