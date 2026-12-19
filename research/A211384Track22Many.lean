import A211384Track22Supports

/-!
# Bounding the number of factors from the square inequalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat} {D : Nat}

/-- A bound for every pair at x and every deletion at a divisor. -/
structure DeletionBounds (p x D : Nat) : Prop where
  pos : 0<x
  links : Links p x D
  step : ∀ r e, IsPrime r → r≠p → r*e∣x → Q p e*Q p e≤D*Q p (r*e)

/-- Each extra prime gives two powers of D as soon as the multiplier
available at the smaller cofactor is at least D squared. -/
theorem DeletionBounds.many (h : DeletionBounds p x D) (hq : 0<p)
    (hd : d∣x) (hs : Supports p x d l)
    (ho : l.Pairwise (· < ·)) (hp : 0<D)
    (hg : ∀ e, t≤e → D*(D*D)+b<Q p e)
    (hl : t+k≤l.length) : b*D^(2*k)<Q p d := by
  have hdpos := Nat.pos_of_dvd_of_pos hd h.pos
  induction k generalizing d l with
  | zero =>
    have := hs.length ho hdpos
    have := hg d (by omega)
    rw [Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    omega
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons v l =>
      obtain ⟨r,e,hr,hn,he,hv,_,hu⟩ := hs.peel ho hdpos
      subst d
      rw [List.length_cons] at hl
      have he := Nat.dvd_trans (Nat.dvd_mul_left e r) hd
      have hh := ih he hu (List.pairwise_cons.mp ho).2 (by omega) hv
      have := hu.length (List.pairwise_cons.mp ho).2 hv
      have hx := hg e (by omega)
      have ha := h.step r e hr hn hd
      have hm : D*(D*D*Q p e)<D*Q p (r*e) := by
        rw [←Nat.mul_assoc]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega)
          (q_pos hq hv)) ha
      rw [Nat.mul_succ,Nat.pow_add,Nat.pow_two,←Nat.mul_assoc,Nat.mul_comm _ (D*D)]
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hh (Nat.mul_pos hp hp))
        (Nat.lt_of_mul_lt_mul_left hm)

theorem AboveTwo.count_deletions (hg : AboveTwo) (hq : 3≤p) (b D : Nat) (hp : 0<D) :
    ∃ w, ∀ x d l, DeletionBounds p x D → (d::l).Pairwise (· < ·) →
      (∀ y∈d::l, Removed p x y) → Q p x≤b*fee p (d::l) → l.length+1≤w := by
  obtain ⟨t,ht⟩ := hg.quotients hq (D*(D*D)+b)
  refine ⟨2*(t+6),?_⟩
  intro x d l h ho hl hm
  have hh := head_cost (by omega) h.links h.pos ho hl hm
  have hs := supports_tail h.pos ho hl
  have hd := (hl d (.head _)).dvd
  let k := l.length/2+1
  apply Nat.le_of_not_lt
  intro he
  have hv := h.many (by omega) hd hs (List.pairwise_cons.mp ho).2 hp
    (fun e h => ht e (by omega)) (by unfold k;omega : t+5+k≤l.length)
  exact Nat.not_lt_of_le (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hp (by unfold k;omega)))) hv

end A211384Rounding
#print axioms A211384Rounding.DeletionBounds.many
#print axioms A211384Rounding.AboveTwo.count_deletions
