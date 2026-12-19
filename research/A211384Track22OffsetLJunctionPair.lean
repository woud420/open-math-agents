import A211384Track22OffsetLJunctionTail
import A211384Track22FourBoundOneJunction

/-!
# Combined cost across the short pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


structure JunctionRate (p k j m : Nat) extends SoloRate p k j m where
  width : 2*(j+1)+(k+1)≤2*m ∨ (((109≤p ∧ p≤127) ∨ (973≤p ∧ p≤1023)) ∧
    k+1=(if p≤127 then 3 else 5) ∧ m=p.log2)

theorem JunctionRate.room (g : JunctionRate p k j m) : j+2≤2*(k+1) ∧ j+1≤m ∧ k+1≤m := by
  have := g.pay
  have := g.smallGap
  omega

theorem OffJunction.pair (f : OffJunction n b p A t) (g : JunctionRate p k j m)
    (hd : Removed p A d) (hy : Removed p A y) (ht : t≤d) (hl : d<y) (hv : y≤6*d) :
    thirdQ (p*d)^(k+1)*(Q p d*Q p y)≤b^(10*m)*halfQ (p*y)^(2*m) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  have h₃ := Nat.mul_le_mul_left p (f.separate hd hy hl).1
  rw [Nat.mul_add,Nat.mul_left_comm] at h₃
  have h₄ := Nat.le_mul_of_pos_left 100 (by omega : 0<p)
  have h₅ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  obtain ⟨hc,hf,_⟩ := f.part_pair hd.dvd (by omega)
  obtain ⟨hg,hh,hn⟩ := f.part_pair hy.dvd (by omega)
  have hm : 0<halfQ (p*y) := q_pos (by decide) (by omega)
  have h₆ := Nat.pow_le_pow_left
    (f.before.off_junction_push (by omega : 100≤p*d) (by omega) hn hh) (k+1)
  rw [Nat.mul_pow] at h₆
  have H : Q p d*Q p y≤b^(8*m)*halfQ (p*y)^(2*m-(k+1)) := by
    rcases g.width with he|⟨he,he',rfl⟩
    · have h₇ := Nat.pow_le_pow_left (f.back hd hy hl ht) (j+1)
      rw [Nat.mul_pow] at h₇
      have h₈ := Nat.le_trans (f.bill g.toSoloRate hd ht).1 (Nat.mul_le_mul_left _ h₇)
      have h₉ := Nat.mul_le_mul h₈ (f.bill g.toSoloRate hy (by omega)).1
      rw [←Nat.mul_assoc (b^(2*m)) (b^(j+1)),Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at h₉
      exact Nat.le_trans h₉ (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega))
        (Nat.pow_le_pow_right hm (by omega)))
    rw [he']
    exact f.before.junction_exception f.prime f.res he (by omega) (f.separate hd hy hl).1 hv
      hn hc hf hg hh
  apply Nat.le_trans (Nat.mul_le_mul h₆ H)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega))
    (Nat.pow_le_pow_right hm (by omega))

end A211384Rounding
#print axioms A211384Rounding.JunctionRate.room
#print axioms A211384Rounding.OffJunction.pair
