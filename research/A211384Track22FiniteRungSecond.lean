import A211384Track22FiniteRungSplit
import A211384Track22OriginRungStrict
import A211384Track22FiniteSpanGroupOddBase

/-!
# Clusters beyond the least prime cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_second (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hr : TieLeast r (r*x)) (hp : 3≤p) (hq : 3≤q) (hl : p<r)
    (ht : ∀ s, Factor x s → r<s → p*q<s)
    (hm : 9*multiplier (p*q*(r*x))^3≤a (Nat.sqrt (r*x))^3) :
    ScaleCluster r x r 4 := by
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hw := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  exact hr.rung_split (k:=3) hw.2.1 hx (Nat.mul_pos (by omega) (by omega)) ht
    (fun l h₁=>(RungCover.build hr.1 l h₁).pair h.pair.left h.pair.right ha hb hc)
    (h.rung_split_strict hz hs hf hh hr.1.large hp hq hl) hm

theorem Peak.rung_side (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hr : TieLeast r (r*x)) (he : p≠2 ∨ 2<r) (ht : ∀ s, Factor x s → r<s → p<s)
    (hm : 3*multiplier (p*q*(r*x))≤a (Nat.sqrt (r*x))) :
    ScaleCluster r x r 2 := by
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hw := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hp := h.pair.left.large
  have hs' : p≠2 ∨ ¬2∣r := by
    exact he.imp_right (odd_prime_not_even hr.1)
  have hd := h.before.scale h.pair.left (small_four_not_prime hr.1 hx hw.2.1).1
    (by have := hr.1.large;omega : 0<r) hs'
    (by
      rw [Nat.mul_assoc p q]
      exact Nat.mul_lt_mul_of_pos_left (lt_index h.pair.right.large (by omega)) (by omega))
  have hv := Nat.mul_le_mul hd (term_mono (show x≤r*x-1 by have := lt_index hr.1.large hx;omega))
  rw [quot] at hv
  refine hr.rung_split (k:=1) (c:=3*multiplier (p*q*(r*x))) hw.2.1 hx (by omega : 0<p) ht
    (fun l h₁=>by rw [←hb];exact (RungCover.build hr.1 l h₁).one h.pair.left ha hb) ?_
    (by rwa [Nat.pow_one])
  rw [←hb,←quot p (r*x)]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hv)
  have hu := Nat.mul_lt_mul_of_pos_left (h.rung_grow hz hs hf hh)
    (q_pos (by omega : 0<p) (by omega : 0<r*x))
  rw [Nat.pow_succ _ 2, Nat.mul_left_comm (Q ..), Nat.mul_left_comm (Q ..) (3*_)] at hu
  exact hu

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_second
#print axioms A211384Rounding.Peak.rung_side
