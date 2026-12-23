import A211384Track22RecoverOptimalCancel

/-!
# Every maximizing twin contact forces a strict decrease at the central half
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.twin_fall (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hs : 2*s=x+1) :
    Q 2 (s+1) < Q 2 s := by
  have hz := h.after_two
  have hx := h.left
  obtain ⟨b,hb,hl,hg,ht⟩ := h.twin_place hp hq hs
  obtain ⟨hu,hh,hv⟩ := h.twin_order hp hq hs hb hl hg ht
  by_contra! he
  have hw := (h.twin_half hp hq hs he).2.2
  have hj := prime_step (prime_iff.mpr hq) (by omega)
  rw [show x+2-1=x+1 by omega] at hj
  rw [prime_step (prime_iff.mpr hp) (by omega),hj] at hv
  have ha := quot 2 s
  rw [hs] at ha
  exact split_impossible (q_pos (by decide : 0 < 2) (by omega : 0 < s)) (positive (by omega : 0 < s)) ha hh
    (strict_index hl) (term_mono (by omega)) hu hw hv

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_fall
