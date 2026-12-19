import A211384Track22MixedCross
import A211384Track22OffsetLMersenneLength

/-!
# The number of prime deletions is bounded in a low odd index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

theorem Supports.mixed_length (h : Supports p x d l) (ho : l.Pairwise (· < ·))
    (hd : 0<d) (hs : PrimesOver s 0) (he : s.prod=d) : l.length≤s.length := by
  induction l generalizing d s with
  | nil => exact Nat.zero_le _
  | cons t l ih =>
    obtain ⟨r,e,hr,_,h₁,h₂,h₃,h₄⟩ := h.peel ho hd
    obtain ⟨m,hm,ha,_⟩ := short_factorization h₂
    have hb : PrimesOver m 0 := fun i hi => ⟨hm i hi,Nat.zero_le _⟩
    have := hs.shorter hb (by rw [he,ha,h₁];exact Nat.dvd_mul_left ..) (by omega)
    have := ih h₄ (List.pairwise_cons.mp ho).2 h₂ hb ha
    rw [List.length_cons]
    omega

theorem AboveTwo.mixed_length (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n p x, OddBand n b (p*x) → ∀ l : List Nat, l.Pairwise (· < ·) →
      (∀ d∈l, Removed p x d) → l.length≤w := by
  obtain ⟨t,w,hw⟩ := hg.short_part b
  refine ⟨w+39,?_⟩
  intro n p x h l ho hl
  have hi := Nat.lt_trans Nat.zero_lt_one h.low.1
  obtain ⟨s,hs,he,hu⟩ := (hw _ _ h).bound hi
  have hv : PrimesOver s 0 := fun i hh => ⟨hs i hh,Nat.zero_le _⟩
  have hh : Supports p x (p*x) l := by
    intro d hd
    obtain ⟨r,hr,hn,hx⟩ := hl _ hd
    exact ⟨r,hr,hn,hx,Nat.dvd_mul_left_of_dvd (show r∣x from ⟨_,hx⟩) _⟩
  exact Nat.le_trans (hh.mixed_length ho hi hv he) hu

end A211384Rounding
#print axioms A211384Rounding.Supports.mixed_length
#print axioms A211384Rounding.AboveTwo.mixed_length
