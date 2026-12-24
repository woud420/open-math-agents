import A211384Track22RecoverJumpQuiet

/-!
# Removing all prime powers and all products without a rise from the actual jumps
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def Remains (i : ℕ) : Prop := ¬PurePower i ∧ ¬QuietProduct i

noncomputable def restSum (z t : ℕ) := by
  classical
  exact ∑ i ∈ (Ioc z t).filter Remains, badJump 2 i

theorem FirstTie.jump_rest (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 8838*8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (ht : 2*((2*z+2)/3) ≤ t) (hl : 2*t ≤ 3*z) :
    a t < 9*restSum z t := by
  classical
  have hn := h.binary.1
  have ha := h.fast_core hp (by omega) hu hd rfl ht hl
  have hh := jump_cost (by omega : 0 < z) (by decide : 0 < 2) (by omega : z ≤ t)
  have he := (term_mono hl).trans_lt (h.slow_middle hp (by omega) hu hd)
  have hx := hh.trans (Nat.mul_le_mul_right _ he.le)
  rw [Nat.mul_comm 2 (a (2*z)),Nat.mul_assoc] at hx
  have ht' := Nat.le_of_mul_le_mul_left hx (positive (by omega))
  let S := (Ioc z t).filter (fun i => ¬Remains i)
  have hv := h.jump_pure (T:=S.filter PurePower) 2 (by omega : 8838 ≤ z)
    (by omega : t < n) (by omega) (by omega) (by
      intro i hi
      obtain ⟨ha',hb⟩ := mem_filter.mp hi
      obtain ⟨hx',hy⟩ := mem_Ioc.mp (mem_filter.mp ha').1
      exact ⟨hx',hy,hb⟩)
  have hw := h.jump_quiet (T:=S.filter (fun i => ¬PurePower i)) 2 hz
    (by omega : t < n) (by omega) (by
      intro i hi
      obtain ⟨ha',hb⟩ := mem_filter.mp hi
      obtain ⟨hm,hs⟩ := mem_filter.mp ha'
      obtain ⟨hx',hy⟩ := mem_Ioc.mp hm
      exact ⟨hx',hy,by by_contra hg;exact hs ⟨hb,hg⟩⟩)
  have hf : (∑ i ∈ S.filter PurePower, badJump 2 i) +
      (∑ i ∈ S.filter (fun i => ¬ PurePower i), badJump 2 i) = ∑ i ∈ S, badJump 2 i :=
    sum_filter_add_sum_filter_not S PurePower (badJump 2)
  have hg : restSum z t + (∑ i ∈ S, badJump 2 i) = ∑ i ∈ Ioc z t, badJump 2 i :=
    sum_filter_add_sum_filter_not (Ioc z t) Remains (badJump 2)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.jump_rest
