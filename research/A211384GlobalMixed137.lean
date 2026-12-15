import A211384GlobalDown137

/-!
# A mixed survivor has neither neighbour divisible by 137
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem mixed_period :
    ([59,73,109,127].all fun p =>
      (cof131 p).all fun c =>
        c==1 || (p^136%137==1 && (List.range 136).all fun k =>
          (c*p^k)%137 != 1 && (c*p^k)%137 != 136))=true := by decide +kernel

theorem mixed137 {e k c p : ℕ} (hp : p∈[59,73,109,127]) (hb : c∈cof131 p)
    (hne : c≠1) (hs : Smooth 137 e) (hi : c*p^k+1=e ∨ e+1=c*p^k) : Smooth 131 e := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp mixed_period p hp) c hb
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne] at h
  obtain ⟨h₀,hh⟩ := h.resolve_left hne
  have h₁ : p^136≡1 [MOD 137] := h₀
  have h₂ := ((h₁.pow (k/136)).mul_left (p^(k%136))).mul_left c
  rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h₂
  have h₃ := hh (k%136) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change c*p^k%137=c*p^(k%136)%137 at h₂
  rw [←h₂] at h₃
  intro q hq hd
  have hl := hs q hq hd
  have he : q≤131 ∨ q=137 := by
    have h₄ : ∀ i : Fin 138, i.val.Prime → i.val≤131 ∨ i.val=137 := by decide +kernel
    exact h₄ ⟨q,by omega⟩ hq
  refine he.resolve_right ?_
  rintro rfl
  omega

#print axioms mixed137
end A211384GreedyTable.Fifth
