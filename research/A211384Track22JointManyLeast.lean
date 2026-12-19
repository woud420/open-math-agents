import A211384Track22JointManyFilter
import A211384Track22MixedLength
import A211384Track22LayoutComplete

/-!
# An absolute bound on the least prime at any sufficiently large reset with spaced deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.many_layout_least (hg : AboveTwo) (b c v : Nat) :
    ∃ w, ∀ n p A, OddBand n b (p*A) → IsPrime p → (∀ q, Factor (p*A) q → p≤q) →
      a (p*A)≤c*modulus (p*A) → w≤p*A →
      (∀ l : List Nat, l.Pairwise (· < ·) →
        (∀ d, d∈l ↔ Removed p A d ∧ v≤d) → ∀ C, b≤C → ∃ m, ManyLayout C p A l.reverse m) →
      p.log2<100000000000 := by
  obtain ⟨t,ht⟩ := hg.large_no_reset b c
  obtain ⟨k,hk⟩ := hg.mixed_length b
  let B := a (t*v)+1
  let C := b+c*B^k+1
  obtain ⟨w,hw⟩ := hg.triples.high (C^(100000000*2^(k+30)))
  refine ⟨t*(w+2)+1,?_⟩
  intro n p A h hp hlo hm hA hd
  have h₀ := hp.large
  have h₁ : p≤t := by
    apply Nat.le_of_not_gt
    intro he
    exact Nat.not_lt_of_ge hm (ht _ _ h (fun q hq=>Nat.le_trans (Nat.le_of_lt he) (hlo q hq)))
  have h₂ := Nat.mul_le_mul_right A h₁
  have h₃ : w+2<A := Nat.lt_of_mul_lt_mul_left (by omega : t*(w+2)<t*A)
  obtain ⟨d,hd'⟩ := high_exists (by omega : 1<A)
  obtain ⟨l,ho,hl⟩ := removals (p:=p) (by omega : 0<A)
  have h₄ := hk n p A h _ ho (fun i hi=>(hl _).mp hi)
  let s := l.filter (fun i=>decide (v≤i))
  have h₅ : ∀ i, i∈s ↔ Removed p A i ∧ v≤i := by
    intro i
    simp only [s,List.mem_filter,decide_eq_true_eq,hl]
  have h₆ : s.reverse.length≤k := by
    rw [List.length_reverse]
    exact Nat.le_trans (List.length_filter_le ..) h₄
  have h₇ := hd s (ho.filter _) h₅
  have h₈ := many_filter_head hp h₁ (by omega) hl hm h₄ (by unfold B;omega : 0<B)
    (by unfold B;omega : a (t*v)≤B)
  have h₉ : 0<C := by unfold C;omega
  have h₁₀ : Q p A≤C*fee p s.reverse :=
    Nat.le_trans h₈ (Nat.mul_le_mul_right _ (by unfold C;omega))
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨m,hl'⟩ := h₇ C (by unfold C;omega)
  have hf := hl'.fee_bound
    h.before h.low.2.1 hd' hx h₉ h₁₀
  exact Nat.not_lt_of_ge (Nat.le_trans hf (Nat.pow_le_pow_right h₉
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_of_le (by decide) (by omega)))))
    (hw _ _ (by omega) hd')

theorem AboveTwo.many_least (hg : AboveTwo) (b c v : Nat) :
    ∃ w, ∀ n p A, OddBand n b (p*A) → IsPrime p → (∀ q, Factor (p*A) q → p≤q) →
      a (p*A)≤c*modulus (p*A) → w≤p*A →
      (∀ l : List Nat, l.Pairwise (· < ·) →
        (∀ d, d∈l ↔ Removed p A d ∧ v≤d) → ManyData b p A l.reverse) →
      p.log2<100000000000 := by
  obtain ⟨w,hw⟩ := hg.many_layout_least b c v
  refine ⟨w,?_⟩
  intro n p A h hp hlo hm hA hd
  exact hw n p A h hp hlo hm hA (fun l ho hl C hc => ⟨p,((hd l ho hl).raise hc).layout⟩)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.many_layout_least
#print axioms A211384Rounding.AboveTwo.many_least
