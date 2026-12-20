import A211384Track22FiniteTieSliceNewLoss

/-!
# At least two incomparable earlier large steps with independent index restrictions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TiePriorSteps (x q b : Nat) := ∃ (l : List Nat) (f : Nat → Nat),
    TieCluster x l ∧
    (∀ d∈l, Removed 2 x d ∧ x≤d^3 ∧ f d∣d ∧ 1<f d ∧ 2*f d<x ∧
      b*a (2*f d)≤(b+1)*a (2*f d-1) ∧ b<tieNew 2 q x (f d) ∧
      tieNew 2 q x (f d)∣multiplier (2*f d) ∧ tieNew 2 q x (f d)∣tieCost 2 q x d ∧
      tieNew 2 q x (f d)∣residual (Q q x) (Q q (2*f d))) ∧
    ∀ d∈l, ∀ j∈l, j≠d → ¬f d∣j ∧ ¬f d∣f j ∧
      ∀ k, (x/j)^k∣x → (x/j)^k∣f d

theorem tie_prior_steps (b : Nat) (hb : 3≤b) :
    ∃ w, ∀ n x q, Prior n → w≤x → x≤n → 1<q → ¬IsPrime x →
      a (2*x)=modulus (2*x) → a (x-1)<3*(slots 2 q x+1) → TiePriorSteps x q b := by
  let k := (Nat.factorial b).log2+1
  obtain ⟨w,hw⟩ := tie_scale_uniform (k+1+(k+1))
  refine ⟨w+Nat.factorial b+1,?_⟩
  intro n x q h hx hn hq hc hm hu
  have hx' : 0<x := by omega
  have hv := tie_share_slots (by decide : 1<2) hq hx'
  obtain ⟨m,hh⟩ := tie_new_minimal_exists hx' 2 q (Nat.factorial b)
  have ha := hh.cluster h (hw _ _ h (by omega) hn) hq hc hm
    (Nat.factorial_pos _) (by omega) (Nat.le_of_lt Nat.lt_log2_self) (by omega)
  let l := tieBigCost x (k+1) (Q 2) m
  have hl : ∀ d∈l, d∈m ∧ x≤d^3 := by
    intro d hd
    obtain ⟨hd,he⟩ := List.mem_filter.mp hd
    exact ⟨hd,(of_decide_eq_true he).2⟩
  classical
  let f := fun d=>if hd : d∈m then Classical.choose (hh.unique hd) else 1
  have hf : ∀ d∈l, TieNewActive 2 q x (Nat.factorial b) (f d) ∧ f d∣d ∧
      ∀ j∈l, j≠d → ¬f d∣j := by
    intro d hd
    have hd' := (hl d hd).1
    rw [show f d=Classical.choose (hh.unique hd') from dif_pos hd']
    obtain ⟨h₁,h₂,h₃⟩ := Classical.choose_spec (hh.unique hd')
    exact ⟨h₁,h₂,fun j hj=>h₃ j (hl j hj).1⟩
  refine ⟨l,f,ha,?_,?_⟩
  · intro d hd
    obtain ⟨ht,hf',_⟩ := hf d hd
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₆⟩ := ht.loss hb hq hx'
    have hv := hh.deleted d (hl d hd).1
    exact ⟨hv,(hl d hd).2,hf',h₁,h₂,h₃,h₄,h₅,ht.hit hx' hv hf' (by decide) hq,h₆⟩
  intro d hd j hj hn
  have ht := (hf d hd).2.2 j hj hn
  refine ⟨ht,fun he=>ht (Nat.dvd_trans he (hf j hj).2.1),?_⟩
  obtain ⟨s,hs,_,he⟩ := hh.deleted j (hl j hj).1
  rw [show x/j=s by rw [he,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*j))]]
  exact fun _ hu=>((hf d hd).1.active (by decide)).powers hs he ht hu

theorem tie_prior_descent (b : Nat) (hb : 3≤b) :
    ∃ w, ∀ q x, Peak 2 q x → w≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a (x-1)<3*(slots 2 q x+1) → ¬TiePriorSteps x q b →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := tie_prior_steps b hb
  refine ⟨w+26,?_⟩
  intro q x h hx hc hs hh he
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  exact h.test_descent (by omega) hc (fun hf=>he (hw _ _ _ h.before (by omega) hn
    hq (fun ht=>hc (prime_iff.mp ht)) (h.step_resets (by omega) (by omega) hs hf).2.1 hh))

end A211384Rounding
#print axioms A211384Rounding.tie_prior_steps
#print axioms A211384Rounding.tie_prior_descent
