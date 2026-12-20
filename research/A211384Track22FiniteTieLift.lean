import A211384Track22FiniteTieCutPeak
import A211384Track22FiniteSpanRise

/-!
# All fixed exponential costs in the number of deletions are subpolynomial
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_list_exponential (hx : 0<x) (ho : l.Pairwise (· > ·))
    (hl : ∀ d∈l, Removed 2 x d) (hm : ∀ d∈l, r≤x/d) (hc : 0<c) :
    c^l.length≤c^(c-r)*tiePrimes x l := by
  induction l generalizing r with
  | nil =>
    rw [List.length_nil,Nat.pow_zero,show tiePrimes x []=1 from rfl,Nat.mul_one]
    exact Nat.pow_pos hc
  | cons d l ih =>
    obtain ⟨h₀,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp hl
    have hr := hm d (.head _)
    obtain ⟨s,hs,_,he⟩ := hd
    have hu : x/d=s := by rw [he,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*d))]
    have h₁ : ∀ j∈l, r+1≤x/j := by
      intro j hj
      obtain ⟨t,ht,_,hv⟩ := hl _ hj
      have hh := span_remove_lt hx he hv (h₀ _ hj)
      rw [hv,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<t*j))]
      omega
    have h₂ : c*c^(c-(r+1))≤c^(c-r)*(x/d) := by
      by_cases hv : r<c
      · have hp : 0<x/d := by have := hs.large;omega
        rw [←Nat.pow_succ',show (c-(r+1)).succ=c-r by omega]
        exact Nat.le_mul_of_pos_right _ hp
      rw [show c-(r+1)=0 by omega,show c-r=0 by omega,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
      omega
    rw [List.length_cons,Nat.pow_succ',show tiePrimes x (d::l)=x/d*tiePrimes x l by
      simp [tiePrimes]]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (ih ho hl h₁))
    rw [←Nat.mul_assoc,←Nat.mul_assoc (c^(c-r))]
    exact Nat.mul_le_mul_right _ h₂

theorem tie_exponent_uniform (b e : Nat) (hb : 0<b) :
    ∃ w, ∀ x (l : List Nat), w≤x → l.Pairwise (· > ·) →
      (∀ d∈l, Removed 2 x d) → (b^l.length)^e≤x := by
  let c := (b^e)^2
  refine ⟨c^c+1,?_⟩
  intro x l hx ho hl
  have ht := tie_list_exponential (by omega : 0<x) ho hl
    (fun _ _=>Nat.zero_le _) (show 0<c by exact Nat.pow_pos (Nat.pow_pos hb))
  rw [Nat.sub_zero] at ht
  have hh := Nat.le_trans ht (Nat.mul_le_mul (by omega : c^c≤x)
    (tie_primes_bound (by omega) ho hl))
  apply Nat.le_of_not_lt
  intro hn
  have hv := Nat.pow_lt_pow_left hn (by decide : 2≠0)
  unfold c at hh
  rw [←Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul,←Nat.pow_mul b e l.length,Nat.mul_comm e,Nat.pow_mul] at hh
  rw [Nat.pow_two x] at hv
  exact Nat.not_lt_of_ge hh hv

end A211384Rounding
#print axioms A211384Rounding.tie_list_exponential
#print axioms A211384Rounding.tie_exponent_uniform
