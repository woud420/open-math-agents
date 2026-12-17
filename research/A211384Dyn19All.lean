import A211384AP19Rise
import A211384Dyn19AllStrict

/-!
# Opposite-side quotient comparison at every bad index

The prime certificate gives the cofactor inequality independently of
any previous bad indices. Of the two orientations, only the forward
one admits equality, and then both gaps are one.
-/
namespace A211384Dyn19.Uniform
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Adjacent
set_option maxHeartbeats 4000000
variable {p q n k l U V : ℕ}
variable (h : A211384AP19.window 0 13000)
include h

theorem width : Width := @A211384AP19.rise h

theorem all_forward (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q) :
    V+(k-l)<U ∨ (U=V+1 ∧ k=l+1) :=
  strict_forward hp ho hp' hq' hu (width h) ha hb hn hn'

theorem all_reverse (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n)
    (ha : a (n-1)=a p*U) (hb : a n=a q*V) (hn : n-1=k*p) (hn' : n=l*q) :
    V+(k-l)<U :=
  strict_reverse hp ho hp' hq' hu (width h) ha hb hn hn'

theorem all_pairs (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n) (hn : (n=k*p ∧ n-1=l*q) ∨ (n-1=k*p ∧ n=l*q)) :
    mult l q+(k-l)< mult k p ∨ (mult k p=mult l q+1 ∧ k=l+1 ∧ n=k*p) := by
  have ha := mult_eq k p
  have hb := mult_eq l q
  rw [mul_comm (mult k p)] at ha
  rw [mul_comm (mult l q)] at hb
  rcases hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rcases all_forward h hp ho hp' hq' hu ((congrArg a h₁).trans ha)
      ((congrArg a h₂).trans hb) h₁ h₂ with a|⟨b,c⟩
    · exact .inl a
    exact .inr ⟨b,c,h₁⟩
  exact .inl (all_reverse h hp ho hp' hq' hu ((congrArg a h₁).trans ha)
    ((congrArg a h₂).trans hb) h₁ h₂)

end A211384Dyn19.Uniform
#print axioms A211384Dyn19.Uniform.all_forward
#print axioms A211384Dyn19.Uniform.all_reverse
#print axioms A211384Dyn19.Uniform.all_pairs
