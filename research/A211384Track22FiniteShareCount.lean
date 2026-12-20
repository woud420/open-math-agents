import A211384Track22FiniteShareUniform

/-!
# Counting prime factors left in the reduced denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_loss_div (hp : 1<p) (hq : 1<q) (hx : 0<x) :
    lossDiv p q x=residual (tieShare p q x) (multiplier (p*q*x)) := by
  rw [need_greedy (by omega) (by omega) hx,tie_share_formula hp hq hx,
    requirement,Nat.mul_comm (a x)]

def ShareCount (x d : Nat) :=
    ThreeDistinct d ∨ (15∣x ∧ ∃ r s, IsPrime r ∧ IsPrime s ∧ r≠s ∧ r∣d ∧ s∣d)

theorem ShareTrace.count (h : ShareTrace 2 q x b j) (hx : 0<x) :
    ShareCount x (residual (tieShare 2 q x) j) := by
  obtain ⟨l,f,t,ht,hh,hs⟩ := h
  have hv : ∀ i∈l, IsPrime (t i) ∧ t i∣residual (tieShare 2 q x) j :=
    fun i hi=>⟨(hh i hi).2.2.1,(hh i hi).2.2.2.2.1⟩
  have hn : ∀ i∈l, ∀ d∈l, i≠d → t i≠t d :=
    fun i hi d hd he=>(hs i hi d hd he).2.2.2.1
  rcases ht with ⟨i,hi,d,hd,h₁,h₂⟩|⟨i,hi,d,hd,u,hu,h₁,h₂,_⟩
  · have he : i≠d := by omega
    exact .inr ⟨by omega,t i,t d,(hv i hi).1,(hv d hd).1,hn i hi d hd he,
      (hv i hi).2,(hv d hd).2⟩
  exact .inl ⟨t i,t d,t u,(hv i hi).1,(hv d hd).1,(hv u hu).1,
    hn i hi d hd (by omega),hn i hi u hu (by omega),hn d hd u hu (by omega),
    (hv i hi).2,(hv d hd).2,(hv u hu).2⟩

end A211384Rounding
#print axioms A211384Rounding.share_loss_div
#print axioms A211384Rounding.ShareTrace.count
