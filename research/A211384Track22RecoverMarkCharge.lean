import A211384Track22RecoverMarkCap

/-!
# Disjoint scaled steps pay for every rise interrupting a transfer
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem mark_charge (hk : 0 < k) (hx : 0 < x) (hy : x < y)
    (hg : Q k x < Q k y) (hb : Q k y ≤ r) :
    2*a (k*x)^r ≤ a (k*y)^r := by
  have hr := (q_pos hk (by omega : 0 < y)).trans_le hb
  have hu := Nat.mul_le_mul_left r (show Q k x+1 ≤ Q k y by omega)
  rw [Nat.mul_add,Nat.mul_one] at hu
  have he : (r+1)*Q k x ≤ r*Q k y := by rw [Nat.add_mul,Nat.one_mul];omega
  have hh := Nat.mul_le_mul he (term_mono hy.le)
  rw [Nat.mul_assoc,Nat.mul_assoc,quot,quot] at hh
  exact step_power hr hh

def markExp (w r : ℕ) := r*Nat.log 2 (a w)+r

theorem mark_rises {S : Finset ℕ} {f g : ℕ → ℕ} (hk : 0 < k)
    (hs : ∀ i ∈ S, 0 < f i ∧ f i < g i ∧ k*g i ≤ w ∧ Q k (g i) ≤ r)
    (he : ∀ i ∈ S, ∀ j ∈ S, i<j → g i ≤ f j) :
    #(S.filter fun i => Q k (f i) < Q k (g i)) ≤ markExp w r := by
  apply dilation_count (f:=fun i => k*f i) (g:=fun i => k*g i)
  · intro i hi
    obtain ⟨hi',hh⟩ := mem_filter.mp hi
    obtain ⟨hp,hq,hb,hg⟩ := hs i hi'
    exact ⟨Nat.mul_pos hk hp,hb,mark_charge hk hp hq hh hg⟩
  intro i hi j hj hh
  exact Nat.mul_le_mul_left k (he i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hh)

theorem mark_four (hp : 2 ≤ p) (hu : Q 4 (p-1) < Q 4 p) :
    Q 2 (p-1) < Q 2 p ∨ Q 2 (2*(p-1)) < Q 2 (2*p) := by
  rw [show 4=2*2 by decide,q_mul (by decide : 0 < 2) (by omega),
    q_mul (by decide : 0 < 2) (by omega : 0 < p)] at hu
  by_contra! he
  exact hu.not_ge (Nat.mul_le_mul he.2 he.1)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mark_charge
#print axioms A211384Rounding.LastFall.mark_rises
#print axioms A211384Rounding.LastFall.mark_four
