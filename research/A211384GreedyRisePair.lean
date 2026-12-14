import A211384GreedyStride

/-!
# A two-level descent using actual increases over preceding multiples
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem rise_pair {k q x b : ℕ} (hk : 2≤k) (hq : 2≤q) (hx : 1<x)
    (hu : Bad (k*(q*x))) (hb : b∣a (k*(q*x)-1))
    (hc : b∣a ((k-1)*(q*x))) (he : b∣a (q*x-1)) :
    (a (q*x)=a (q*x-1)+1 ∧ rise k (q*x)=1) ∨
      b+1+(x-1)*rise k (q*x)≤rise q x*a x*rise k (q*x) := by
  have h₀ : 1<q*x := by nlinarith
  have h₁ := rise_residue hk h₀ hu hb hc he
  have h₂ := (rise_facts hk h₀).1
  have h₃ := (rise_facts hq hx).2.2
  have h₄ := increasing (show q*x-1<q*x by omega)
  have h₅ := Nat.mul_pos (Nat.sub_pos_of_lt h₄) h₂
  rcases (show 1≤(a (q*x)-a (q*x-1))*rise k (q*x) from h₅).eq_or_lt with h|h
  · have h₆ := Nat.eq_one_of_dvd_one (show a (q*x)-a (q*x-1)∣1 from ⟨_,h⟩)
    rw [h₆,one_mul] at h
    exact .inl ⟨by omega,h.symm⟩
  have h₆ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₁.symm)
  have h₇ := Nat.mul_le_mul_right (rise k (q*x)) h₃
  rw [add_mul] at h₇
  right
  omega

theorem rise_descent {k q x b : ℕ} (hk : 2≤k) (hq : 2≤q) (hx : 1<x)
    (hl : 26≤q*x) (hu : Bad (k*(q*x))) (hb : b∣a (k*(q*x)-1))
    (hc : b∣a ((k-1)*(q*x))) (he : b∣a (q*x-1))
    (hs : (rise q x*a x-(x-1))*rise k (q*x)≤b) :
    Bad (q*x) ∧ Earlier (k*(q*x)) := by
  have h₀ := rise_pair hk hq hx hu hb hc he
  rw [Nat.sub_mul] at hs
  have h₁ := (h₀.resolve_right (by omega)).1
  have h₂ : q<q*x := by nlinarith
  have h₃ : ¬(q*x).Prime :=
    fun he => ((Nat.dvd_prime he).mp (dvd_mul_right q x)).elim (by omega) (by omega)
  have h₄ : Bad (q*x) := ⟨by omega,h₃,by omega,by omega,h₁⟩
  exact ⟨h₄,q*x,by nlinarith,h₄⟩

#print axioms rise_pair
#print axioms rise_descent
end A211384Greedy
