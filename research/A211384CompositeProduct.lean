import A211384ABCSequence

/-!
# Products at composite unit steps

Suppose the step at n is a unit. If an odd prime p has p−1 dividing
n−1, then multiplication by p along the divisors of n multiplies the
term by at least a(p). This applies simultaneously, with multiplicity,
to every such prime. There is no restriction on the primes of a(n).
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC

set_option maxHeartbeats 1400000

variable {n x y p : ℕ}

theorem disjoint_terms (hu : a n = a (n-1)+1) (hx : x∣n) (hy : y∣n-1) :
    (a x).Coprime (a y) := by
  have h : (a n).Coprime (a (n-1)) := by
    rw [hu,Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  exact (h.of_dvd_left (term_dvd hx)).of_dvd_right (term_dvd hy)

theorem product_pair (hu : a n = a (n-1)+1) (hx : 0<x) (hd : x∣n)
    (hp : p.Prime) (hp₃ : 3≤p) (hs : p-1∣n-1) :
    ∃ u w : ℕ, 0<u ∧ 0<w ∧
      a (x*(p-1)) = a x*(a (p-1)*u) ∧ a (x*p) = a x*(a (p-1)*u+w) ∧
      (a p + (u-1)*a (p-1) + (w-1)) * a x = a (x*p) := by
  have hy : 0<p-1 := by omega
  have h₀ := disjoint_terms hu hd hs
  obtain ⟨u,h₁⟩ := h₀.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right x (p-1))) (term_dvd (dvd_mul_left (p-1) x))
  have hu₀ := Nat.pos_of_mul_pos_left (show 0<a x*a (p-1)*u by
    rw [←h₁];exact pos _ (Nat.mul_pos hx hy))
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left (show p-1<p by omega) hx)
  obtain ⟨w,h₃⟩ := Nat.dvd_sub (term_dvd (dvd_mul_right x p))
    (term_dvd (dvd_mul_right x (p-1)))
  have hw := Nat.pos_of_mul_pos_left (show 0<a x*w by omega)
  rw [mul_assoc] at h₁
  have h₄ : a (x*p)=a x*(a (p-1)*u+w) := by rw [mul_add,←h₁];omega
  refine ⟨u,w,hu₀,hw,h₁,h₄,?_⟩
  rw [h₄,OMA.A211384.prime_increment p hp₃ hp,mul_comm _ (a x)]
  congr 1
  have h₅ := congrArg (a (p-1)*·) (Nat.sub_add_cancel (show 1≤u by omega))
  rw [mul_add,mul_one] at h₅
  rw [mul_comm (u-1)];omega

theorem product_lower (hu : a n = a (n-1)+1) (hx : 0<x) (hd : x∣n)
    (hp : p.Prime) (hp₃ : 3≤p) (hs : p-1∣n-1) :
    a p*a x ≤ a (x*p) := by
  obtain ⟨u,w,_,_,_,_,h⟩ := product_pair hu hx hd hp hp₃ hs
  exact h ▸ Nat.mul_le_mul_right (a x) (show a p≤a p+(u-1)*a (p-1)+(w-1) by omega)

def Aligned (n p : ℕ) : Prop := p.Prime ∧ 3≤p ∧ p-1∣n-1

theorem product_list (hu : a n = a (n-1)+1) (hx : 0<x)
    (l : List ℕ) (hd : x*l.prod∣n) (hl : ∀ p∈l, Aligned n p) :
    a x*(l.map a).prod ≤ a (x*l.prod) := by
  induction l with
  | nil => simp
  | cons p t ih =>
    rw [List.prod_cons,mul_left_comm] at hd ⊢
    have h₀ : x*t.prod∣n := (dvd_mul_left ..).trans hd
    have h₁ := ih h₀ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have h₂ : 0<t.prod := List.prod_pos fun q hq => (hl _ (List.mem_cons_of_mem _ hq)).1.pos
    obtain ⟨hp,hp₃,hs⟩ := hl p List.mem_cons_self
    rw [List.map_cons,List.prod_cons,mul_left_comm (a x),mul_comm p]
    exact (Nat.mul_le_mul_left _ h₁).trans (product_lower hu (Nat.mul_pos hx h₂) h₀ hp hp₃ hs)

theorem all_aligned (hu : a n = a (n-1)+1) (hn : 0<n)
    (hl : ∀ p : ℕ, p.Prime → p∣n → 3≤p ∧ p-1∣n-1) :
    (n.primeFactorsList.map a).prod ≤ a n := by
  have h₀ := Nat.prod_primeFactorsList hn.ne'
  have h₁ := product_list (x:=1) hu (by decide) n.primeFactorsList
    (by rw [one_mul,h₀]) (fun p hp => by
      obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn.ne').mp hp
      exact ⟨hp,hl p hp hd⟩)
  rwa [show a 1=1 by decide,one_mul,one_mul,h₀] at h₁

theorem power_chain {k : ℕ} (hu : a n = a (n-1)+1)
    (hp : p.Prime) (hp₃ : 3≤p) (hs : p-1∣n-1)
    (hx : 0<x) (hd : x*p^k∣n) :
    a x*(a p)^k ≤ a (x*p^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←mul_assoc] at hd ⊢
    have h₀ := (dvd_mul_right ..).trans hd
    rw [pow_succ,←mul_assoc,mul_comm _ (a p)]
    exact (Nat.mul_le_mul_left _ (ih h₀)).trans
      (product_lower hu (by positivity) h₀ hp hp₃ hs)

theorem power_lower {k : ℕ} (hp : p.Prime) (hp₃ : 3≤p)
    (hu : a (p^k) = a (p^k-1)+1) :
    (a p)^k ≤ a (p^k) := by
  have hs : p-1∣p^k-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd k)
  simpa [show a 1=1 by decide] using power_chain (k:=k) (x:=1) hu hp hp₃ hs
    (by decide) (by rw [one_mul])

#print axioms all_aligned
#print axioms power_lower

end A211384Composite
