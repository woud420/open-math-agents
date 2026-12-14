import A211384GreedyMixedPrimes

/-!
# Exact multiplication for every pair of complementary divisors
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem primeLinks_split {n x y : ℕ} (hn : n≠0) (he : x*y∣n) :
    (primeLinks n).Perm (primeLinks (n/(x*y))++(primeLinks x++primeLinks y)) := by
  have h₀ := Nat.div_mul_cancel he
  have h₁ : 0<n/(x*y)*(x*y) := by rw [h₀];omega
  have h₂ := Nat.pos_of_mul_pos_left h₁
  have h₃ := Nat.pos_of_mul_pos_right h₁
  have hx := Nat.pos_of_mul_pos_right h₂
  have hy := Nat.pos_of_mul_pos_left h₂
  have ht : ((n/(x*y)).primeFactorsList++(x.primeFactorsList++y.primeFactorsList)).prod=n := by
    simp only [List.prod_append,Nat.prod_primeFactorsList h₃.ne',
      Nat.prod_primeFactorsList hx.ne',Nat.prod_primeFactorsList hy.ne']
    exact h₀
  have h := Nat.primeFactorsList_unique ht (by
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with h|h|h <;> exact Nat.prime_of_mem_primeFactorsList h)
  simpa only [primeLinks,pack,List.map_append] using h.symm.map (fun p => (p,p-1))

structure Tight (n : ℕ) : Prop where
  bad : Bad n
  links : Linked n (primeLinks n)
  eq : base (primeLinks n)=a n

theorem to_tight {n b : ℕ} (hu : Bad n) (hb : b∣a (n-1)) (hs : Linked n (primeLinks n))
    (hc : Common b (primeLinks n)) (hz : surplus (primeLinks n)≤b) : Tight n := by
  have hi := index_primeLinks (show n≠0 by have := hu.1;omega)
  exact ⟨hu,hs,by simpa only [hi] using (short_product hu hb hs hi hc hz).1⟩

theorem Tight.sub {n d : ℕ} (h : Tight n) (hd : d∣n) :
    base (primeLinks d)=a d := by
  have hn := h.bad.1
  have h₀ := index_primeLinks (show n≠0 by omega)
  have h₁ := primeLinks_split (by omega : n≠0) (x:=1) (y:=d) (by simpa)
  rw [←List.append_assoc] at h₁
  have h₂ := tight_subset h.bad h.links (dvd_of_eq h₀) (h.eq.trans (congrArg a h₀.symm)) h₁
  rwa [index_primeLinks (Nat.pos_of_dvd_of_pos hd (by omega)).ne'] at h₂

theorem Tight.mul {n x y : ℕ} (h : Tight n) (hd : x*y∣n) : a (x*y)=a x*a y := by
  have hn := h.bad.1
  have h₀ := index_primeLinks (show n≠0 by omega)
  have h₁ := primeLinks_split (by omega : n≠0) hd
  have h₂ := tight_subset h.bad h.links (dvd_of_eq h₀) (h.eq.trans (congrArg a h₀.symm)) h₁
  have h₃ := Nat.pos_of_dvd_of_pos hd (by omega)
  rw [split_index,index_primeLinks (Nat.pos_of_mul_pos_right h₃).ne',
    index_primeLinks (Nat.pos_of_mul_pos_left h₃).ne'] at h₂
  rw [←h₂,←h.sub ((dvd_mul_right x y).trans hd),←h.sub ((dvd_mul_left y x).trans hd)]
  simp [base,List.prod_append]

#print axioms to_tight
#print axioms Tight.mul
end A211384Greedy
