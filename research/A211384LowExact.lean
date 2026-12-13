import A211384LowMaximal

/-!
# Exact decomposition by occurrence

For a finite pairwise coprime family covering the primes of a specified
mass, the mass factors as the product of its gcds with the family.
The global multiplicity filter remains in force in this decomposition.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1500000

private theorem restricted (T S k u : ℕ) :
    (mass T S k).gcd u = ∏ r ∈ (light T S k).filter (· ∣ u), r := by
  let t := light T S k
  let v := t.filter (· ∣ u)
  let w := t.filter (fun i => ¬ i ∣ u)
  have h₀ : mass T S k = (∏ r ∈ v, r)*(∏ r ∈ w, r) :=
    (Finset.prod_filter_mul_prod_filter_not t (· ∣ u) (fun r => r)).symm
  have h₁ : (∏ r ∈ v, r) ∣ u := by
    by_cases h : u=0
    · rw [h]; exact dvd_zero _
    apply dvd_trans _ (Nat.prod_primeFactors_dvd u)
    apply Finset.prod_dvd_prod_of_subset
    intro r hr
    obtain ⟨hr',hd⟩ := mem_filter.mp hr
    have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hr').1).1
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,h⟩
  have h₂ : u.Coprime (∏ r ∈ w, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hr',hd⟩ := mem_filter.mp hr
    have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hr').1).1
    exact (hp.coprime_iff_not_dvd.mpr hd).symm
  rw [h₀]
  apply Nat.dvd_antisymm
  · exact (h₂.of_dvd_left (Nat.gcd_dvd_right ..)).dvd_of_dvd_mul_right (Nat.gcd_dvd_left ..)
  exact Nat.dvd_gcd (dvd_mul_right ..) h₁

theorem factor_mass {T S k : ℕ} {I : Finset ℕ} {f : ℕ → ℕ}
    (hc : ∀ i ∈ I, ∀ j ∈ I, i < j → (f i).Coprime (f j))
    (hd : ∀ r ∈ light T S k, ∃ i ∈ I, r ∣ f i) :
    mass T S k = ∏ i ∈ I, (mass T S k).gcd (f i) := by
  let t := light T S k
  let s := fun i => t.filter (· ∣ f i)
  have h₀ : t = I.biUnion s := by
    ext r
    constructor
    · intro hr
      obtain ⟨i,hi,h⟩ := hd r hr
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hr,h⟩⟩
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hi).1
  have h₁ : (↑I : Set ℕ).PairwiseDisjoint s := by
    intro i hi j hj hne
    have hcop : (f i).Coprime (f j) := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact hc i hi j hj h
      exact (hc j hj i hi h).symm
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    have hp := Nat.prime_of_mem_primeFactors
      (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
    exact hp.ne_one ((hcop.of_dvd_left (mem_filter.mp hr).2).eq_one_of_dvd
      (mem_filter.mp hr').2)
  calc
    mass T S k = ∏ r ∈ I.biUnion s, r := by change (∏ r ∈ t, r) = _; rw [h₀]
    _ = ∏ i ∈ I, ∏ r ∈ s i, r := Finset.prod_biUnion h₁
    _ = _ := Finset.prod_congr rfl (fun i _ => (restricted T S k (f i)).symm)

theorem pair_mass {T S k x y : ℕ}
    (hc : x.Coprime y)
    (hd : ∀ r ∈ light T S k, r ∣ x*y) :
    mass T S k = (mass T S k).gcd x * (mass T S k).gcd y := by
  let f := fun j : ℕ => if j=0 then x else y
  have h₁ : ∀ i ∈ ({0,1} : Finset ℕ), ∀ j ∈ ({0,1} : Finset ℕ),
      i < j → (f i).Coprime (f j) := by
    intro i hi j hj hij
    simp at hi hj
    rw [show i=0 by omega,show j=1 by omega]
    exact hc
  have h₂ : ∀ r ∈ light T S k, ∃ i ∈ ({0,1} : Finset ℕ), r ∣ f i := by
    intro r hr
    have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hr).1).1
    rcases hp.dvd_mul.mp (hd r hr) with h|h
    · exact ⟨0,by simp,h⟩
    exact ⟨1,by simp,h⟩
  simpa [f] using factor_mass h₁ h₂


theorem outside_eq {A B X U Y k : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hx : 0 < X) (hy : 0 < Y) (ha : A = X*U) (hu : A = B+1) :
    mass (A*B) (X*Y) k = mass U (X*Y) k * mass B (X*Y) k := by
  have hcop : A.Coprime B := by rw [hu,Nat.coprime_self_add_left]; exact Nat.coprime_one_left _
  have h₀ : light (A*B) (X*Y) k = light U (X*Y) k ∪ light B (X*Y) k := by
    ext r
    rw [Finset.mem_union]
    constructor
    · intro hr
      obtain ⟨hr',hd,ho,hk⟩ := mem (Nat.mul_pos hx hy) hr
      rcases hr'.dvd_mul.mp hd with h|h
      · left
        rw [ha] at h
        have h₁ := (hr'.dvd_mul.mp h).resolve_left (fun h' => ho (dvd_mul_of_dvd_left h' _))
        have h₂ : U ∣ A*B := by rw [ha]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
        exact light_of_dvd hr' (inherit (Nat.mul_pos hA hB) h₂ hr' h₁ ho hk)
      exact Or.inr (light_of_dvd hr' (inherit (Nat.mul_pos hA hB)
        (dvd_mul_left ..) hr' h ho hk))
    rintro (hr|hr)
    · obtain ⟨hr',hd,ho,hk⟩ := mem (Nat.mul_pos hx hy) hr
      have h₁ : r ∣ A := by rw [ha]; exact dvd_mul_of_dvd_right hd _
      have h₂ : ¬r ∣ B := fun h => hr'.ne_one ((hcop.of_dvd_left h₁).eq_one_of_dvd h)
      have h₃ : ¬r ∣ X := fun h => ho (dvd_mul_of_dvd_left h _)
      have h₄ : (A*B).factorization r ≤ k := by
        rw [Nat.factorization_mul hA.ne' hB.ne',Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd h₂,add_zero,ha,
          Nat.factorization_mul hx.ne' (Nat.pos_of_mul_pos_left (ha ▸ hA)).ne',
          Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h₃,zero_add]
        exact hk
      exact light_of_dvd hr' (inherit (Nat.mul_pos hA hB) dvd_rfl hr'
        (dvd_mul_of_dvd_left h₁ _) ho h₄)
    obtain ⟨hr',hd,ho,hk⟩ := mem (Nat.mul_pos hx hy) hr
    have h₂ : ¬r ∣ A := fun h => hr'.ne_one ((hcop.of_dvd_left h).eq_one_of_dvd hd)
    have h₄ : (A*B).factorization r ≤ k := by
      rw [Nat.factorization_mul hA.ne' hB.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h₂,zero_add]
      exact hk
    exact light_of_dvd hr' (inherit (Nat.mul_pos hA hB) dvd_rfl hr'
      (dvd_mul_of_dvd_right hd _) ho h₄)
  have h₁ : Disjoint (light U (X*Y) k) (light B (X*Y) k) := by
    apply Finset.disjoint_left.mpr
    intro r hr hrb
    obtain ⟨hr',hd,_⟩ := mem (Nat.mul_pos hx hy) hr
    have h₂ : r ∣ A := by rw [ha]; exact dvd_mul_of_dvd_right hd _
    exact hr'.ne_one ((hcop.of_dvd_left h₂).eq_one_of_dvd (mem (Nat.mul_pos hx hy) hrb).2.1)
  unfold mass
  rw [h₀,Finset.prod_union h₁]

theorem exact_first {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) (hu : a (p^2) = a (p^2-1)+1) :
    let S := a p*a (p-1)
    let B := a (p^2-1)
    mass (a (p^2)*B) S k = mass U S k *
      ∏ d ∈ eligible p, (mass B S k).gcd (contribution p d k) := by
  intro S B
  have hn : 9 ≤ p^2 := by nlinarith
  have hb : 0 < B := positive _ (by omega)
  have hx := positive _ hp.pos
  have hy := positive (p-1) (by omega)
  rw [outside_eq (positive _ (by omega)) hb hx hy ha hu]
  apply congrArg (fun n => mass U S k*n)
  apply factor_mass (fun _ hi _ _ hlt => disjoint hp3 hi hlt)
  intro r hr
  obtain ⟨hr',hd,ho,hk⟩ := mem (Nat.mul_pos hx hy) hr
  exact (hr'.prime.dvd_finsetProd_iff _).mp
    (from_predecessor hp hp3 hb dvd_rfl hr' hd ho hk)


def slot (N S k i : ℕ) :=
  if i=0 then last N S k else part N S k i

theorem zero_not_prime (N : ℕ) : 0 ∉ N.primeFactors := by
  intro h
  exact Nat.not_prime_zero (Nat.prime_of_mem_primeFactors h)

theorem slots {N S k : ℕ} (hn : 3 ≤ N) (hs : 0 < S) :
    mass (a N) S k = (mass (a N) S k).gcd (last N S k) *
      ∏ q ∈ N.primeFactors, (mass (a N) S k).gcd (part N S k q) := by
  let I := insert 0 N.primeFactors
  have hc : ∀ i ∈ I, ∀ j ∈ I, i < j → (slot N S k i).Coprime (slot N S k j) := by
    intro i hi j hj hij
    have hj' := (Finset.mem_insert.mp hj).resolve_left (by omega)
    rw [slot,slot,if_neg (by omega : j ≠ 0)]
    split
    · exact coprime_last hs hj'
    next h => exact coprime_parts hs ((Finset.mem_insert.mp hi).resolve_left h) hij
  have hd : ∀ r ∈ light (a N) S k, ∃ i ∈ I, r ∣ slot N S k i := by
    intro r hr
    obtain ⟨hr',hd,ho,hk⟩ := mem hs hr
    have h := maximal hn (positive _ (by omega)) dvd_rfl hr' hd ho hk
    rcases hr'.dvd_mul.mp h with h|h
    · exact ⟨0,mem_insert_self ..,by simpa [slot] using h⟩
    obtain ⟨i,hi,hdiv⟩ := (hr'.prime.dvd_finsetProd_iff _).mp h
    have hne := (Nat.prime_of_mem_primeFactors hi).ne_zero
    exact ⟨i,mem_insert_of_mem hi,by simpa [slot,hne] using hdiv⟩
  conv_lhs => rw [factor_mass hc hd]
  unfold I
  rw [Finset.prod_insert (zero_not_prime _)]
  apply congrArg₂ (· * ·)
  · simp [slot]
  apply Finset.prod_congr rfl
  intro i hi
  rw [slot,if_neg (Nat.prime_of_mem_primeFactors hi).ne_zero]

theorem exact_maximal {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) (hu : a (p^2) = a (p^2-1)+1) :
    let N := p^2-1
    let S := a p*a (p-1)
    let W := mass (a N) S k
    mass (a (p^2)*a N) S k = mass U S k *
      (W.gcd (last N S k) * ∏ q ∈ N.primeFactors, W.gcd (part N S k q)) := by
  intro N S W
  have hp₂ : 9 ≤ p^2 := by nlinarith
  have hn : 3 ≤ N := by unfold N; omega
  have hx := positive _ hp.pos
  have hy := positive (p-1) (by omega)
  rw [outside_eq (positive _ (by omega)) (positive N (by omega)) hx hy ha hu]
  exact congrArg (fun n => mass U S k*n) (slots hn (Nat.mul_pos hx hy))

end A211384LowMass
