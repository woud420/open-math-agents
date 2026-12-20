import A211384Track22FiniteSquareFlatCost

/-!
# A single tripling quotient controls the size of the term

If 3e<n and Prior n holds, put k=Q₃(e). Each odd multiple of d
in [e,3e/2] bounds Q₂(d) by k. This covers 4d≤e+2 using the
multiplier five for the final rounding. The least-prime deletion
estimate and summation then give a(e)≤e k^(3⌊log₂e⌋).
-/
namespace A211384Rounding

variable {p j b e x y k n m d u s r : Nat}

open private flat_log_cost flatExtra flat_charge from A211384Track22FiniteSquareFlatCost

structure TriplingCap (e k : Nat) : Prop where
  size : 10≤e
  large : 3≤k
  two : ∀ d, 0<d → 4*d≤e+2 → Q 2 d≤k

theorem Prior.tripling_cap (h : Prior n) (he : 10≤e) (hn : 3*e<n) (hk : 3≤k)
    (hv : Q 3 e≤k) : TriplingCap e k := by
  refine ⟨he,hk,?_⟩
  intro d hd hy
  by_cases hh : d=1
  · subst d;rw [show Q 2 1=3 by decide];exact hk
  have hit : ∃ m, 0<m ∧ ¬2∣m ∧ e≤m*d ∧ 2*(m*d)≤3*e := by
    by_cases ht : 4*d≤e
    · obtain ⟨m,hm,ho,h₁,h₂⟩ := odd_above hd (by omega : 0<e)
      exact ⟨m,hm,ho,h₁,by omega⟩
    exact ⟨5,by decide,by decide,by omega,by omega⟩
  obtain ⟨m,hm,ho,h₁,h₂⟩ := hit
  have h₃ := h.row (by decide : 0<2) hm (by omega : 1<d) (.inr ho) (by omega)
  have h₄ := Nat.mul_le_mul_right (a e) hv
  rw [quot] at h₄
  apply Nat.le_trans h₃
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hm hd))
  rw [quot]
  exact Nat.le_trans (term_mono h₂) (Nat.le_trans h₄ (Nat.mul_le_mul_left k (term_mono h₁)))

private theorem TriplingCap.iterate (h : TriplingCap e k) (hx : 0<x)
    (hy : y≤2^m*x) (he : 2*y≤e) : a y≤k^m*a x := by
  induction m generalizing y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hy
    rw [Nat.pow_zero,Nat.one_mul]
    exact term_mono hy
  | succ m ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hy
    let z := max 1 ((y+1)/2)
    have hz : z≤2^m*x := by
      have := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=m)) hx
      unfold z;omega
    have hs := h.size
    have h₁ := Nat.mul_le_mul_right (a z)
      (h.two z (by unfold z;omega) (by unfold z;omega))
    rw [quot] at h₁
    have h₂ := ih hz (by unfold z;omega)
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (term_mono (by unfold z;omega : y≤2*z))
      (Nat.le_trans h₁ (Nat.mul_le_mul_left k h₂))

private theorem TriplingCap.quotient (h : TriplingCap e k) (hx : 0<x)
    (hu : 1<u) (he : 2*(u*x)≤e) : Q u x≤k^(2*Nat.log 2 u) := by
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) u
  have h₂ : 0<Nat.log 2 u := by
    by_contra! hn
    rw [show Nat.log 2 u=0 by omega] at h₁
    norm_num at h₁
    omega
  have h₃ := h.iterate hx (Nat.mul_le_mul_right x h₁.le) he
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot]
  exact Nat.le_trans h₃ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by have := h.large;omega : 0<k) (by omega)))

private theorem TriplingCap.extra (h : TriplingCap e k)
    (hs : 1<s) (hx : 0<x) (hz : ∀ r ∈ x.primeFactors, s≤r)
    (he : s*x≤e) :
    0<flatExtra s x ∧ flatExtra s x≤k^(2*Nat.log 2 x) := by
  have aux (r : Nat) (hr : r∈x.primeFactors) : 0<x/r ∧ 2*(s*(x/r))≤e := by
    obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have h₁ : 0<x/r := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hd];exact hx : 0<r*(x/r))
    have h₂ := Nat.mul_le_mul_right (s*(x/r)) ht.two_le
    rw [Nat.mul_left_comm r,Nat.mul_div_cancel' hd] at h₂
    exact ⟨h₁,by omega⟩
  refine ⟨Finset.prod_pos (fun r hr => q_pos (by omega : 0<s) (aux r hr).1),?_⟩
  have h₁ := Finset.prod_le_prod (fun r _ => Nat.zero_le (Q s (x/r)))
    (fun r hr => h.quotient (aux r hr).1 hs (aux r hr).2)
  rw [Finset.prod_const,←Nat.pow_mul,Nat.mul_assoc] at h₁
  exact Nat.le_trans h₁ (Nat.pow_le_pow_right (by have := h.large;omega : 0<k)
    (Nat.mul_le_mul_left 2 (flat_log_cost hs hx hz)))

theorem TriplingCap.modulus_bound (h : TriplingCap e k)
    (hn : 1<n) (he : n≤e) : modulus n≤k^(3*Nat.log 2 n) := by
  let s := n.minFac
  let x := n/s
  have ht : Nat.Prime s := Nat.minFac_prime (by omega)
  have hs := ht.one_lt
  have h₁ : s*x=n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hx : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have h₂ := lt_index hs hx
  have h₃ := Nat.mul_le_mul_right x ht.two_le
  have hz (r : Nat) (hr : r∈x.primeFactors) : s≤r := by
    obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
    apply Nat.minFac_le_of_dvd hr'.two_le
    exact Nat.dvd_trans hd (by rw [←h₁];exact Nat.dvd_mul_left ..)
  obtain ⟨h₄,h₅⟩ := h.extra hs hx hz (by omega)
  have h₆ := Nat.le_of_dvd (Nat.mul_pos h₄ (positive hx))
    (flat_charge (prime_iff.mpr ht) hx)
  rw [h₁] at h₆
  have h₇ := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  rw [Nat.pow_succ] at h₇
  have h₈ := h.iterate (by decide : 0<1)
    (by rw [Nat.mul_one];omega : x≤2^(Nat.log 2 n)*1) (by omega)
  rw [show a 1=1 by decide,Nat.mul_one] at h₈
  have h₉ := Nat.mul_le_mul h₅ h₈
  rw [←Nat.pow_add] at h₉
  have := Nat.log_mono_right (b:=2) (by omega : x≤n)
  exact Nat.le_trans h₆ (Nat.le_trans h₉ (Nat.pow_le_pow_right
    (by have := h.large;omega : 0<k) (by omega)))

theorem TriplingCap.total (h : TriplingCap e k)
    (hn : n≤e) : a n≤n*k^(3*Nat.log 2 (e)) := by
  have ht := h.large
  have h₀ := h.size
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤e)
  have h₃ := Nat.le_pow (by omega : 0<3*Nat.log 2 (e)) (a:=k)
  induction n with
  | zero => rw [show a 0=0 by decide,Nat.zero_mul]
  | succ n ih =>
    rw [Nat.succ_mul]
    by_cases hh : 3≤n+1
    · have h₄ := h.modulus_bound (by omega : 1<n+1) hn
      have h₅ := Nat.le_trans h₄ (Nat.pow_le_pow_right (by omega : 0<k)
        (Nat.mul_le_mul_left 3 (Nat.log_mono_right hn)))
      have h₆ := Nat.div_mul_le_self (a n) (modulus (n+1))
      rw [recurrence hh,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel]
      exact Nat.add_le_add (Nat.le_trans h₆ (ih (by omega))) h₅
    have h₄ := term_mono (by omega : n+1≤2)
    rw [show a 2=3 by decide] at h₄
    omega

theorem Prior.tripling_size (h : Prior n) (he : 10≤e) (hn : 3*e<n) :
    a e≤e*Q 3 e^(3*Nat.log 2 e) := by
  have hk := quotient_spacing (by omega : 0<e) (by decide : 0<1) (by decide : 1≤3)
  have ht := q_pos (by decide : 0<1) (by omega : 0<e)
  exact (h.tripling_cap he hn (by omega : 3≤Q 3 e) (Nat.le_refl _)).total (Nat.le_refl _)

end A211384Rounding
#print axioms A211384Rounding.Prior.tripling_cap
#print axioms A211384Rounding.TriplingCap.modulus_bound
#print axioms A211384Rounding.TriplingCap.total
#print axioms A211384Rounding.Prior.tripling_size
