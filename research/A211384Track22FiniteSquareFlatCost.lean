import A211384Track22FiniteSquareFlat

/-!
# Charging the remaining half of a flat interval

Deleting the least prime s of n gives a common denominator a(n/s).
A deletion of another prime r requires at most the additional factor
Q_s(n/(sr)). The number of required factors times log₂(s) is at most
log₂(n). Summing the resulting modulus estimates controls every value
up to the right endpoint, even if individual greedy jumps are large.
-/
namespace A211384Rounding

variable {p j b e x y k n m d u s : Nat}

private theorem flat_log_cost (hs : 1<s) (hx : 0<x)
    (he : ∀ r ∈ x.primeFactors, s≤r) :
    Nat.log 2 s*x.primeFactors.card ≤ Nat.log 2 x := by
  have h₁ := Finset.prod_le_prod (fun _ _ => Nat.zero_le s) he
  rw [Finset.prod_const] at h₁
  have h₂ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : s≠0))
    x.primeFactors.card
  rw [←Nat.pow_mul] at h₂
  exact Nat.le_log_of_pow_le (by decide)
    (Nat.le_trans h₂ (Nat.le_trans h₁ (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd _))))

private def flatExtra (s x : Nat) := ∏ r ∈ x.primeFactors, Q s (x/r)

private theorem flat_charge (ht : IsPrime s) (hx : 0<x) :
    modulus (s*x) ∣ flatExtra s x*a x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,y,hr,he,hd⟩ := missing_modulus hn
  apply hd
  have hs := ht.large
  have hi := hr.large
  by_cases h : r=s
  · subst r
    rw [←Nat.mul_left_cancel (by omega : 0<s) he]
    exact Nat.dvd_mul_left ..
  have h₀ := (hr.coprime_of_not_dvd (fun hd => h
    ((ht.factors r hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show r∣s*x from ⟨y,he⟩)
  have h₁ : r∈x.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,h₀,by omega⟩
  have h₂ : y=s*(x/r) := by
    apply Nat.mul_left_cancel (by omega : 0<r)
    rw [Nat.mul_left_comm r,Nat.mul_div_cancel' h₀,he]
  have h₃ : Q s (x/r) ∣ flatExtra s x := Finset.dvd_prod_of_mem (fun r=>Q s (x/r)) h₁
  rw [h₂,←quot]
  exact Nat.mul_dvd_mul h₃ (divides ⟨r,by rw [Nat.mul_comm,Nat.mul_div_cancel' h₀]⟩)

private theorem SquareFlat.extra (h : SquareFlat p j k) (hp : 3≤p)
    (hs : 1<s) (hx : 0<x) (hz : ∀ r ∈ x.primeFactors, s≤r)
    (he : s*x≤p*j+j) :
    0<flatExtra s x ∧ flatExtra s x≤k^(4*Nat.log 2 x) := by
  have aux (r : Nat) (hr : r∈x.primeFactors) : 0<x/r ∧ 2*(s*(x/r))≤p*j+j := by
    obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp hr
    have h₁ : 0<x/r := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hd];exact hx : 0<r*(x/r))
    have h₂ := Nat.mul_le_mul_right (s*(x/r)) ht.two_le
    rw [Nat.mul_left_comm r,Nat.mul_div_cancel' hd] at h₂
    exact ⟨h₁,by omega⟩
  refine ⟨Finset.prod_pos (fun r hr => q_pos (by omega : 0<s) (aux r hr).1),?_⟩
  have h₁ := Finset.prod_le_prod (fun r _ => Nat.zero_le (Q s (x/r)))
    (fun r hr => h.quotient hp (aux r hr).1 hs (aux r hr).2)
  rw [Finset.prod_const,←Nat.pow_mul,Nat.mul_assoc] at h₁
  exact Nat.le_trans h₁ (Nat.pow_le_pow_right (by have := h.large;omega : 0<k)
    (Nat.mul_le_mul_left 4 (flat_log_cost hs hx hz)))

theorem SquareFlat.modulus_bound (h : SquareFlat p j k) (hp : 3≤p)
    (hn : 1<n) (he : n≤p*j+j) : modulus n≤k^(6*Nat.log 2 n) := by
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
  obtain ⟨h₄,h₅⟩ := h.extra hp hs hx hz (by omega)
  have h₆ := Nat.le_of_dvd (Nat.mul_pos h₄ (positive hx))
    (flat_charge (prime_iff.mpr ht) hx)
  rw [h₁] at h₆
  have h₇ := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  rw [Nat.pow_succ] at h₇
  have h₈ := h.iterate hp (by decide : 0<1)
    (by rw [Nat.mul_one];omega : x≤2^(Nat.log 2 n)*1) (by omega)
  rw [show a 1=1 by decide,Nat.mul_one] at h₈
  have h₉ := Nat.mul_le_mul h₅ h₈
  rw [←Nat.pow_add] at h₉
  have := Nat.log_mono_right (b:=2) (by omega : x≤n)
  exact Nat.le_trans h₆ (Nat.le_trans h₉ (Nat.pow_le_pow_right
    (by have := h.large;omega : 0<k) (by omega)))

theorem SquareFlat.total (h : SquareFlat p j k) (hp : 3≤p)
    (hn : n≤p*j+j) : a n≤n*k^(6*Nat.log 2 (p*j+j)) := by
  have ht := h.large
  have h₀ := h.size
  have h₁ := Nat.mul_le_mul_right j hp
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤p*j+j)
  have h₃ := Nat.le_pow (by omega : 0<6*Nat.log 2 (p*j+j)) (a:=k)
  induction n with
  | zero => rw [show a 0=0 by decide,Nat.zero_mul]
  | succ n ih =>
    rw [Nat.succ_mul]
    by_cases hh : 3≤n+1
    · have h₄ := h.modulus_bound hp (by omega : 1<n+1) hn
      have h₅ := Nat.le_trans h₄ (Nat.pow_le_pow_right (by omega : 0<k)
        (Nat.mul_le_mul_left 6 (Nat.log_mono_right hn)))
      have h₆ := Nat.div_mul_le_self (a n) (modulus (n+1))
      rw [recurrence hh,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel]
      exact Nat.add_le_add (Nat.le_trans h₆ (ih (by omega))) h₅
    have h₄ := term_mono (by omega : n+1≤2)
    rw [show a 2=3 by decide] at h₄
    omega

theorem SquareFlat.top (h : SquareFlat p j k) (hp : 3≤p) (he : p=2*j+1)
    (hh : a (p*p)=a (p*p-1)+1) :
    a (p*p)≤k^(16*(Nat.log 2 p+1)) := by
  have hs := h.size
  have hk := h.large
  have h₁ : p*p=2*(p*j+j)+1 := by
    conv => lhs;arg 2;rw [he]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p 2]
    omega
  have h₂ := h.bound (p*j+j) (by omega) (by omega)
  have h₃ := Nat.mul_le_mul_right (a (p*j+j)) h₂
  rw [quot] at h₃
  have h₄ := h.total hp (Nat.le_refl (p*j+j))
  have h₅ := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have h₆ := Nat.mul_lt_mul_of_pos_right h₅ (by omega : 0<p)
  have h₇ := Nat.mul_lt_mul_of_pos_left h₅ (Nat.two_pow_pos (Nat.log 2 p).succ)
  have h₈ := Nat.lt_trans h₆ h₇
  rw [←Nat.pow_add] at h₈
  have h₉ := Nat.log_lt_of_lt_pow (by omega : p*j+j≠0)
    (Nat.lt_trans (by omega : p*j+j<p*p) h₈)
  have h₁₀ := Nat.pow_le_pow_left (by omega : 2≤k) (Nat.succ (Nat.log 2 p)+Nat.succ (Nat.log 2 p))
  have h₁₁ := Nat.mul_le_mul_right (k^(6*Nat.log 2 (p*j+j))) (Nat.le_of_lt
    (Nat.lt_of_lt_of_le (Nat.lt_trans (by omega : p*j+j<p*p) h₈) h₁₀))
  rw [←Nat.pow_add] at h₁₁
  have h₁₂ := Nat.le_trans h₃ (Nat.mul_le_mul_left k (Nat.le_trans h₄ h₁₁))
  rw [←Nat.pow_succ'] at h₁₂
  have h₁₃ := Nat.le_trans h₁₂ (Nat.pow_le_pow_right (by omega : 0<k)
    (by omega : (Nat.succ (Nat.log 2 p)+Nat.succ (Nat.log 2 p)+6*Nat.log 2 (p*j+j)).succ
      ≤ 15*(Nat.log 2 p+1)))
  rw [hh,h₁,Nat.add_sub_cancel]
  have := Nat.pow_lt_pow_right (by omega : 1<k)
      (by omega : 15*(Nat.log 2 p+1)<16*(Nat.log 2 p+1))
  omega

end A211384Rounding
#print axioms A211384Rounding.SquareFlat.modulus_bound
#print axioms A211384Rounding.SquareFlat.total
#print axioms A211384Rounding.SquareFlat.top
