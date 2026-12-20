import A211384Track22FiniteSquareFrom
import A211384Track22FiniteSquareFlatCost

/-!
# Charging each deletion by the least prime

Use the two resets to retain only the factor obtained by deleting the
least prime s, and a quotient of multiplier s for each other prime.
This gives a logarithmic exponent, independent of the size of the support.
-/
namespace A211384Rounding

open private flat_log_cost from A211384Track22FiniteSquareFlatCost

variable {x y z i j d b c k m p q u v t r n w s : Nat}

private def packExtras (q s x : Nat) :=
  ∏ r ∈ x.primeFactors.erase s, Q s (q*(x/r))

private theorem pack_charge (hx : 0<x) (ht : IsPrime s) (hq : IsPrime q)
    (ha : a (s*x)=modulus (s*x)) (hb : a (q*(s*x))=modulus (q*(s*x))) :
    a (q*(s*x))∣packExtras q s x * a (q*x) := by
  have hs := ht.large
  have h₀ (r y : Nat) (hr : IsPrime r) (he : s*x=r*y) :
      a (q*y)∣packExtras q s x * a (q*x) := by
    have hi := hr.large
    by_cases h : r=s
    · subst r
      rw [←Nat.mul_left_cancel (by omega : 0<s) he]
      exact Nat.dvd_mul_left ..
    have hd := (hr.coprime_of_not_dvd (fun hd => h
      ((ht.factors r hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
      (show r∣s*x from ⟨y,he⟩)
    have hf := Finset.mem_erase.mpr ⟨h,Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,hd,by omega⟩⟩
    have hy : y=s*(x/r) := by
      apply Nat.mul_left_cancel (by omega : 0<r)
      rw [Nat.mul_left_comm r,Nat.mul_div_cancel' hd,he]
    have hu : Q s (q*(x/r)) ∣ packExtras q s x :=
      Finset.dvd_prod_of_mem (fun r => Q s (q*(x/r))) hf
    rw [hy,Nat.mul_left_comm q,←quot]
    exact Nat.mul_dvd_mul hu (divides (Nat.mul_dvd_mul_left q
      ⟨r,by rw [Nat.mul_comm,Nat.mul_div_cancel' hd]⟩))
  rw [hb]
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,y,hr,he,hd⟩ := missing_modulus hn
  apply hd
  by_cases h : r=q
  · subst r
    rw [←Nat.mul_left_cancel (by have := hq.large;omega : 0<q) he,ha]
    apply Classical.byContradiction
    intro hu
    obtain ⟨p,i,hp,hi,hv⟩ := missing_modulus hu
    exact hv (Nat.dvd_trans (divides (Nat.dvd_mul_left i q)) (h₀ p i hp hi))
  obtain ⟨i,hi⟩ := (hr.coprime_of_not_dvd (fun hd => h
    ((hq.factors r hd).resolve_left (by have := hr.large;omega)))).dvd_of_dvd_mul_left
    (show r∣q*(s*x) from ⟨y,he⟩)
  rw [hi,Nat.mul_left_comm] at he
  rw [←Nat.mul_left_cancel (by have := hr.large;omega : 0<r) he]
  exact h₀ r i hr hi

private theorem Peak.pack_extras (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (ht : 1<s) (hx : 0<x) (he : s*x=z)
    (hl : ∀ r ∈ x.primeFactors, s≤r) :
    0<packExtras q s x ∧ packExtras q s x≤packCeiling z^(2*Nat.log 2 x) := by
  have aux (r : Nat) (hr : r∈x.primeFactors.erase s) :
      0<Q s (q*(x/r)) ∧ Q s (q*(x/r))≤packCeiling z^(Nat.log 2 s+1) := by
    obtain ⟨hi,hw⟩ := Finset.mem_erase.mp hr
    obtain ⟨_,hd,_⟩ := Nat.mem_primeFactors.mp hw
    have hu : 0<x/r := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hd];exact hx : 0<r*(x/r))
    exact ⟨q_pos (by omega) (Nat.mul_pos (by omega) hu),
      h.pack_ratio hz hb hs hf hq ht (by have := hl r hw;omega : s<r) hu
        (by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd,he])⟩
  refine ⟨Finset.prod_pos (fun r hr => (aux r hr).1),?_⟩
  have hi := Finset.prod_le_prod (fun r _ => Nat.zero_le (Q s (q*(x/r))))
    (fun r hr => (aux r hr).2)
  rw [Finset.prod_const,←Nat.pow_mul] at hi
  have hp : 0<packCeiling z := Nat.lt_of_lt_of_le (q_pos (by decide) (by decide))
    (h.pack_ceiling hz hb hs hf (by decide : 1<2) (by omega))
  refine Nat.le_trans hi (Nat.pow_le_pow_right hp ?_)
  have hj := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤s)
  have hk := Nat.mul_le_mul (by omega : Nat.log 2 s+1≤2*Nat.log 2 s)
    (Finset.card_le_card (Finset.erase_subset s x.primeFactors))
  rw [Nat.mul_assoc] at hk
  exact Nat.le_trans hk (Nat.mul_le_mul_left 2 (flat_log_cost ht hx hl))

theorem Peak.pack_log (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) :
    Q z q≤packCeiling z^(3*Nat.log 2 z-1) := by
  let s := z.minFac
  let x := z/s
  have ht : Nat.Prime s := Nat.minFac_prime (by omega)
  have hi := ht.two_le
  have he : s*x=z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hx : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hl (r : Nat) (hr : r∈x.primeFactors) : s≤r := by
    obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
    apply Nat.minFac_le_of_dvd hr'.two_le
    exact Nat.dvd_trans hd (by rw [←he];exact Nat.dvd_mul_left ..)
  obtain ⟨ha,_,hd⟩ := h.step_resets (by omega) hb hs hf
  have hu := pack_charge hx (prime_iff.mpr ht) h.pair.right
    (by rwa [he]) (by rwa [he])
  rw [he] at hu
  obtain ⟨hp,hk⟩ := h.pack_extras hz hb hs hf hq ht.one_lt hx he hl
  have hr := Nat.le_of_dvd (Nat.mul_pos hp (positive (Nat.mul_pos (by omega) hx))) hu
  have hw := Nat.lt_pow_succ_log_self (by decide : 1<2) z
  have hm := h.pack_chain hz hb hs hf hq hi (y:=q*x) (t:=Nat.log 2 z+1)
    (by rw [Nat.mul_left_comm,he]) (by
      have := Nat.le_mul_of_pos_right (2^(Nat.log 2 z+1)) (by omega : 0<s-1)
      omega)
  have hy := Nat.mul_le_mul hk hm
  rw [←Nat.mul_assoc,←Nat.pow_add] at hy
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot,Nat.mul_comm z q]
  refine Nat.le_trans hr (Nat.le_trans hy (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (Nat.lt_of_lt_of_le (q_pos (by decide) (by decide))
      (h.pack_ceiling hz hb hs hf (by decide : 1<2) (by omega))) ?_)))
  have hv := Nat.mul_le_mul hi (Nat.pow_log_le_self 2 (by omega : x≠0))
  rw [←Nat.pow_succ',he] at hv
  have := Nat.le_log_of_pow_le (by decide : 1<2) hv
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_log
