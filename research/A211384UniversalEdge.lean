import A211384UniversalProngs

/-!
# Quantitative descent at an exact doubling edge

The improved interior bound also applies directly to a bad double.
For a divisor with a rise at most two, the same criterion supplies a
smaller bad index whenever either of the two bounds fails.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
open A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m d n k : ℕ}

theorem bad_double (hd : 26 ≤ d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hl : d ≤ 2^129) :
    371 ≤ mult 2 (d/2) ∧ 372 ≤ mult 3 (d/2) := by
  obtain ⟨⟨m,hm⟩,_,hw,_⟩ := exact_before (by omega) hu hv ha
  subst d
  rw [show 2*m/2=m by omega]
  obtain ⟨h₁,h₂⟩ := edge (by omega) ha hw (by norm_num at hl ⊢;omega)
  exact ⟨h₁,h₂⟩

theorem edge_descent (hk : 2 ≤ k) (hd : 26 ≤ d) (hc : ¬d.Prime)
    (hb : Bad (k*d)) (he : d-1∣k*d-1) (hv : mult 2 d=2)
    (hs : A211384Greedy.rise k d ≤ 2) (hl : 2*a d ≤ 5*a (d-1)) (hu : d ≤ 2^129)
    (hf : mult 2 (d/2) < 371 ∨ mult 3 (d/2) < 372) : Earlier (k*d) := by
  by_contra hn
  obtain ⟨_,ha,_,hw,_⟩ := double_edge hk hd hc hb he hv hs hl hn
  obtain ⟨m,h⟩ := (at_double_drop hk hd hc hb he hn hv (by omega)).1
  subst d
  obtain ⟨h₁,h₂⟩ := edge (by omega) ha hw (by norm_num at hu ⊢; omega)
  rw [show 2*m/2=m by omega] at hf
  omega


theorem exact_cover (hm : 13≤ m) (hu : m ≤ 2^128)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (hv : a (2*m)=M (2*m)) {b : ℕ} (hb : 0<b) (hc : CofactorCover m b) :
    371 ≤ b ∧ (b < 742 → mult 2 m=b) := by
  have h₀ := (edge hm ha hw hu).1
  have h₁ := hc.modulus (by omega)
  rw [←hv,mult_eq] at h₁
  have hd := Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega)) h₁
  have h₂ := Nat.le_of_dvd hb hd
  refine ⟨by omega,fun hx => ?_⟩
  by_contra! h
  have := Nat.le_of_dvd (show 0<b-mult 2 m by omega) (Nat.dvd_sub hd dvd_rfl)
  omega

theorem exact_cover_odd (hm : 13≤ m) (hu : m ≤ 2^128)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (hv : a (2*m)=M (2*m)) {b j : ℕ} (hb : 0<b) (hc : CofactorCover m (2^j*b)) :
    371 ≤ b ∧ (b < 742 → mult 2 m=b) := by
  have h₀ := (edge hm ha hw hu).1
  have h₁ := hc.modulus (by omega)
  rw [←hv,mult_eq] at h₁
  have hd := Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega)) h₁
  have h₂ := (half_facts hm ha).2.2.1
  have h₃ := ((Nat.prime_two.coprime_iff_not_dvd.mpr h₂).symm.pow_right j).dvd_of_dvd_mul_left hd
  have := Nat.le_of_dvd hb h₃
  refine ⟨by omega,fun hx => ?_⟩
  by_contra! h
  have := Nat.le_of_dvd (show 0<b-mult 2 m by omega) (Nat.dvd_sub h₃ dvd_rfl)
  omega

end A211384Universal.Budget
#print axioms A211384Universal.Budget.bad_double
#print axioms A211384Universal.Budget.edge_descent
#print axioms A211384Universal.Budget.exact_cover
#print axioms A211384Universal.Budget.exact_cover_odd
