import A211384ABCPellUpperPlus

/-!
# Fixed slopes at the upper sixth-power endpoint

If E+1 = mH and j(H−1) = d(2m²−4m+1), then
  jE = 2dm³ − 4dm² + (j+d)m − j.
For fixed positive d,j this polynomial is eventually not a perfect cube.
The translation 3m−2 removes its quadratic term. Its discriminant
cannot vanish, by reduction modulo 3 after common powers of 3 are removed.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter

set_option maxHeartbeats 1800000

private theorem cube_mass (r : ℕ) : mass (r^3) 1 1 = 1 := by
  have h : light (r^3) 1 1 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hp
    have ha := (Finset.mem_sdiff.mp h).1
    change p ∈ (r^3).primeFactors at ha
    rw [←Nat.support_factorization,Finsupp.mem_support_iff] at ha
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ha h'
    omega
  simp [mass,h]

private theorem mod_three_reduction (x y : ZMod 3)
    (h : 2*x^3+26*y^2*x=7*y*x^2+2*y^3) : x=0 ∧ y=0 := by
  revert h x y
  decide

private theorem slopes {d j : ℕ} (hd : 0<d) :
    2*j^3+26*d^2*j≠7*d*j^2+2*d^3 := by
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    intro he
    have h₀ := congrArg (fun n : ℕ => (n : ZMod 3)) he
    push_cast at h₀
    obtain ⟨h₁,h₂⟩ := mod_three_reduction _ _ h₀
    obtain ⟨j',hj'⟩ := (ZMod.natCast_eq_zero_iff ..).mp h₁
    obtain ⟨d',hd'⟩ := (ZMod.natCast_eq_zero_iff ..).mp h₂
    apply ih d' (by omega) (j:=j') (by omega)
    rw [hj',hd'] at he
    nlinarith only [he]

private theorem discriminant {d j q : ℕ} (hd : 0<d) (hq : q+3*j=5*d) :
    (4*d^2*(14*d+9*j))^2 ≠ 4*(2*d*q)^3 := by
  intro he
  apply slopes (j:=j) hd
  have he₀ : (4*(d:ℤ)^2*(14*d+9*j))^2 = 4*(2*d*q)^3 := by exact_mod_cast he
  have hq₀ : (q:ℤ)=5*d-3*j := by omega
  rw [hq₀] at he₀
  have hp : 0<432*(d:ℤ)^3 := by positivity
  suffices h : 2*(j:ℤ)^3+26*d^2*j=7*d*j^2+2*d^3 by exact_mod_cast h
  apply mul_left_cancel₀ hp.ne'
  linear_combination he₀

private theorem depressed_zero {H R D : ℕ} (hh : 2≤H) (hr : 0<R) (hd : 0<D) :
    ∀ᶠ K : ℕ in atTop, ∀ V T : ℕ, 0<V → V≤2*H*K^3 → 2*K≤T → T≤H*K →
      D*V+R=T^3 → K^7 < mass V 1 1 ^ 8 := by
  let M := D*R*H^3
  have hM : 0<M := by unfold M;positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (M^128),
    eventually_ge_atTop (H^128),
    ht.eventually (eventually_ge_atTop (heightThreshold (1/(1024*H^2)) : ℝ))]
    with K hk hm' hh' ht' V T hv hv₁ hu hu' he
  have hT : 0<T := by omega
  have hK : K≤T := by omega
  have h₀ : (D*V).gcd R ≤ M := by
    apply (Nat.le_of_dvd hr (Nat.gcd_dvd_right ..)).trans
    exact (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₁ : D*V*R*T^3 ∣ (M*V*T)^3 := by
    rw [mul_pow,mul_right_comm D, mul_assoc D R V]
    apply Nat.mul_dvd_mul _ dvd_rfl
    rw [←mul_assoc]
    exact (Nat.mul_dvd_mul (show D*R∣M from dvd_mul_right ..) dvd_rfl).trans
      (dvd_pow_self _ (by decide))
  have h₂ : T^3 ≤ M*K^3 := by
    apply (Nat.pow_le_pow_left hu' _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  have h₃ : T*K^2 ≤ T^3 := by
    rw [show T^3=T*T^2 by ring]
    gcongr
  exact plus_explicit hk hh hv₁ hv (Nat.mul_pos hd hv) hr he h₀ h₁ hM hT
    le_rfl (by nlinarith) h₂ (Nat.pow_le_pow_left hK 3) h₃ hm' hh' ht'

private theorem upper_mass {d j : ℕ} (hd : 0<d) (hj : 0<j) :
    let H := 10*(d+j)
    let D := 108*d^2*j
    let R := 4*d^2*(14*d+9*j)
    ∀ᶠ m : ℕ in atTop, ∀ V T : ℕ, 0<V → V≤2*H*m^3 → 32*m≤T → T≤H*m →
      D*V+R+30*d^2*T=T^3+18*d*j*T → m^7 < mass V 1 1 ^ 8 := by
  intro H D R
  have hh : 2≤H := by unfold H;omega
  have hD : 0<D := by unfold D;positivity
  have hR : 0<R := by unfold R;positivity
  rcases lt_trichotomy (3*j) (5*d) with h|h|h
  · let q := 5*d-3*j
    have hq : q+3*j=5*d := Nat.sub_add_cancel h.le
    have hq' : 0<q := by omega
    have hQ : 0<2*d*q := by positivity
    filter_upwards [depressed_eventual hh hQ hR hD (discriminant hd hq)]
      with m hm V T hv hv₁ hu hu' he
    exact hm V T hv hv₁ (by omega) hu' (Or.inl (by
      nlinarith only [he,congrArg (fun x => 6*d*x*T) hq]))
  · filter_upwards [depressed_zero hh hR hD] with m hm V T hv hv₁ hu hu' he
    exact hm V T hv hv₁ (by omega) hu' (by
      nlinarith only [he,congrArg (fun x => 6*d*x*T) h])
  · let q := 3*j-5*d
    have hq : q+5*d=3*j := Nat.sub_add_cancel h.le
    have hq' : 0<q := by omega
    have hQ : 0<2*d*q := by positivity
    filter_upwards [depressed_positive hh hQ hR hD] with m hm V T hv hv₁ hu hu' he
    exact hm V T hv hv₁ hu hu' (by
      nlinarith only [he,congrArg (fun x => 6*d*x*T) hq])

private theorem upper_scaled {d j : ℕ} (hd : 16≤d) (hj : 0<j) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, j*r^3+4*d*m^2+j ≠ 2*d*m^3+(j+d)*m := by
  filter_upwards [upper_mass (by omega : 0<d) hj,eventually_ge_atTop 4]
    with m hm hm₀ r he
  let T := 2*d*(3*m-2)
  have hu : 32*m≤T := by
    unfold T
    exact Nat.mul_le_mul (by omega) (by omega)
  have hu' : T≤10*(d+j)*m := by
    unfold T
    apply (Nat.mul_le_mul_left (2*d) (Nat.sub_le (3*m) 2)).trans
    nlinarith only [Nat.zero_le (d*m),Nat.zero_le (j*m)]
  have hv : 0<r^3 := by
    by_contra! h
    rw [show r^3=0 by omega, mul_zero,zero_add] at he
    have h₁ := Nat.mul_le_mul_left (2*d*m^2) hm₀
    have h₂ := Nat.mul_le_mul_left j hm₀
    nlinarith only [h₁,h₂,he,Nat.zero_le (d*m),Nat.zero_le (d*m^2),hj]
  have hv' : r^3≤2*(10*(d+j))*m^3 := by
    have h₁ := Nat.mul_le_mul_left (j+d) (Nat.le_self_pow (by decide : 3≠0) m)
    nlinarith only [he,h₁,Nat.le_mul_of_pos_left (r^3) hj,Nat.zero_le (d*m^3),
      Nat.zero_le (j*m^3),Nat.zero_le (d*m^2),hj]
  have hx : 108*d^2*j*r^3+4*d^2*(14*d+9*j)+30*d^2*T=T^3+18*d*j*T := by
    have ht : T+2*d*2=2*d*(3*m) := by
      unfold T
      rw [←mul_add,Nat.sub_add_cancel (by omega)]
    zify at he ht ⊢
    rw [show (T:ℤ)=2*d*(3*m)-2*d*2 by omega]
    linear_combination 108*(d:ℤ)^2*he
  have h := hm (r^3) T hv hv' hu hu' hx
  rw [cube_mass,one_pow] at h
  exact (Nat.not_lt_of_ge (Nat.one_le_pow 7 m (by omega))) h

theorem no_upper_cube {d j : ℕ} (hd : 0<d) (hj : 0<j) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, j*r^3+4*d*m^2+j ≠ 2*d*m^3+(j+d)*m := by
  filter_upwards [upper_scaled (by omega : 16≤16*d) (by omega : 0<16*j)] with m hm r he
  apply hm r
  nlinarith only [he]

end A211384ABC

#print axioms A211384ABC.no_upper_cube
