import A211384Pairs

/-!
# A mixed modulus inequality at three times an odd index

Put A = a(m), P = a(3m), B = a((3m−1)/2), Q = a((m−1)/2).
When P is a prime power and the increment at 3m equals one, P = LA = KB+1.
Writing δ and τ for the respective increments at m and (3m−1)/2,
the terms A−δ and B−τ share Q as a factor. Assuming C = A/L is integral,
one can then solve the equations

    QD + δ² = C(Kτ+1),   QW + Kτ + 1 = Lδ.

Reducing modulo K and using CL² ≡ 1 gives

    KV = (C−δ²)((D+CW)² − Cδ²W²).

A second reduction modulo the smaller of C³ and L yields a strictly
positive residue in the range C ≥ 2δ² and D ≥ 8δ²W. Bounding its size
gives a restriction involving only A, P, B, Q and the two increments.
-/

namespace A211384MixedModulus
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem lift {q A B C L K τ δ Z Y : ℕ} (hQ : 0 < q) (hA : A=q*Z+δ)
    (hB : B=q*Y+τ) (hp : L*A=K*B+1) (hc : C*L=A)
    (he : K*τ+1 ≤ L*δ) (hd : δ^2 < C*(K*τ+1)) :
    ∃ W D : ℕ, 0 < D ∧ q*W+K*τ+1=L*δ ∧ q*D+δ^2=C*(K*τ+1) ∧ D+C*W=δ*Z ∧
      L*D+W*δ=Z*(K*τ+1) := by
  have h1 : q*(L*Z)+L*δ=q*(K*Y)+(K*τ+1) := by
    rw [hA,hB,mul_add,mul_add K] at hp
    rw [mul_left_comm q L,mul_left_comm q K]
    omega
  let W := K*Y-L*Z
  have hw : q*W+K*τ+1=L*δ := by unfold W; rw [Nat.mul_sub]; omega
  have h2 : q*(δ*Z)+δ^2=q*(C*W)+C*(K*τ+1) := by
    calc
      _ = (q*Z+δ)*δ := by ring
      _ = C*(q*W+K*τ+1) := by rw [← hA, hw,← hc,mul_assoc]
      _ = _ := by ring
  have hle' : C*W < δ*Z := Nat.lt_of_mul_lt_mul_left (a:=q) (by omega)
  let D := δ*Z-C*W
  have hd' : q*D+δ^2=C*(K*τ+1) := by unfold D; rw [Nat.mul_sub]; omega
  have hl : D+C*W=δ*Z := Nat.sub_add_cancel hle'.le
  refine ⟨W,D,by unfold D; omega, hw,hd',hl,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hQ
  apply Nat.add_right_cancel (m:=L*δ^2+δ*(K*τ+1))
  calc
    _ = L*(q*D+δ^2)+δ*(q*W+K*τ+1) := by ring
    _ = (C*L)*(K*τ+1)+L*δ^2 := by rw [hd',hw]; ring
    _ = _ := by rw [hc,hA]; ring



private theorem secondary {C D W L δ K τ : ℕ} (hP : K ∣ C*L^2-1)
    (hP' : 1 ≤ C*L^2) (hc : 2*δ^2 ≤ C)
    (he : (K*τ+1)*(D+C*W)=L*δ*D+δ^2*W) :
    ∃ V : ℕ, V*K+(C-δ^2)*(C*δ^2*W^2)=(C-δ^2)*(D+C*W)^2 := by
  have ht : (C-δ^2)+δ^2=C := Nat.sub_add_cancel (by omega)
  have hV : (C-δ^2)*(D+C*W)^2 ≡ (C-δ^2)*(C*δ^2*W^2) [MOD K] := by
    have hp : C*L^2 ≡ 1 [MOD K] := (Nat.modEq_iff_dvd' hP').mpr hP |>.symm
    rw [← ZMod.natCast_eq_natCast_iff] at hp ⊢
    have h := congrArg (fun n : ℕ => (n : ZMod K)) he
    have hh := congrArg (fun n : ℕ => (n : ZMod K)) ht
    push_cast at h hh hp ⊢
    rw [ZMod.natCast_self] at h
    linear_combination
      ((D+C*W)^2 - C*δ^2*W^2)*hh +
      (C*(D+C*W-δ^2*W+L*δ*D))*h +
      (δ^2*D^2)*hp
  have h₁ : C*δ^2*W^2 ≤ (D+C*W)^2 := by
    calc
      _ ≤ C*C*W^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (C*W)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have h₂ := Nat.mul_le_mul_left (C-δ^2) h₁
  obtain ⟨V,hv⟩ := (Nat.modEq_iff_dvd' h₂).mp hV.symm
  exact ⟨V, by rw [mul_comm V,← hv,Nat.sub_add_cancel h₂]⟩

private theorem coincide {C D W L δ K τ V n : ℕ}
    (hv : V*K+(C-δ^2)*(C*δ^2*W^2)=(C-δ^2)*(D+C*W)^2) (hc : 2*δ^2 ≤ C)
    (he : (K*τ+1)*(D+C*W)=L*δ*D+δ^2*W) (hm : n ∣ L) (hn : n ∣ C^3) :
    V*(D+C*W)+τ*(C*D^3 + C*δ^4*D*W^2 + 3*C^2*D^2*W + C^2*δ^4*W^3) ≡
      V*(δ^2*W)+τ*(δ^2*D^3 + 3*C*δ^2*D^2*W + 4*C^2*δ^2*D*W^2) [MOD n] := by
  have ht : (C-δ^2)+δ^2=C := Nat.sub_add_cancel (by omega)
  have h₁ := congrArg (fun i : ℕ => (i : ZMod n)) ht
  have h₂ := congrArg (fun i : ℕ => (i : ZMod n)) he
  have h₃ := congrArg (fun i : ℕ => (i : ZMod n)) hv
  have h₄ := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  have h₅ := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at h₁ h₂ h₃ h₅ ⊢
  rw [h₄] at h₂
  linear_combination
    V*h₂ - (τ*(D+C*W))*h₃ -
      (τ*(D+C*W)*((D+C*W)^2-C*δ^2*W^2))*h₁ -
      (τ*(3*D*W^2 + C*W^3 - 2*δ^2*W^3))*h₅


private theorem dominate {C D W V δ τ : ℕ} (hd : 0 < D)
    (hτ : 0 < τ) (hc : 2*δ^2 ≤ C) (hδ : 0 < δ) (hs : 8*δ^2*W ≤ D) :
    V*(δ^2*W)+τ*(δ^2*D^3 + 3*C*δ^2*D^2*W + 4*C^2*δ^2*D*W^2) <
    V*(D+C*W)+τ*(C*D^3 + C*δ^4*D*W^2 + 3*C^2*D^2*W + C^2*δ^4*W^3) := by
  apply Nat.add_lt_add_of_le_of_lt
  · apply Nat.mul_le_mul_left
    rw [mul_assoc] at hs
    omega
  apply Nat.mul_lt_mul_of_pos_left _ hτ
  apply lt_of_lt_of_le _ (Nat.le_add_right ..)
  apply Nat.add_lt_add_of_lt_of_le
  · apply lt_of_lt_of_le _ (Nat.le_add_right ..)
    apply Nat.lt_of_mul_lt_mul_left (a:=8)
    have h₁ := Nat.mul_le_mul_right (4*D^3) hc
    have h₂ := Nat.mul_le_mul_left (3*C*D^2) hs
    have h₃ := Nat.mul_pos (show 0<C by have := sq_pos_of_pos hδ; omega) (pow_pos hd 3)
    convert Nat.add_lt_add_of_le_of_lt (Nat.add_le_add h₁ h₂) h₃ using 1 <;> ring
  · have h : 4*δ^2*W ≤ 3*D := by rw [mul_assoc] at hs ⊢; omega
    convert Nat.mul_le_mul_left (C^2*D*W) h using 1 <;> ring

private theorem bound {q A C D W V δ τ K L n : ℕ} (hd : 0 < D) (hτ : 0 < τ)
    (hc : 2*δ^2 ≤ C) (hδ : 0 < δ) (hs : 8*δ^2*W ≤ D)
    (hD : q*D+δ^2=C*(K*τ+1)) (hK : 0 < K) (hW : q*W ≤ L*δ) (hJ : K*τ ≤ L*δ)
    (hz : q*(D+C*W) ≤ δ*A)
    (hv : V*K+(C-δ^2)*(C*δ^2*W^2)=(C-δ^2)*(D+C*W)^2)
    (he : (K*τ+1)*(D+C*W)=L*δ*D+δ^2*W)
    (hm : n ∣ L) (hn : n ∣ C^3) :
    q^3*n*K ≤ 2*C*δ^3*A^3 ∨ q^3*n ≤ 64*C^4*(K*τ)^2*τ*(L*δ) := by
  have hdom := dominate (V:=V) hd hτ hc hδ hs
  have eq := coincide hv hc he hm hn
  have hlo : n ≤ V*(D+C*W)+τ*(C*D^3 + C*δ^4*D*W^2 + 3*C^2*D^2*W + C^2*δ^4*W^3) := by
    by_contra! ht
    exact hdom.ne' (eq.eq_of_lt_of_lt ht (hdom.trans ht))
  have hv' : V*K ≤ C*(D+C*W)^2 := by
    exact le_trans (Nat.le_add_right ..) (hv.le.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  have hl : q^3*(V*(D+C*W))*K ≤ C*δ^3*A^3 := by
    calc
      _ = q^3*(V*K)*(D+C*W) := by ring
      _ ≤ q^3*(C*(D+C*W)^2)*(D+C*W) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv')
      _ = C*(q*(D+C*W))^3 := by ring
      _ ≤ C*(δ*A)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)
      _ = _ := by ring
  have hr : q^3*(τ*(C*D^3 + C*δ^4*D*W^2 + 3*C^2*D^2*W + C^2*δ^4*W^3)) ≤
      32*C^4*(K*τ)^2*τ*(L*δ) := by
    have hwt : δ^2*W ≤ D := by rw [mul_assoc] at hs; omega
    have hD' : q*D ≤ C*(2*(K*τ)) := by
      have hk := Nat.mul_pos hK hτ
      have := Nat.mul_le_mul_left C (show K*τ+1 ≤ 2*(K*τ) by omega)
      omega
    have hwt' := Nat.pow_le_pow_left hwt 2
    have hsecond := Nat.mul_le_mul_left (C*D) hwt'
    have hfourth := Nat.mul_le_mul_left (C^2*W) hwt'
    have hdd : C*D^3 + C*δ^4*D*W^2 + 3*C^2*D^2*W + C^2*δ^4*W^3 ≤
        2*C*D^2*(D+2*C*W) := by
      convert Nat.add_le_add (Nat.add_le_add hsecond hfourth)
        (le_refl (C*D^3 + 3*C^2*D^2*W)) using 1 <;> ring
    have hq : q*(D+2*C*W) ≤ 4*C*(L*δ) := by
      have hj := Nat.mul_le_mul_left C (Nat.mul_le_mul_left 2 hJ)
      have := Nat.mul_le_mul_left (2*C) hW
      rw [mul_add,mul_left_comm q (2*C)]
      linarith only [hD',this,hj]
    calc
      _ ≤ q^3*(τ*(2*C*D^2*(D+2*C*W))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdd)
      _ = 2*τ*C*(q*D)^2*(q*(D+2*C*W)) := by ring
      _ ≤ 2*τ*C*(C*(2*(K*τ)))^2*(4*C*(L*δ)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD' _)) hq
      _ = _ := by ring
  by_cases h : n ≤ 2*(V*(D+C*W))
  · left
    calc
      _ ≤ q^3*(2*(V*(D+C*W)))*K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = 2*(q^3*(V*(D+C*W))*K) := by ring
      _ ≤ 2*(C*δ^3*A^3) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  · right
    have h' : n ≤ 2*(τ*(C*D^3+C*δ^4*D*W^2 + 3*C^2*D^2*W + C^2*δ^4*W^3)) := by omega
    calc
      _ ≤ q^3*(2*(τ*(C*D^3+C*δ^4*D*W^2 + 3*C^2*D^2*W + C^2*δ^4*W^3))) := Nat.mul_le_mul_left _ h'
      _ = 2*(q^3*(τ*(C*D^3+C*δ^4*D*W^2 + 3*C^2*D^2*W + C^2*δ^4*W^3))) := by ring
      _ ≤ 2*(32*C^4*(K*τ)^2*τ*(L*δ)) := Nat.mul_le_mul_left _ hr
      _ = _ := by ring


private theorem normalize {q A B P L C K δ τ : ℕ} (hP : P=L*A)
    (hC : C*L=A) (hK : P=K*B+1) (hl : 0 < L) (hc : 0 < C) (hp : P ≤ 2*K*B)
    (h : q^3*min L (C^3)*K ≤ 2*C*δ^3*A^3 ∨ q^3*min L (C^3) ≤ 64*C^4*(K*τ)^2*τ*(L*δ)) :
    A*P^3*q^3 ≤ 4*max (A^7) (P^4)*B*δ^3 ∨
    P^2*q^3*B^2 ≤ 64*A*max (A^7) (P^4)*τ^3*δ := by
  have hk : K*B ≤ P := by omega
  have hm : 0 < min L (C^3) := lt_min hl (pow_pos hc _)
  have hs : C*A^4*P^2 ≤ min L (C^3)*max (A^7) (P^4) := by
    rcases le_total L (C^3) with h₁|h₁
    · rw [min_eq_left h₁]
      calc
        _ = L*A^7 := by rw [hP,← hC]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left ..)
    · rw [min_eq_right h₁]
      calc
        _ = C^3*P^4 := by rw [hP,← hC]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right ..)
  rcases h with h|h
  · left
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = (A*P^2*q^3*min L (C^3))*P := by ring
      _ ≤ (A*P^2*q^3*min L (C^3))*(2*K*B) := Nat.mul_le_mul_left _ hp
      _ = (q^3*min L (C^3)*K)*(2*A*P^2*B) := by ring
      _ ≤ (2*C*δ^3*A^3)*(2*A*P^2*B) := Nat.mul_le_mul_right _ h
      _ = (C*A^4*P^2)*(4*B*δ^3) := by ring
      _ ≤ (min L (C^3)*max (A^7) (P^4))*(4*B*δ^3) := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  · right
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = (q^3*min L (C^3))*(P^2*B^2) := by ring
      _ ≤ 64*C^4*(K*τ)^2*τ*(L*δ)*(P^2*B^2) := Nat.mul_le_mul_right _ h
      _ = (64*C^4*τ^3*L*δ*P^2)*(K*B)^2 := by simp only [mul_pow]; ring
      _ ≤ (64*C^4*τ^3*L*δ*P^2)*P^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
      _ = (C*A^4*P^2)*(64*A*τ^3*δ) := by rw [hP,← hC]; ring
      _ ≤ (min L (C^3)*max (A^7) (P^4))*(64*A*τ^3*δ) := Nat.mul_le_mul_right _ hs
      _ = _ := by ring


private theorem compare {A L C t u : ℕ} (ha : A=2^t) (hl : L=2^u) (hC : C*L=A) :
    L ∣ C^3 ∨ C^3 ∣ L := by
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show C ∣ 2^t from ⟨L,ha.symm.trans hC.symm⟩)
  rw [hl,hr,← pow_mul]
  rcases le_total u (r*3) with h|h
  · exact Or.inl (pow_dvd_pow _ h)
  · exact Or.inr (pow_dvd_pow _ h)



private theorem transfer {q A B P L K δ τ t u Z Y : ℕ} (hq : 0 < q) (hA : A=2^t)
    (hL : L=2^u) (hP : P=L*A) (hK : P=K*B+1) (hδ : 0 < δ) (hτ : 0 < τ)
    (ha : A=q*Z+δ) (hb : B=q*Y+τ) (hlk : 1 < L) (hB : A*τ < B)
    (hsmall : 2*P*δ^2 ≤ A^2) (hbig : 16*P*B*δ^3 < A^3*τ) :
    A*P^3*q^3 ≤ 4*max (A^7) (P^4)*B*δ^3 ∨
    P^2*q^3*B^2 ≤ 64*A*max (A^7) (P^4)*τ^3*δ := by
  have ha' : 0 < A := by omega
  have hb' : 0 < B := by omega
  have hl : 0 < L := by omega
  have hk : 0 < K := by
    by_contra! h
    rw [show K=0 by omega,zero_mul] at hK
    have := Nat.le_mul_of_pos_right L ha'
    omega
  have hp : P ≤ 2*K*B := by
    rw [mul_assoc]
    have := Nat.mul_pos hk hb'
    omega
  have hδ1 : 1 ≤ 2*δ^2 := by have := sq_pos_of_pos hδ; omega
  have hla : L*(2*δ^2) ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ ha'
    rw [show L*(2*δ^2)*A=2*(L*A)*δ^2 by ring,← hP,← sq]
    exact hsmall
  have hla' : L ≤ A := (Nat.le_mul_of_pos_right _ hδ1).trans hla
  have hl' : u ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by rwa [← hL,← hA])
  obtain ⟨C,hc⟩ : L ∣ A := by rw [hL,hA]; exact pow_dvd_pow _ hl'
  have hC : C*L=A := (mul_comm ..).trans hc.symm
  have hcd : 2*δ^2 ≤ C := Nat.le_of_mul_le_mul_left (by rwa [← hc]) hl
  have hc' : 0 < C := by omega
  have hkt : K*τ < L := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    calc
      _ = K*B*τ := by ring
      _ ≤ P*τ := Nat.mul_le_mul_right _ (by omega)
      _ = L*(A*τ) := by rw [hP,mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_left hB hl
  have he : K*τ+1 ≤ L*δ := hkt.trans_le (Nat.le_mul_of_pos_right _ hδ)
  have hd : δ^2 < C*(K*τ+1) := by rw [mul_add,mul_one]; omega
  obtain ⟨W,D,hD,hw,hd',hT,hS⟩ := lift hq ha hb (hP.symm.trans hK) hC he hd
  have hW : q*W ≤ L*δ := by omega
  have hs : 8*δ^2*W ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ hq
    calc
      _ = 8*δ^2*(q*W) := by ring
      _ ≤ 8*δ^2*(L*δ) := Nat.mul_le_mul_left _ hW
      _ ≤ C*(K*τ) := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*A*B by positivity)
        calc
          _ = 16*P*B*δ^3 := by rw [hP]; ring
          _ ≤ A^3*τ := hbig.le
          _ = P*(C*A*τ) := by rw [hP,← hC]; ring
          _ ≤ (2*K*B)*(C*A*τ) := Nat.mul_le_mul_right _ hp
          _ = _ := by ring
      _ ≤ _ := by rw [mul_add,mul_one] at hd'; omega
  have hp' : C*L^2=P := by rw [hP,← hC]; ring
  have he' : (K*τ+1)*(D+C*W)=L*δ*D+δ^2*W := by
    rw [hT]
    calc
      _ = δ*(Z*(K*τ+1)) := by ring
      _ = _ := by rw [← hS]; ring
  obtain ⟨V,hv⟩ := secondary (show K ∣ C*L^2-1 by rw [hp',hK,Nat.add_sub_cancel]; exact dvd_mul_right ..)
    (by rw [hp']; omega) hcd he'
  have hz : q*(D+C*W) ≤ δ*A := by
    rw [hT,mul_left_comm,ha]
    exact Nat.mul_le_mul_left _ (by omega)
  have hm : min L (C^3) ∣ L ∧ min L (C^3) ∣ C^3 := by
    rcases compare hA hL hC with h|h
    · rw [min_eq_left (Nat.le_of_dvd (pow_pos hc' _) h)]
      exact ⟨dvd_rfl,h⟩
    · rw [min_eq_right (Nat.le_of_dvd hl h)]
      exact ⟨h,dvd_rfl⟩
  exact normalize hP hC hK hl hc' hp
    (bound hD hτ hcd hδ hs hd' hk hW (by omega) hz hv he' hm.1 hm.2)

/-- A restriction on the two earlier increments, independent of the primality
or factorization of either index. -/
theorem mixed {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (hu : a (3*m)=a (3*m-1)+1) (hv : IsPrimePow (a (3*m))) :
    let A := a m
    let P := a (3*m)
    let Q := a ((m-1)/2)
    let B := a ((3*m-1)/2)
    let δ := A-a (m-1)
    let τ := B-a ((3*m-1)/2-1)
    A^2 < 2*P*δ^2 ∨ B ≤ A*τ ∨ A^3*τ ≤ 16*P*B*δ^3 ∨
    A*P^3*Q^3 ≤ 4*max (A^7) (P^4)*B*δ^3 ∨
    P^2*Q^3*B^2 ≤ 64*A*max (A^7) (P^4)*τ^3*δ := by
  obtain ⟨d',hd'⟩ := ho
  let d := (m-1)/2
  let b := (3*m-1)/2
  let A := a m
  let B := a b
  let P := a (3*m)
  let δ := A-a (m-1)
  let τ := B-a (b-1)
  let Q := a d
  change A^2 < 2*P*δ^2 ∨ B ≤ A*τ ∨ A^3*τ ≤ 16*P*B*δ^3 ∨
    A*P^3*Q^3 ≤ 4*max (A^7) (P^4)*B*δ^3 ∨
    P^2*Q^3*B^2 ≤ 64*A*max (A^7) (P^4)*τ^3*δ
  by_cases hsm : A^2 < 2*P*δ^2
  · exact Or.inl hsm
  right
  by_cases hB : B ≤ A*τ
  · exact Or.inl hB
  right
  by_cases hbig : A^3*τ ≤ 16*P*B*δ^3
  · exact Or.inl hbig
  right
  have hd : m-1=2*d := by unfold d; omega
  have hb' : 3*m-1=2*b := by unfold b; omega
  have hB' : B-τ = a (b-1) :=
    Nat.sub_sub_self (A211384Prefix.increasing (show b-1 < b by omega)).le
  have hτ : 0 < τ := Nat.sub_pos_of_lt (A211384Prefix.increasing (show b-1 < b by omega))
  have htB : τ < B := Nat.sub_lt (positive b (by omega)) (positive _ (by omega))
  have hδ₀ : 0 < δ := Nat.sub_pos_of_lt (A211384Prefix.increasing (show m-1 < m by omega))
  have hδ : δ < A := Nat.sub_lt (positive m (by omega)) (positive _ (by omega))
  have hδ' : A-δ = a (m-1) :=
    Nat.sub_sub_self (A211384Prefix.increasing (show m-1 < m by omega)).le
  obtain ⟨v,hv⟩ := prime_power_at_multiple_of_three (dvd_mul_right ..) hv
  have hA0 : A ∣ 2^v := by rw [hv]; exact term_dvd (dvd_mul_left ..)
  obtain ⟨t,ht,hA⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hA0
  let L := 2^(v-t)
  have hP : P=L*A := by unfold P L; rw [← hv,hA,← pow_add,Nat.sub_add_cancel ht]
  obtain ⟨K,hK⟩ := term_dvd (show b ∣ 2*b from dvd_mul_left ..)
  rw [mul_comm (a b) K] at hK
  have hK' : P=K*B+1 := by unfold P B; rw [hu,hb',hK]

  have hQ : 0 < Q := positive d (by omega)
  have hl : 1 < L := by
    by_contra! h
    have := Nat.mul_le_mul_right A h
    rw [one_mul] at this
    have hAP : A < P := A211384Prefix.increasing (show m < 3*m by omega)
    omega
  obtain ⟨Z,hZ⟩ : Q ∣ A-δ := by rw [hδ']; exact term_dvd ⟨2,by omega⟩
  obtain ⟨Y,hY⟩ : Q ∣ B-τ := by rw [hB']; exact term_dvd ⟨3,by omega⟩
  exact transfer hQ hA (show L=2^(v-t) from rfl) hP hK' hδ₀ hτ
    (show A=Q*Z+δ by omega) (show B=Q*Y+τ by omega) hl
    (lt_of_not_ge hB) (le_of_not_gt hsm) (lt_of_not_ge hbig)

end A211384MixedModulus
