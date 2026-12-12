import A211384Pairs

/-!
# A common divisor of two earlier terms in A211384

At an odd multiple n = 3m, put d = (m-1)/2, b = (n-1)/2.
The indices just before m and b are 2d and 3d. A unit increment at n
therefore gives two congruences modulo a d. They can be combined
because the terms at n and m are powers of the same prime.
-/

namespace A211384Products
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

private theorem cancel_even {Z C W D k : ℕ} (h : Z ∣ D + C*W) (hk : Even k) :
    D^k ≡ C^k * W^k [MOD Z] := by
  have h' := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, Nat.cast_mul] at h'
  have he : (D : ZMod Z) = -((C : ZMod Z) * (W : ZMod Z)) := eq_neg_of_add_eq_zero_left h'
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [he,hk.neg_pow,mul_pow]

private theorem cancel_odd {Z C W D k : ℕ} (h : Z ∣ D + C*W) (hk : Odd k) :
    Z ∣ D^k + C^k * W^k := by
  have h' := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, Nat.cast_mul] at h'
  have he : (D : ZMod Z) = -((C : ZMod Z) * (W : ZMod Z)) := eq_neg_of_add_eq_zero_left h'
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [he,hk.neg_pow,mul_pow,neg_add_cancel]

private theorem merge_even {A B Z δ x y : ℕ} (hA : A ≡ δ [MOD Z])
    (ha : 0 < A) (hb : 0 < B) (hxy : x ≡ B*y [MOD Z]) (hd : A ∣ B ∨ B ∣ A) :
    A*x ≡ δ*B*y [MOD Z * min A B] := by
  rcases hd with ⟨r,hr⟩|⟨r,hr⟩
  · rw [min_eq_left (Nat.le_of_dvd hb ⟨r,hr⟩),hr,mul_comm Z A,
      show δ*(A*r)*y = A*(δ*(r*y)) by ring]
    rw [hr,mul_assoc] at hxy
    exact Nat.ModEq.mul_left' A (hxy.trans (hA.mul_right _))
  · rw [min_eq_right (Nat.le_of_dvd ha ⟨r,hr⟩),hr,mul_comm Z B,
      mul_assoc,show δ*B*y=B*(δ*y) by ring]
    rw [hr] at hA
    apply Nat.ModEq.mul_left' B
    have hm := hxy.mul_left r
    rw [← mul_assoc, mul_comm r B] at hm
    exact hm.trans (hA.mul_right y)


private theorem merge_odd {A B Z δ x y : ℕ} (hA : A ≡ δ [MOD Z])
    (ha : 0 < A) (hb : 0 < B) (hxy : Z ∣ x + B*y) (hd : A ∣ B ∨ B ∣ A) :
    Z * min A B ∣ A*x + δ*B*y := by
  rcases hd with ⟨r,hr⟩|⟨r,hr⟩
  · rw [min_eq_left (Nat.le_of_dvd hb ⟨r,hr⟩),hr,mul_comm Z A,
      show A*x+δ*(A*r)*y = A*(x+δ*(r*y)) by ring]
    rw [hr,mul_assoc] at hxy
    exact Nat.mul_dvd_mul_left A ((((hA.mul_right (r*y)).add_left x).dvd_iff dvd_rfl).mp hxy)
  · rw [min_eq_right (Nat.le_of_dvd ha ⟨r,hr⟩),hr,mul_comm Z B,
      show B*r*x+δ*B*y=B*(r*x+δ*y) by ring]
    rw [hr] at hA
    apply Nat.mul_dvd_mul_left B
    have hm := dvd_mul_of_dvd_right hxy r
    rw [mul_add,← mul_assoc r B, mul_comm r B] at hm
    exact (((hA.mul_right y).add_left (r*x)).dvd_iff dvd_rfl).mp hm

private theorem merge_even_le {A C Z δ D W k : ℕ} (hA : A ≡ δ [MOD Z]) (ha : 0 < A)
    (hc : 0 < C) (h : Z ∣ D+C*W) (hd : A ∣ C^k ∨ C^k ∣ A) (he : Even k)
    (hlt : δ*C^k*W^k < A*D^k) :
    Z * min A (C^k) ≤ A*D^k := by
  have hm := merge_even hA ha (pow_pos hc k) (cancel_even h he) hd
  by_contra! hl
  exact hlt.ne' (hm.eq_of_lt_of_lt hl (hlt.trans hl))

/-- The identities qZ = A−δ and qW = Lδ−E force Z to divide D+CW
where C = A/L and qD = CE−δ². No cancellation by q modulo Z is needed. -/
private theorem lift {A C L q δ E : ℕ} (hq : 0 < q) (hl : C*L=A)
    (ha : δ < A) (he : E ≤ L*δ) (hc : δ^2 ≤ C*E)
    (hd : q ∣ A-δ) (hw : q ∣ L*δ-E) :
    ∃ Z W D : ℕ, q*Z = A-δ ∧ q*W = L*δ-E ∧ q*D = C*E-δ^2 ∧
      A ≡ δ [MOD Z] ∧ Z ∣ D+C*W := by
  obtain ⟨Z,hz⟩ := hd
  obtain ⟨W,hw⟩ := hw
  have hz' : q*Z+δ=A := by omega
  have hw' : q*W+E=L*δ := by omega
  have h : q*(δ*Z)+δ^2=q*(C*W)+C*E := by
    calc
      _ = (q*Z+δ)*δ := by ring
      _ = C*(q*W+E) := by rw [hz',hw',← hl,mul_assoc]
      _ = _ := by ring
  have hle : C*W ≤ δ*Z := Nat.le_of_mul_le_mul_left (by omega) hq
  let D := δ*Z-C*W
  have hd' : q*D=C*E-δ^2 := by unfold D; rw [Nat.mul_sub]; omega
  refine ⟨Z,W,D,hz.symm,hw.symm,hd',?_,?_⟩
  · exact ((Nat.modEq_iff_dvd' ha.le).mpr ⟨q,hz.trans (mul_comm ..)⟩).symm
  · unfold D
    rw [Nat.sub_add_cancel hle]
    exact dvd_mul_left ..


/-- For odd k the two terms add, so the lower bound does not
require an ordering between them. -/
private theorem odd_le {A C Z δ D W k : ℕ} (hA : A ≡ δ [MOD Z]) (ha : 0 < A)
    (hc : 0 < C) (h : Z ∣ D+C*W) (hd : A ∣ C^k ∨ C^k ∣ A) (ho : Odd k) (hD : 0 < D) :
    Z * min A (C^k) ≤ A*D^k + δ*C^k*W^k := by
  apply Nat.le_of_dvd _ (merge_odd hA ha (pow_pos hc k) (cancel_odd h ho) hd)
  exact Nat.add_pos_left (Nat.mul_pos ha (pow_pos hD k)) _

private theorem scale {A C q Z δ D W k : ℕ} (hz : q*Z=A-δ)
    (hi : Z * min A (C^k) ≤ A*D^k + δ*C^k*W^k) (hk : 0 < k) :
    (A-δ)*q^(k-1)*min A (C^k) ≤ A*(q*D)^k + δ*C^k*(q*W)^k := by
  calc
    _ = q^k*(Z*min A (C^k)) := by
      rw [← hz, show q^k=q^(k-1)*q by rw [← pow_succ,Nat.sub_add_cancel hk]]
      ring
    _ ≤ q^k*(A*D^k + δ*C^k*W^k) := Nat.mul_le_mul_left _ hi
    _ = _ := by rw [mul_pow,mul_pow]; ring

/-- If A and L are powers of two, C = A/L is also a power of two.
The smaller of C^k and A therefore divides the larger. -/
private theorem compare {A L C t : ℕ} (ha : A = 2^t) (hl : C*L=A)
    (k : ℕ) : A ∣ C^k ∨ C^k ∣ A := by
  have h : C ∣ 2^t := ⟨L,ha.symm.trans hl.symm⟩
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  rw [ha,hu,← pow_mul]
  rcases le_total t (u*k) with h|h
  · exact Or.inl (pow_dvd_pow _ h)
  · exact Or.inr (pow_dvd_pow _ h)

theorem odd_bound {A L C t q δ E k : ℕ} (ha : A=2^t) (hl : C*L=A)
    (hq : 0 < q) (hδ : δ < A) (he : E ≤ L*δ) (hc : δ^2 < C*E)
    (hd : q ∣ A-δ) (hw : q ∣ L*δ-E) (ho : Odd k) :
    (A-δ)*q^(k-1)*min A (C^k) ≤ A*(C*E-δ^2)^k + δ*C^k*(L*δ-E)^k := by
  have hA : 0 < A := by omega
  have hC : 0 < C := Nat.pos_of_mul_pos_right (show 0 < C*L by omega)
  obtain ⟨Z,W,D,hz,hw',hd',ha',hx⟩ := lift hq hl hδ he hc.le hd hw
  have hD : 0 < D := Nat.pos_of_mul_pos_left (show 0 < q*D by omega)
  have hi := odd_le ha' hA hC hx (compare ha hl k) ho hD
  have hs := scale hz hi ho.pos
  rwa [hd',hw'] at hs

theorem even_bound {A L C t q δ E k : ℕ} (ha : A=2^t) (hl : C*L=A)
    (hq : 0 < q) (hδ : δ < A) (he : E ≤ L*δ) (hc : δ^2 ≤ C*E)
    (hd : q ∣ A-δ) (hw : q ∣ L*δ-E) (hk : 0 < k) (hev : Even k)
    (hlt : δ*C^k*(L*δ-E)^k < A*(C*E-δ^2)^k) :
    (A-δ)*q^(k-1)*min A (C^k) ≤ A*(C*E-δ^2)^k := by
  have hA : 0 < A := by omega
  have hC : 0 < C := Nat.pos_of_mul_pos_right (show 0 < C*L by omega)
  obtain ⟨Z,W,D,hz,hw',hd',ha',hx⟩ := lift hq hl hδ he hc hd hw
  have hlt' : δ*C^k*W^k < A*D^k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q^k)
    rw [← hd',← hw',mul_pow,mul_pow] at hlt
    convert hlt using 1 <;> ring
  have hi := merge_even_le ha' hA hC hx (compare ha hl k) hev hlt'
  calc
    _ = q^k*(Z*min A (C^k)) := by
      rw [← hz, show q^k=q^(k-1)*q by rw [← pow_succ,Nat.sub_add_cancel hk]]
      ring
    _ ≤ q^k*(A*D^k) := Nat.mul_le_mul_left _ hi
    _ = _ := by rw [← hd',mul_pow]; ring


private theorem gap_small {A B δ k : ℕ} (hab : A ≤ B)
    (hd : 0 < δ) (hδ : δ < A) (hk : 0 < k)
    (h : (2*B)^k * δ^(k+1) < A^(k+1)) :
    2*B*δ^2 < A^2 ∧ 2*δ < A := by
  have h1 : 2*B*δ^2 < A^2 := by
    by_contra! hb
    have hle := Nat.pow_le_pow_left hb k
    have hlo : (2*B*δ^2)^k < (A^2)^k := by
      calc
        _ = ((2*B)^k * δ^(k+1)) * δ^(k-1) := by
          rw [mul_pow,← pow_mul,mul_assoc,← pow_add,show k+1+(k-1)=2*k by omega]
        _ < A^(k+1)*δ^(k-1) := Nat.mul_lt_mul_of_pos_right h (pow_pos hd _)
        _ ≤ A^(k+1)*A^(k-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ.le _)
        _ = _ := by rw [← pow_add,← pow_mul,show k+1+(k-1)=2*k by omega]
    exact hle.not_gt hlo
  refine ⟨h1, Nat.lt_of_mul_lt_mul_right (a:=A) ?_⟩
  calc
    _ ≤ 2*δ^2*B := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by
      simpa using Nat.pow_le_pow_right hd (by decide : 1 ≤ 2))) hab
    _ = 2*B*δ^2 := by ring
    _ < _ := by simpa only [sq] using h1

private theorem separated {A B C L δ E k : ℕ} (ha : 0 < A) (hl : C*L=A) (hs : 2*B*δ^2 < A^2) (hB : A ≤ B)
    (hE : A^2 ≤ C*E*B) (h : (2*B)^k * δ^(k+1) < A^(k+1)) :
    δ^2 < C*E ∧ δ*C^k*(L*δ-E)^k < A*(C*E-δ^2)^k := by
  have hb : 0 < B := by omega
  have hd : 2*δ^2 < C*E := Nat.lt_of_mul_lt_mul_right (a:=B) (by
    rw [show 2*δ^2*B=2*B*δ^2 by ring]
    exact hs.trans_le hE)
  have hbig : A^2 < 2*B*(C*E-δ^2) := by
    have hh := Nat.mul_lt_mul_of_pos_right (show C*E < 2*(C*E-δ^2) by omega) hb
    rw [show 2*B*(C*E-δ^2)=2*(C*E-δ^2)*B by ring]
    exact hE.trans_lt hh
  refine ⟨by omega,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=(2*B)^k)
  calc
    _ ≤ (2*B)^k * (δ*C^k*(L*δ)^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ..) k))
    _ = ((2*B)^k * δ^(k+1))*A^k := by rw [← hl,pow_succ,mul_pow,mul_pow]; ring
    _ < A^(k+1)*A^k := Nat.mul_lt_mul_of_pos_right h (pow_pos ha _)
    _ = A*(A^2)^k := by rw [pow_succ,← pow_mul,mul_comm 2 k,pow_mul]; ring
    _ ≤ A*(2*B*(C*E-δ^2))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbig.le _)
    _ = _ := by rw [mul_pow]; ring

private theorem combined_bound {A C L t q δ E k : ℕ} (ha : A=2^t) (hl : C*L=A)
    (hq : 0 < q) (hδ : 2*δ < A) (he : E ≤ L*δ) (hc : δ^2 < C*E)
    (hd : q ∣ A-δ) (hw : q ∣ L*δ-E) (hk : 0 < k)
    (hlt : δ*C^k*(L*δ-E)^k < A*(C*E-δ^2)^k) :
    q^(k-1)*min A (C^k) ≤ 4*(C*E)^k := by
  have hi : (A-δ)*q^(k-1)*min A (C^k) ≤ 2*(A*(C*E-δ^2)^k) := by
    rcases Nat.even_or_odd k with hev|ho
    · have h := even_bound ha hl hq (by omega) he hc.le hd hw hk hev hlt
      omega
    · have h := odd_bound ha hl hq (by omega) he hc hd hw ho
      omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A by omega)
  calc
    _ ≤ 2*(A-δ)*(q^(k-1)*min A (C^k)) := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((A-δ)*q^(k-1)*min A (C^k)) := by ring
    _ ≤ 2*(2*(A*(C*E-δ^2)^k)) := Nat.mul_le_mul_left _ hi
    _ ≤ 2*(2*(A*(C*E)^k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ..) k)))
    _ = _ := by ring


private theorem clear_factor {A C P B E τ q k : ℕ} (ha : 0 < A) (hc : 0 < C)
    (hk : 0 < k) (hp : C*P=A^2) (hb : E*B ≤ 2*τ*P)
    (hi : q^(k-1)*min A (C^k) ≤ 4*(C*E)^k) :
    q^(k-1)*B^k ≤ 4*(2*τ)^k*max (A^(2*k-1)) (P^k) := by
  have hu := Nat.mul_le_mul_right (B^k) hi
  have hbig : 4*(C*E)^k*B^k ≤ 4*(2*τ)^k * A^(2*k) := by
    calc
      _ = 4*(C*(E*B))^k := by rw [← mul_assoc C E B,mul_pow]; ring
      _ ≤ 4*(C*(2*τ*P))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) k)
      _ = _ := by rw [show C*(2*τ*P) = 2*τ*A^2 by rw [← hp]; ring, mul_pow, pow_mul]; ring
  rcases le_total A (C^k) with h|h
  · rw [min_eq_left h] at hu
    apply Nat.le_of_mul_le_mul_right _ ha
    calc
      _ = q^(k-1)*A*B^k := by ring
      _ ≤ 4*(2*τ)^k * A^(2*k) := hu.trans hbig
      _ = 4*(2*τ)^k * A^(2*k-1)*A := by
        rw [mul_assoc (4*(2*τ)^k),← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left ..))
  · rw [min_eq_right h] at hu
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hc k)
    calc
      _ = q^(k-1)*C^k*B^k := by ring
      _ ≤ 4*(C*E)^k*B^k := hu
      _ = 4*(E*B)^k*C^k := by rw [mul_pow,mul_pow]; ring
      _ ≤ 4*(2*τ*P)^k*C^k := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb k))
      _ = 4*(2*τ)^k*P^k*C^k := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right ..))

private theorem small_q {A P B E τ q k : ℕ}
    (hq : q ≤ E) (hE : 0 < E) (hb : E*B ≤ 2*τ*P) :
    q^(k-1)*B^k ≤ 4*(2*τ)^k*max (A^(2*k-1)) (P^k) := by
  calc
    _ ≤ E^k*B^k := Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right hE (Nat.sub_le ..)))
    _ = (E*B)^k := (mul_pow ..).symm
    _ ≤ (2*τ*P)^k := Nat.pow_le_pow_left hb _
    _ ≤ 4*(2*τ)^k*P^k := by rw [mul_pow]; nlinarith [Nat.zero_le ((2*τ)^k*P^k)]
    _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right ..)

private theorem large_L {A L P B q E δ : ℕ} (hP : P=L*A) (hB : 0 < L)
    (hbig : A ∣ L) (hE : P ≤ E*B) (hδ : 2*B*δ^2 < A^2)
    (hd : A ≡ δ [MOD q]) (hw : L*δ ≡ E [MOD q]) : q ≤ E := by
  obtain ⟨R,hR⟩ := hbig
  have hr : 0 < R := by
    by_contra! hz
    rw [show R = 0 by omega,mul_zero] at hR
    omega
  have hlt : R*δ^2 < E := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    calc
      _ = R*(B*δ^2) := by ring
      _ < R*(A^2) := Nat.mul_lt_mul_of_pos_left (by
        rw [mul_assoc] at hδ
        omega) hr
      _ = P := by rw [hP,hR]; ring
      _ ≤ _ := hE
  have hm : R*δ^2 ≡ E [MOD q] := by
    have hh := (hd.symm.mul_right R).mul_right δ
    rw [show δ*R*δ=R*δ^2 by ring,← hR] at hh
    exact hh.trans hw
  exact (Nat.le_of_dvd (by omega : 0 < E-R*δ^2)
    ((Nat.modEq_iff_dvd' hlt.le).mp hm)).trans (Nat.sub_le ..)

/-- A two-case obstruction at every exponent k. For any given data
one may choose k to make the right-hand side smallest relative to q^(k-1)*B^k. -/
theorem common_bound {A P B L q E δ τ t u k : ℕ} (ha : A=2^t) (hl : L=2^u)
    (hp : P=L*A) (hab : A ≤ B) (hq : 0 < q)
    (hd : 0 < δ) (hδ : δ < A) (he : P ≤ E*B) (hb : E*B ≤ 2*τ*P)
    (hdv : q ∣ A-δ) (hw : L*δ ≡ E [MOD q]) (hk : 0 < k) :
    A^(k+1) ≤ (2*B)^k * δ^(k+1) ∨
    q^(k-1)*B^k ≤ 4*(2*τ)^k*max (A^(2*k-1)) (P^k) := by
  by_cases h : A^(k+1) ≤ (2*B)^k * δ^(k+1)
  · exact Or.inl h
  right
  have hA : 0 < A := by omega
  have hL : 0 < L := by rw [hl]; positivity
  have hP : 0 < P := by rw [hp]; positivity
  have hE : 0 < E := Nat.pos_of_mul_pos_right (show 0 < E*B by omega)
  have hs := gap_small hab hd hδ hk (lt_of_not_ge h)
  by_cases hlt : L*δ < E
  · have hq' := Nat.le_of_dvd (by omega : 0 < E-L*δ) ((Nat.modEq_iff_dvd' hlt.le).mp hw)
    exact small_q (by omega) hE hb
  rcases le_total t u with ht|ht
  · have hbig : A ∣ L := by rw [ha,hl]; exact pow_dvd_pow _ ht
    have had : A ≡ δ [MOD q] := ((Nat.modEq_iff_dvd' hδ.le).mpr hdv).symm
    exact small_q (large_L hp hL hbig he hs.1 had hw) hE hb
  · have hsmall : L ∣ A := by rw [ha,hl]; exact pow_dvd_pow _ ht
    obtain ⟨C,hC⟩ := hsmall
    have hcp : C*L=A := (mul_comm ..).trans hC.symm
    have hc : 0 < C := Nat.pos_of_mul_pos_right (show 0 < C*L by omega)
    have hcp' : C*P=A^2 := by rw [hp,← mul_assoc,hcp,sq]
    have hE' : A^2 ≤ C*E*B := by rw [← hcp',mul_assoc]; exact Nat.mul_le_mul_left C he
    have hse := separated hA hcp hs.1 hab hE' (lt_of_not_ge h)
    have hle := le_of_not_gt hlt
    have hm := (Nat.modEq_iff_dvd' hle).mp hw.symm
    have hi := combined_bound ha hcp hq hs.2 hle hse.1 hdv hm hk hse.2
    exact clear_factor hA hc hk hcp' hb hi


/-- The largest proper divisor of m controls the whole increment once
a(m) is a power of two. Its term contains all the smaller divisor terms. -/
theorem small_increment {m t : ℕ} (hm : 3 ≤ m) (ha : a m = 2^t) :
    a m - a (m-1) ≤ a (m / m.minFac) := by
  have hmin := Nat.minFac_prime (show m ≠ 1 by omega)
  have hd := Nat.div_dvd_of_dvd (Nat.minFac_dvd m)
  have hh := term_dvd hd
  rw [ha] at hh
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hh
  have hl : modulus m ∣ a (m / m.minFac) := by
    apply A211384Prefix.lcm_dvd_of_cofactors _ (by omega)
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpm := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le hpd
    have hpp := term_dvd (Nat.div_dvd_of_dvd hpd)
    rw [ha] at hpp
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpp
    have hle := A211384Prefix.increasing.monotone
      (Nat.div_le_div_left (a:=m) hpm hmin.pos)
    rw [hu,hv] at hle ⊢
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hle)
  have hp : 0 < a (m / m.minFac) := by rw [hu]; positivity
  have := Nat.le_of_dvd hp hl
  have := step_bound m hm
  omega

def inc (i : ℕ) := a i - a (i-1)

private theorem inc_pos {i : ℕ} (hi : 1 ≤ i) : 0 < inc i := by
  have := A211384Prefix.increasing (show i-1 < i by omega)
  unfold inc
  omega

private theorem inc_lt {i : ℕ} (hi : 2 ≤ i) : inc i < a i := by
  have := positive (i-1) (by omega)
  have := positive i (by omega)
  unfold inc
  omega

private theorem pred_mod {i q : ℕ} (hi : 1 ≤ i) (hd : q ∣ a (i-1)) :
    a i ≡ inc i [MOD q] := by
  have := A211384Prefix.increasing (show i-1 < i by omega)
  unfold inc
  apply ((Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr ?_).symm
  rwa [Nat.sub_sub_self this.le]

/-- Every unit-increment counterexample at an odd multiple of three
must satisfy this alternative for *each* positive integer k. Only
indices smaller than 3m occur after replacing a(3m) by a(3m−1)+1. -/
theorem triple {m k : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (hu : a (3*m)=a (3*m-1)+1) (hp : IsPrimePow (a (3*m))) (hk : 0 < k) :
    let b := (3*m-1)/2
    let d := (m-1)/2
    a m^(k+1) ≤ (2*a b)^k * a (m/m.minFac)^(k+1) ∨
      a d^(k-1)*a b^k ≤ 4*(2*inc b)^k*max (a m^(2*k-1)) (a (3*m)^k) := by
  obtain ⟨d',hd'⟩ := ho
  let d := (m-1)/2
  let b := (3*m-1)/2
  have hd : m-1=2*d := by unfold d; omega
  have hb : 3*m-1=2*b := by unfold b; omega
  have hd0 : 0 < d := by omega
  have hb1 : 1 ≤ b := by omega
  have hab := A211384Prefix.increasing.monotone (show m ≤ b by omega)
  obtain ⟨v,hv⟩ := prime_power_at_multiple_of_three (dvd_mul_right ..) hp
  have hm3 : a m ∣ 2^v := by rw [hv]; exact term_dvd (dvd_mul_left ..)
  obtain ⟨t,ht,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm3
  let L := 2^(v-t)
  have hP : a (3*m) = L*a m := by unfold L; rw [← hv, ha,← pow_add,Nat.sub_add_cancel ht]
  have ht' := term_dvd (show b ∣ 3*m-1 by rw [hb]; exact dvd_mul_left ..)
  obtain ⟨K,hK⟩ := ht'
  rw [mul_comm (a b) K] at hK
  have hK0 : 0 < K := Nat.pos_of_mul_pos_right (show 0 < K*a b by
    rw [← hK]; exact positive _ (by omega))
  let E := K*inc b+1
  have hτ := inc_pos hb1
  have hab' : a (3*m) = K*a b+1 := by rw [hu,hK]
  have hE : a (3*m) ≤ E*a b := by
    have h1 := Nat.le_mul_of_pos_right K hτ
    have h2 := Nat.mul_le_mul_right (a b) h1
    have := positive b hb1
    unfold E
    rw [Nat.add_mul,one_mul]
    omega
  have hE' : E*a b ≤ 2*inc b*a (3*m) := by
    have h1 : E ≤ 2*inc b*K := by
      have := Nat.mul_pos hK0 hτ
      unfold E
      rw [mul_assoc,mul_comm (inc b)]
      omega
    exact (Nat.mul_le_mul_right _ h1).trans (by
      rw [mul_assoc (2*inc b) K]
      exact Nat.mul_le_mul_left _ (by omega))
  have hdm : a d ∣ a (m-1) := term_dvd ⟨2,by omega⟩
  have hdb : a d ∣ a (b-1) := term_dvd ⟨3,by omega⟩
  have hw : L*inc m ≡ E [MOD a d] := by
    have h1 := (pred_mod (by omega : 1 ≤ m) hdm).symm.mul_left L
    have h2 := ((pred_mod hb1 hdb).mul_left K).add_right 1
    rw [← hP,hab'] at h1
    exact h1.trans h2
  have hdv : a d ∣ a m-inc m := by
    have hle := A211384Prefix.increasing (show m-1 < m by omega)
    unfold inc
    rwa [Nat.sub_sub_self hle.le]
  have h := common_bound ha (show L=2^(v-t) from rfl) hP hab (positive _ hd0)
    (inc_pos (by omega : 1 ≤ m)) (inc_lt (by omega)) hE hE' hdv hw hk
  exact h.imp_left fun he => he.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (small_increment hm ha) _))

end A211384Products
