import A211384Track22FiniteSquareExplicit

/-!
# Signed base expansions at a prime pair

Suppose p+1=2q with p,q prime, A=a(p²), X=a(p), K=Q₂(q−1).
If A is one more than a(p²−1), then a(q) divides A−1.
Reducing a signed base-X expansion of vA/X modulo a(q) evaluates it at
1−K. Unless K−1 divides v, the resulting integer is nonzero. This forces
the sum of the absolute values of the coefficients to be large.
-/
namespace A211384Rounding

variable {p q m r k n i j x y z u v b e : Nat}

def signedValue (x : ℤ) (l : List ℤ) := l.foldr (fun d a => d+x*a) 0
def signedWeight (l : List ℤ) := (l.map Int.natAbs).sum

private theorem signed_congr {x y : ℤ} (h : x ≡ y [ZMOD (e:ℤ)]) (l : List ℤ) :
    signedValue x l ≡ signedValue y l [ZMOD (e:ℤ)] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons d l ih => exact (Int.ModEq.refl d).add (h.mul ih)

private theorem signed_bound {x : ℤ} (hx : x.natAbs≤k) (hk : 0<k) (l : List ℤ) :
    (x*signedValue x l).natAbs ≤ k^l.length*signedWeight l := by
  induction l with
  | nil => simp [signedValue,signedWeight]
  | cons d l ih =>
    change (x*(d+x*signedValue x l)).natAbs≤_
    rw [Int.natAbs_mul,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    apply Nat.mul_le_mul hx
    change _≤k^l.length*(d.natAbs+signedWeight l)
    rw [Nat.mul_add]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos hk)) ih)

private theorem signed_remainder (l : List ℤ) (hk : 1<k)
    (hx : x+(k-1)=k*e) (hy : y ≡ 1 [MOD e]) (hv : ¬k-1∣v)
    (hr : (x:ℤ)*signedValue x l=(v:ℤ)*y) :
    e ≤ k^l.length*signedWeight l+v := by
  let z := -((k-1:Nat):ℤ)
  have h₁ : ((x:ℤ)+(↑(k-1:Nat))) ≡ 0 [ZMOD (e:ℤ)] := by
    rw [←Int.natCast_add,hx]
    exact Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left ..))
  have h₂ : (x:ℤ) ≡ z [ZMOD (e:ℤ)] := by
    have h := h₁.sub_right (↑(k-1:Nat))
    rwa [Int.add_sub_cancel,Int.zero_sub] at h
  have h₃ := h₂.mul (signed_congr h₂ l)
  rw [hr] at h₃
  have h₄ : ((v:ℤ)*y) ≡ v [ZMOD (e:ℤ)] := by
    rw [←Int.natCast_mul]
    exact Int.natCast_modEq_iff.mpr (by simpa using hy.mul_left v)
  have h₅ := Int.modEq_iff_dvd.mp (h₄.symm.trans h₃)
  have h₆ : e∣(z*signedValue z l-v).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h₅)
  have h₇ : 0<(z*signedValue z l-v).natAbs := by
    apply Int.natAbs_pos.mpr
    intro h
    apply hv
    apply Int.natCast_dvd_natCast.mp
    rw [←show z*signedValue z l=(v:ℤ) by omega]
    exact ⟨-signedValue z l,by unfold z;rw [Int.neg_mul,Int.mul_neg]⟩
  have h₈ := signed_bound (by unfold z;rw [Int.natAbs_neg,Int.natAbs_natCast];omega :
    z.natAbs≤k) (by omega) l
  have h₉ := Int.natAbs_sub_le (z*signedValue z l) v
  rw [Int.natAbs_natCast] at h₉
  exact Nat.le_trans (Nat.le_of_dvd h₇ h₆) (by omega)

theorem square_weight (l : List ℤ) (hp : 5≤p) (ht : Nat.Prime p) (hq : Nat.Prime q)
    (he : p+1=2*q) (hk : 1<Q 2 (q-1)) (hh : a (p*p)=a (p*p-1)+1)
    (hv : ¬Q 2 (q-1)-1∣v)
    (hr : (a p:ℤ)*signedValue (a p) l=(v:ℤ)*a (p*p)) :
    a p≤Q 2 (q-1)^(l.length+1)*(signedWeight l+v) := by
  let k := Q 2 (q-1)
  have h₁ : p*p-1=(p-1)*(p+1) := by
    have := lt_index (by omega : 1<p) (by omega : 0<p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_right_distrib,Nat.one_mul];omega
  have h₂ : q∣p*p-1 := by
    rw [h₁,he]
    exact Nat.dvd_trans (Nat.dvd_mul_left q 2) (Nat.dvd_mul_left ..)
  have h₃ : a (p*p) ≡ 1 [MOD a q] := by
    rw [hh]
    have := (Nat.modEq_zero_iff_dvd.mpr (divides h₂)).add_right 1
    rwa [Nat.zero_add] at this
  have h₄ : k*a (q-1)=a (p-1) := by
    unfold k
    rw [quot,show 2*(q-1)=p-1 by omega]
  have h₅ : a p+(k-1)=k*a q := by
    rw [prime_step (prime_iff.mpr ht) (by omega),prime_step (prime_iff.mpr hq) (by omega),
      Nat.mul_add,Nat.mul_one,h₄]
    change 1<k at hk
    omega
  have h₆ := signed_remainder l hk h₅ h₃ hv hr
  have h₇ : 0<k := by change 1<k at hk;omega
  change a p≤k^(l.length+1)*(signedWeight l+v)
  rw [Nat.pow_succ',Nat.mul_assoc]
  apply Nat.le_trans (by omega : a p≤k*a q)
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add]
  exact Nat.le_trans h₆ (Nat.add_le_add (Nat.le_refl _)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos h₇)))

private theorem signed_height (l : List ℤ) (hx : 0<x) (hv : 0<v)
    (ht : x≤k^(l.length+1)*(signedWeight l+v))
    (hr : (x:ℤ)*signedValue x l=(v:ℤ)*y) (hs : signedWeight l+v≤k^m) :
    y ≤ k^((l.length+1+m)*l.length+m) := by
  have h₁ := signed_bound (by rw [Int.natAbs_natCast] : (x:ℤ).natAbs≤x) hx l
  rw [hr,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h₁
  have h₂ := Nat.le_trans (Nat.le_mul_of_pos_left y hv) h₁
  have h₃ := Nat.le_trans ht (Nat.mul_le_mul_left _ hs)
  rw [←Nat.pow_add] at h₃
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.le_trans h₂ (Nat.mul_le_mul (Nat.pow_le_pow_left h₃ _) (by omega))

theorem prior_square_weight (l : List ℤ) (hp : 193≤p) (ht : Nat.Prime p) (hq : Nat.Prime q)
    (he : p+1=2*q) (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hv : ¬Q 2 (q-1)-1∣v)
    (hr : (a p:ℤ)*signedValue (a p) l=(v:ℤ)*a (p*p))
    (hs : signedWeight l+v≤Q 2 (q-1)^m) :
    p < 2^((l.length+1+m)*l.length+m+1) := by
  let r := (l.length+1+m)*l.length+m
  let j := q-1
  have hj : 2*j=p-1 := by unfold j;omega
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₁ := h.pack_thirtySeven (by omega : 96≤q-1) (by omega)
  have h₂ := square_weight l (by omega) ht hq he (by omega) hh hv hr
  have hv' : 0<v := Nat.pos_of_ne_zero (fun he=>hv (he ▸ Nat.dvd_zero _))
  have h₃ : a (p*p)≤Q 2 j^r := signed_height l (positive (by omega)) hv' h₂ hr hs
  apply Nat.lt_of_not_ge
  intro hf
  have h₄ : (2^r*(3+1)-1)*j < p*p := by
    change 2^(r+1)≤p at hf
    rw [Nat.pow_succ] at hf
    have hh := Nat.mul_le_mul_right j (show 2^r*(3+1)-1≤2*p by omega)
    rw [Nat.mul_comm 2 p,Nat.mul_assoc,hj,Nat.mul_sub_left_distrib p p,Nat.mul_one] at hh
    omega
  have h₅ := h.odd_doublings (by omega : 1<j) (by decide : 0<3) (by decide) h₄
  have h₆ := Nat.le_trans h₃ (Nat.le_trans (Nat.le_mul_of_pos_right _
    (positive (by omega : 0<3*j))) h₅)
  have := gap h₄.le
  omega

theorem prior_signed_weight (l : List ℤ) (hp : 193≤p) (ht : Nat.Prime p) (hq : Nat.Prime q)
    (he : p+1=2*q) (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hr : (a p:ℤ)*signedValue (a p) l=a (p*p))
    (hs : 2^((l.length+1+m)*l.length+m+1)≤p) :
    Q 2 (q-1)^m≤signedWeight l := by
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have h₁ := h.pack_thirtySeven (by omega : 96≤q-1) (by omega)
  have hv : ¬Q 2 (q-1)-1∣1 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0<1) hd
    omega
  apply Nat.le_of_not_lt
  intro hl
  exact Nat.not_lt_of_le hs
    (prior_square_weight l hp ht hq he h hh hv (by simpa using hr) hl)

end A211384Rounding
#print axioms A211384Rounding.square_weight
#print axioms A211384Rounding.prior_square_weight
#print axioms A211384Rounding.prior_signed_weight
