import A211384Track22RecoverPowerSelect

/-!
# A difference in one exponent decouples the two weighted counts
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {P : Finset ℕ} {v w : ℕ → ℕ} {S : Finset (ℕ → ℕ)}
variable {H E R Y F G N A B M D J : ℕ} {f : (ℕ → ℕ) → (ℕ → ℕ)}

theorem StepPool.powerAvoid (h : StepPool P Y b) (hp : p ∈ P)
    (v : ℕ → ℕ) (H : ℕ) : p.Coprime (powerProd (P.erase p) H v) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i hi
  have hh := mem_erase.mp hi
  exact ((Nat.coprime_primes (h.good _ hp).1 (h.good _ hh.2).1).mpr hh.1.symm).pow_right _

theorem power_split (hp : p ∈ P) (v : ℕ → ℕ) (H : ℕ) :
    powerProd P H v = p^(H*v p)*powerProd (P.erase p) H v :=
  (mul_prod_erase P (fun i => i^(H*v i)) hp).symm

theorem power_spaced (h : PowerMatch P H E F w (f w)) (hs : StepPool P Y b)
    (ha : stepSmooth Y A) (hp : p ∈ P) (hl : v p < w p) (hr : R ≤ 2^H) (B : ℕ) :
    Spaced (A*powerProd P H (f w)) (B*powerProd P H w) (12*(B*powerProd P H v)) R := by
  have hh := hs.powerAvoid hp (f w) H
  have hf : p.Coprime (powerProd P H (f w)) := by
    rw [power_split hp,h.apart p (by omega),Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact hh
  let m := 12*(B*(p^(H*(w p-1))*powerProd (P.erase p) H w))
  refine ⟨p^H,m,powerProd (P.erase p) H v,hr.trans
    (Nat.pow_le_pow_left (hs.good _ hp).1.two_le _),?_,
    (((hs.own hp ha).mul_right hf).mul_right (hs.powerAvoid hp v H)).pow_left _,?_⟩
  · rw [power_split hp,show H*w p=H*(w p-1)+H by
      rw [←Nat.mul_succ,show (w p-1).succ=w p by omega],Nat.pow_add]
    unfold m
    ac_rfl
  rw [power_split hp]
  unfold m
  rw [show 12*(B*(p^(H*(w p-1))*powerProd (P.erase p) H w))*powerProd (P.erase p) H v =
    12*(B*((p^(H*(w p-1))*powerProd (P.erase p) H w)*powerProd (P.erase p) H v)) by ac_rfl]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.mul_le_mul_left H (by omega))) _) _))

theorem PowerChoice.family (h : PowerChoice P H E F (D*J) S f)
    (hp : StepPool P Y b) (ha : stepSmooth Y A)
    (hn : 0 < N) (ht : 12*(B*stepProd (H*E) P) ∣ N) (hj : 0 < J)
    (hd : 2 ≤ D) (hr : D*J ≤ 2^H) :
    StepFamily S (fun v => A*powerProd P H (f v)) (fun v => B*powerProd P H v) N J D := by
  have hl : 1 < #S := by
    rw [h.card]
    exact hd.trans (Nat.le_mul_of_pos_right _ hj)
  have hs (v) (hv : v ∈ S) (w) (hw : w ∈ S) (he : v ≠ w) :
      Spaced (A*powerProd P H (f w)) (B*powerProd P H w) (12*(B*powerProd P H v)) (D*J) := by
    obtain ⟨p,hp',hlt⟩ := h.exists_lt hv hw he
    exact power_spaced (h.good w hw) hp ha hp' hlt hr B
  refine ⟨hn,hj,h.card.ge,hd,?_,?_,hs⟩
  · intro v hv
    exact dvd_trans (Nat.mul_dvd_mul_left 12 (Nat.mul_dvd_mul_left B
      (hp.powerBound (h.good v hv).bot H).2.1)) ht
  intro v hv
  obtain ⟨w,hw,he⟩ := exists_mem_ne hl v
  exact (hs w hw v hv he).one

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepPool.powerAvoid
#print axioms A211384Rounding.LastFall.power_split
#print axioms A211384Rounding.LastFall.power_spaced
#print axioms A211384Rounding.LastFall.PowerChoice.family
