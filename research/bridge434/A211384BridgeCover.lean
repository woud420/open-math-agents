import A211384BridgeUpperCube

/-!
# Bounding large powers in both terms at a prime-square unit step

A single small integer pays for all copies beyond the second on the
old primes and beyond the sixth on the new primes. Its size controls
even perfect powers with composite base.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter Finset
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 30000

structure PowerCover (T S H G P R D : ℕ) : Prop where
  hs : 0 < S
  hh : 1 < H
  hp : 0 < P
  hr : 0 < R
  hd : 0 < D
  product : T = S*(G*P^6*R)
  hG : G ∣ S
  sqG : Squarefree G
  sqP : Squarefree P
  hP : P.Coprime S
  small : (R*D)^100 < H
  loss : 200*(L S-L (radical S)) < L H
  shared : H^2-1=G*D

private theorem sq_prod {J : Finset ℕ} (h : ∀ r ∈ J, Nat.Prime r) :
    Squarefree (∏ r ∈ J, r) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq ↦ ?_)
    fun _ hp ↦ (h _ hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (h _ hp) (h _ hq)).mpr hpq

theorem power_cover {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000) :
    ∃ G P R D : ℕ, PowerCover (A*B) (X*Y) H G P R D := by
  let T := (Y*H+1)*(X*H+1)
  let S := X*Y
  let G := radical (S.gcd T)
  let P := ∏ r ∈ outside (S*T) S \ light (S*T) S 5, r
  have he : A*B = S*T := by unfold S T;rw [ha,hb];ring
  have ht' : 0 < T := by unfold T; positivity
  have hs : 0 < S := Nat.mul_pos (by omega) hy
  obtain ⟨R,hR⟩ := high_part ht' hs
  change T = G * P^6 * R at hR
  obtain ⟨D,hD⟩ := (rad_dvd _).trans (shared (H:=H) hx)
  change H^2-1 = G*D at hD
  have hh' : 0 < H^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hh (by decide))
  have hg : 0 < G := rad_pos (Nat.gcd_pos_of_pos_left _ hs)
  have hd := Nat.pos_of_mul_pos_left (show 0 < G*D by omega)
  have h₀ : 0 < G*P^6*R := by omega
  have hr := Nat.pos_of_mul_pos_left h₀
  have hp : 0 < P := by
    by_contra! hn
    rw [show P=0 by omega] at h₀
    simp at h₀
  refine ⟨G,P,R,D,hs,hh,hp,hr,hd,he.trans (congrArg (S*·) hR),
    (rad_dvd _).trans (Nat.gcd_dvd_left ..),?_,?_,?_,?_,?_,hD⟩
  · exact sq_prod fun _ hr => Nat.prime_of_mem_primeFactors hr
  · exact sq_prod fun _ hr => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1
  · apply Nat.Coprime.prod_left
    intro r h
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1
    have hr := Nat.prime_of_mem_primeFactors h₁
    exact hr.coprime_iff_not_dvd.mpr fun hd => h₂ (Nat.mem_primeFactors.mpr ⟨hr,hd,hs.ne'⟩)
  · have h := thin hx hy hh ha hb ht hl hm
    dsimp only at h
    rw [he] at h
    change 100 * (L T + 2*L H - 2*L G - 6*L P) < L H at h
    have h₁ := lmono (Nat.mul_pos hg hd) (show G*D ≤ H^2 by omega)
    rw [lmul hg hd,lpow] at h₁
    rw [hR,lmul (Nat.mul_pos hg (pow_pos hp 6)) hr,lmul hg (pow_pos hp 6),lpow] at h
    by_contra! hn
    have h₂ := lmono (by omega : 0 < H) hn
    rw [lpow,lmul hr hd] at h₂
    norm_num at h h₁ h₂
    linarith only [h,h₁,h₂]
  · have h := (early_loss hx hy hh ha hb ht hl hm).1
    linarith only [h,rad_le (show 0<H by omega)]

namespace PowerCover
variable {T S H G P R D : ℕ}

def surplus (S R D : ℕ) := (S / radical S)*(R*D)

theorem pos (h : PowerCover T S H G P R D) : 0 < T := by
  rw [h.product]
  exact Nat.mul_pos h.hs (Nat.mul_pos
    (Nat.mul_pos (Nat.pos_of_dvd_of_pos h.hG h.hs) (pow_pos h.hp 6)) h.hr)

theorem surplus_pos (h : PowerCover T S H G P R D) : 0 < surplus S R D := by
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd h.hs (rad_dvd _)) (rad_pos h.hs))
    (Nat.mul_pos h.hr h.hd)

theorem surplus_lt (h : PowerCover T S H G P R D) : (surplus S R D)^63 < H := by
  have h₁ := h.loss
  have h₂ := lmono (pow_pos (Nat.mul_pos h.hr h.hd) 100) h.small.le
  have h₃ := Nat.div_pos (Nat.le_of_dvd h.hs (rad_dvd _)) (rad_pos h.hs)
  have h₄ := lmul h₃ (rad_pos h.hs)
  rw [Nat.div_mul_cancel (rad_dvd _)] at h₄
  by_contra! hn
  have h₅ := lmono (Nat.lt_trans Nat.zero_lt_one h.hh) hn
  rw [lpow,surplus,lmul h₃ (Nat.mul_pos h.hr h.hd)] at h₅
  rw [lpow] at h₂
  norm_num at h₂ h₅
  linarith only [h₁,h₂,h₄,h₅,lpos h.hh]

theorem orders (h : PowerCover T S H G P R D) (r : ℕ) :
    T.factorization r + D.factorization r =
      (radical S).factorization r + G.factorization r + 6*P.factorization r +
        (surplus S R D).factorization r := by
  have he : T*D=radical S * G * P^6 * surplus S R D := by
    rw [h.product,surplus,show radical S * G * P^6 * (S / radical S*(R*D)) =
      S / radical S * radical S * (G*P^6*R)*D by ring,Nat.div_mul_cancel (rad_dvd _)]
  have hr := rad_pos h.hs
  have hg := Nat.pos_of_dvd_of_pos h.hG h.hs
  have h₀ := pow_pos h.hp 6
  have h₁ := Nat.mul_pos hr hg
  have h₂ := congrArg (fun x : ℕ => x.factorization r) he
  change (T*D).factorization r = (radical S * G * P^6 * surplus S R D).factorization r at h₂
  rw [Nat.factorization_mul h.pos.ne' h.hd.ne',
    Nat.factorization_mul (Nat.mul_pos h₁ h₀).ne' h.surplus_pos.ne',
    Nat.factorization_mul h₁.ne' h₀.ne',Nat.factorization_mul hr.ne' hg.ne',
    Nat.factorization_pow] at h₂
  simpa only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using h₂

theorem old (h : PowerCover T S H G P R D) {r : ℕ} (hr : r.Prime) (hd : r ∣ S) :
    T.factorization r ≤ 2+(surplus S R D).factorization r := by
  have hs : Squarefree (radical S) := sq_prod fun _ hr => Nat.prime_of_mem_primeFactors hr
  have h₀ := (Nat.squarefree_iff_factorization_le_one (rad_pos h.hs).ne').mp hs r
  have h₁ := (Nat.squarefree_iff_factorization_le_one h.sqG.ne_zero).mp h.sqG r
  have h₂ : ¬r ∣ P := hr.coprime_iff_not_dvd.mp (h.hP.symm.of_dvd_left hd)
  have h₃ := h.orders r
  rw [Nat.factorization_eq_zero_of_not_dvd h₂] at h₃
  omega

theorem bound (h : PowerCover T S H G P R D) (r : ℕ) :
    T.factorization r ≤ 6+(surplus S R D).factorization r := by
  by_cases hr : r.Prime
  · by_cases hd : r ∣ S
    · have := h.old hr hd
      omega
    have h₀ := h.orders r
    have h₁ := (Nat.squarefree_iff_factorization_le_one h.sqP.ne_zero).mp h.sqP r
    rw [Nat.factorization_eq_zero_of_not_dvd (show ¬r ∣ radical S from fun h => hd (h.trans (rad_dvd _))),
      Nat.factorization_eq_zero_of_not_dvd (show ¬r ∣ G from fun hd' => hd (hd'.trans h.hG))] at h₀
    omega
  rw [Nat.factorization_eq_zero_of_not_prime _ hr]
  omega


theorem power_dvd (h : PowerCover T S H G P R D) {x k : ℕ}
    (hd : x^k ∣ T) (hk : 0 < k) : x^(k-6) ∣ surplus S R D := by
  have hx : 0<x := Nat.pos_of_ne_zero fun he => by
    rw [he,zero_pow hk.ne',zero_dvd_iff] at hd
    exact h.pos.ne' hd
  apply (Nat.factorization_le_iff_dvd (pow_pos hx _).ne' h.surplus_pos.ne').mp
  have h₀ := (Nat.factorization_le_iff_dvd (pow_pos hx _).ne' h.pos.ne').mpr hd
  rw [Nat.factorization_pow] at h₀ ⊢
  intro r
  have h₁ := (h₀ r).trans (h.bound r)
  simp only [Finsupp.smul_apply,smul_eq_mul] at h₁ ⊢
  rw [Nat.sub_mul]
  by_cases h₂ : x.factorization r=0
  · simp [h₂]
  omega

theorem seventh (h : PowerCover T S H G P R D) {x k : ℕ}
    (hd : x^k ∣ T) (hk : 7≤k) : (x^k)^9 < H := by
  have hx : 0<x := Nat.pos_of_ne_zero fun he => by
    rw [he,zero_pow (by omega : k ≠ 0),zero_dvd_iff] at hd
    exact h.pos.ne' hd
  have h₀ := Nat.le_of_dvd h.surplus_pos (h.power_dvd hd (by omega))
  apply lt_of_le_of_lt _ h.surplus_lt
  apply le_trans _ (Nat.pow_le_pow_left h₀ 63)
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right hx (by omega)

theorem fresh (h : PowerCover T S H G P R D) {r k : ℕ} (hr : r.Prime)
    (hd : r^k ∣ T) (hk : 3≤k) (hl : H≤(r^k)^8) :
    k≤6 ∧ ¬r ∣ S ∧ r ∣ P ∧ T.factorization r=6 ∧ ¬r ∣ R*D ∧ ¬r ∣ H^2-1 := by
  have h₀ : k≤6 := by
    by_contra! hn
    exact (h.seventh hd hn).not_ge (hl.trans (Nat.pow_le_pow_right (pow_pos hr.pos _) (by decide)))
  have h₁ : surplus S R D < r := by
    by_contra! hn
    apply h.surplus_lt.not_ge
    apply hl.trans
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hr.pos (by omega)).trans (Nat.pow_le_pow_left hn _)
  have h₂ := Nat.factorization_eq_zero_of_lt h₁
  have h₃ := (Nat.factorization_le_iff_dvd (pow_pos hr.pos _).ne' h.pos.ne').mpr hd r
  rw [hr.factorization_pow,Finsupp.single_eq_same] at h₃
  have h₄ : ¬r ∣ S := by
    intro he
    have := h.old hr he
    omega
  have h₅ : ¬r ∣ G := fun he => h₄ (he.trans h.hG)
  have h₆ : ¬r ∣ R*D := fun he => h₁.not_ge
    (Nat.le_of_dvd h.surplus_pos (dvd_mul_of_dvd_right he _))
  have h₇ : ¬r ∣ D := fun he => h₆ (dvd_mul_of_dvd_right he _)
  have h₈ := h.orders r
  rw [Nat.factorization_eq_zero_of_not_dvd h₇,
    Nat.factorization_eq_zero_of_not_dvd (show ¬r ∣ radical S from fun he => h₄ (he.trans (rad_dvd _))),
    Nat.factorization_eq_zero_of_not_dvd h₅,h₂] at h₈
  have h₉ := h.bound r
  refine ⟨h₀,h₄,?_,by omega,h₆,?_⟩
  · by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at h₈
    omega
  rw [h.shared]
  exact fun he => h₇ ((hr.dvd_mul.mp he).resolve_left h₅)

end PowerCover
end A211384Bridge
