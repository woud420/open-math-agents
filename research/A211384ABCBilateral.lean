import A211384ABCEarly

/-!
# Exact multiplicity on both sides of a prime-square unit step

If the multiplicity-five bound fails, each side has a large product
of primes of multiplicity exactly six outside XY. The residual factor
pays for every prime that occurs more than six times.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Finset
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 30000

def exactSix (T S U : ℕ) : Finset ℕ :=
  (outside T S).filter fun r => r ∣ U ∧ T.factorization r = 6

def sixthProduct (T S U : ℕ) : ℕ := ∏ r ∈ exactSix T S U, r

theorem sixth_pos (T S U : ℕ) : 0 < sixthProduct T S U :=
  prod_pos fun _ hr =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hr).1).1).pos

private theorem isolate {x y z : ℕ} (hx : 0<x) (h : x ∣ y*z) :
    x ∣ x.gcd y * z := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hd : x/g ∣ y/g*z := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact h
  have h₁ := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left hd
  have h₂ := Nat.mul_dvd_mul (dvd_refl g) h₁
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at h₂
  exact h₂

private theorem product_order {J : Finset ℕ} {r : ℕ} (hr : r ∈ J)
    (hJ : ∀ s ∈ J, Nat.Prime s) : (∏ s ∈ J, s).factorization r = 1 := by
  rw [Nat.factorization_prod_apply (fun s hs => (hJ s hs).ne_zero),sum_eq_single_of_mem r hr]
  · exact (hJ r hr).factorization_self
  · intro s hs hn
    exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hn ((Nat.prime_dvd_prime_iff_eq (hJ r hr) (hJ s hs)).mp hd).symm

private theorem more {T S G R : ℕ} (hs : 0<S)
    (hg : G ∣ S) (hr : 0<R)
    (he : T = S * (G * (∏ r ∈ outside T S \ light T S 5, r)^6 * R)) :
    (∏ r ∈ outside T S \ light T S 6, r) ∣ R := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd R)
  apply Finset.prod_dvd_prod_of_subset
  intro r h
  obtain ⟨h₀,h₁⟩ := mem_sdiff.mp h
  have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h₀).1
  have hS : ¬r ∣ S := fun hd => (mem_sdiff.mp h₀).2
    (Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne'⟩)
  have hm : 6 < T.factorization r := lt_of_not_ge fun hm => h₁ (mem_filter.mpr ⟨h₀,hm⟩)
  let J := outside T S \ light T S 5
  have hJ (s : ℕ) (hs : s ∈ J) := Nat.prime_of_mem_primeFactors
    (mem_sdiff.mp (mem_sdiff.mp hs).1).1
  have hj : r ∈ J := mem_sdiff.mpr ⟨h₀,fun hh => by have := (mem_filter.mp hh).2; omega⟩
  have hG : 0 < G := Nat.pos_of_dvd_of_pos hg hs
  have hz : 0 < ∏ s ∈ J, s := prod_pos fun s hs => (hJ s hs).pos
  have hb := congrArg (fun a : ℕ => a.factorization r) he
  change T.factorization r = (S * (G * (∏ s ∈ J, s)^6 * R)).factorization r at hb
  have h₃ := pow_pos hz 6
  rw [Nat.factorization_mul hs.ne' (Nat.mul_pos (Nat.mul_pos hG h₃) hr).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hS,
    Nat.factorization_mul (Nat.mul_pos hG h₃).ne' hr.ne',Finsupp.add_apply,
    Nat.factorization_mul hG.ne' h₃.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬r ∣ G from fun h => hS (h.trans hg)),
    Nat.factorization_pow,Finsupp.smul_apply,product_order hj hJ] at hb
  simp only [smul_eq_mul,mul_one,zero_add] at hb
  exact Nat.mem_primeFactors.mpr ⟨hp,by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hb
    omega, hr.ne'⟩

theorem sixth_cover_dvd {T S U G R : ℕ} (hu : 0<U) (hs : 0<S)
    (hg : G ∣ S) (hr : 0<R)
    (ht : T = S * (G * (∏ r ∈ outside T S \ light T S 5, r)^6 * R))
    (hd : U ∣ G * (∏ r ∈ outside T S \ light T S 5, r)^6 * R) :
    U ∣ (U.gcd G) * (sixthProduct T S U * R)^6 * R := by
  let J := outside T S \ light T S 5
  let J₁ := J.filter (fun r => r ∣ U)
  let J₂ := J.filter (fun r => ¬r ∣ U)
  let P := ∏ r ∈ J₁, r
  let Q := ∏ r ∈ J₂, r
  have he : (∏ r ∈ outside T S \ light T S 5, r) = P*Q :=
    (prod_filter_mul_prod_filter_not J (fun r => r ∣ U) (f:=id)).symm
  have hc : U.Coprime Q := by
    apply Nat.Coprime.prod_right
    intro r hr'
    obtain ⟨hj,hn⟩ := mem_filter.mp hr'
    have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_sdiff.mp hj).1).1
    exact (hp.coprime_iff_not_dvd.mpr hn).symm
  have hu' : U ∣ G * (P^6 * R) := by
    rw [he,show G * (P*Q)^6 * R = G*(P^6*R)*Q^6 by ring] at hd
    exact (hc.pow_right 6).dvd_of_dvd_mul_right hd
  have he' : P ∣ sixthProduct T S U * R := by
    have hi : exactSix T S U ⊆ J₁ := by
      intro r h
      obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₀, fun hl => by
        have := (mem_filter.mp hl).2
        omega⟩, h₁⟩
    have hj : J₁ \ exactSix T S U ⊆ outside T S \ light T S 6 := by
      intro r h
      obtain ⟨h₀,h₁⟩ := mem_sdiff.mp h
      obtain ⟨h₂,h₃⟩ := mem_filter.mp h₀
      obtain ⟨h₄,h₅⟩ := mem_sdiff.mp h₂
      refine mem_sdiff.mpr ⟨h₄,fun hs' => ?_⟩
      have h₆ := (mem_filter.mp hs').2
      have h₇ : 5 < T.factorization r := lt_of_not_ge fun he => h₅ (mem_filter.mpr ⟨h₄,he⟩)
      exact h₁ (mem_filter.mpr ⟨h₄,h₃,by omega⟩)
    have hk := (Finset.prod_dvd_prod_of_subset _ _ id hj).trans (more hs hg hr ht)
    unfold P sixthProduct
    rw [← Finset.prod_sdiff (f:=fun x => x) hi,mul_comm]
    exact Nat.mul_dvd_mul (dvd_refl _) hk
  rw [mul_assoc (U.gcd G)]
  exact (isolate hu hu').trans
    (Nat.mul_dvd_mul dvd_rfl (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd he' 6) dvd_rfl))

theorem sixth_cover {T S U G H R : ℕ} (hu : 0<U) (hs : 0<S)
    (hg : G ∣ S) (hr : 0<R)
    (ht : T = S * (G * (∏ r ∈ outside T S \ light T S 5, r)^6 * R))
    (hd : U ∣ G * (∏ r ∈ outside T S \ light T S 5, r)^6 * R)
    (hG : U.gcd G ≤ H+1) :
    U ≤ (H+1) * (sixthProduct T S U * R)^6 * R := by
  have h := Nat.le_of_dvd (Nat.mul_pos
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hu) (pow_pos (Nat.mul_pos (sixth_pos ..) hr) 6)) hr)
    (sixth_cover_dvd hu hs hg hr ht hd)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hG))

private theorem precise {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000) :
    let T := (Y*H+1)*(X*H+1)
    let G := radical (Nat.gcd (X*Y) T)
    let P := ∏ r ∈ outside (A*B) (X*Y) \ light (A*B) (X*Y) 5, r
    ∃ R : ℕ, 0 < R ∧ T = G * P^6 * R ∧ R^100 < H := by
  intro T G
  rw [show A*B=X*Y*T by unfold T;rw [ha,hb];ring]
  let S := X*Y
  let P := ∏ r ∈ outside (S*T) S \ light (S*T) S 5, r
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
  refine ⟨R,hr,hR,lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right R hd) 100) ?_⟩
  have h := thin hx hy hh ha hb ht hl hm
  dsimp only at h
  rw [show A*B=S*T by unfold S T; rw [ha,hb]; ring] at h
  change 100 * (L T + 2*L H - 2*L G - 6*L P) < L H at h
  have h₁ := lmono (Nat.mul_pos hg hd) (show G*D ≤ H^2 by omega)
  rw [lmul hg hd,lpow] at h₁
  rw [hR,lmul (Nat.mul_pos hg (pow_pos hp 6)) hr,lmul hg (pow_pos hp 6),lpow] at h
  by_contra! he
  have h₂ := lmono (by omega : 0 < H) he
  rw [lpow,lmul hr hd] at h₂
  norm_num at h h₁ h₂
  linarith only [h,h₁,h₂]

private theorem compare_size {H U R P : ℕ} (hh : 1 < H) (hp : 0 < P)
    (hr : 0 < R) (hs : R^100 < H) (hl : 1000*L 2 ≤ L H)
    (hu : U ≤ (H+1) * (P*R)^6 * R) (h₁ : 39*L H < 10*L U) (hup : 0 < U) :
    H^46 < P^100 := by
  have hH : 0 < H := by omega
  have hi := lmono hup hu
  have h₂ := lmono (by omega : 0<H+1) (show H+1 ≤ 2*H by omega)
  have h₃ := lmono (pow_pos hr 100) hs.le
  rw [lmul (Nat.mul_pos (Nat.succ_pos H) (pow_pos (Nat.mul_pos hp hr) 6)) hr,
    lmul (Nat.succ_pos H) (pow_pos (Nat.mul_pos hp hr) 6),lpow,lmul hp hr] at hi
  rw [lmul (by decide) hH] at h₂
  rw [lpow] at h₃
  by_contra! hn
  have h := lmono (pow_pos hp 100) hn
  rw [lpow,lpow] at h
  norm_num at h hi h₃
  linarith only [hl,h,h₂,h₃,hi,h₁,lpos hh]

theorem bilateral {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000) :
    H^46 < sixthProduct (A*B) (X*Y) (Y*H+1)^100 ∧
    H^46 < sixthProduct (A*B) (X*Y) (X*H+1)^100 := by
  let U := Y*H+1
  let V := X*H+1
  let G := radical ((X*Y).gcd (U*V))
  have hu : 0<U := Nat.succ_pos _
  have hv : 0<V := Nat.succ_pos _
  have hX : 0<X := by omega
  have hH : 0<H := by omega
  have hs := Nat.mul_pos hX hy
  obtain ⟨R,hr,he,hR⟩ := precise hx hy hh ha hb ht hl hm
  have hg : G ∣ X*Y := (rad_dvd _).trans (Nat.gcd_dvd_left ..)
  have h₁ : U.gcd G ≤ H+1 := by
    have hc : U.Coprime Y := ((Nat.coprime_mul_left_add_right Y 1 H).mpr
      (Nat.coprime_one_right _)).symm
    have hd := (hc.of_dvd_left (Nat.gcd_dvd_left U G)).dvd_of_dvd_mul_right
      ((Nat.gcd_dvd_right ..).trans hg)
    have hv := Nat.dvd_sub (dvd_mul_of_dvd_left hd H) (Nat.gcd_dvd_left U G)
    rw [show X*H-U=H-1 by unfold U; rw [hx,add_mul,one_mul]; omega] at hv
    exact (Nat.le_of_dvd (by omega : 0<H-1) hv).trans (by omega)
  have h₂ : V.gcd G ≤ H+1 := by
    have hc : V.Coprime X := ((Nat.coprime_mul_left_add_right X 1 H).mpr
      (Nat.coprime_one_right _)).symm
    have hd := (hc.of_dvd_left (Nat.gcd_dvd_left V G)).dvd_of_dvd_mul_left
      ((Nat.gcd_dvd_right ..).trans hg)
    have hv := Nat.dvd_sub (Nat.gcd_dvd_left V G) (dvd_mul_of_dvd_left hd H)
    rw [show V-Y*H=H+1 by unfold V; rw [hx,add_mul,one_mul]; omega] at hv
    exact Nat.le_of_dvd (Nat.succ_pos _) hv
  have he' := (show A*B=X*Y*(U*V) by unfold U V; rw [ha,hb];ring).trans
    (congrArg (X*Y*·) he)
  have hu' := sixth_cover hu hs hg hr he' (dvd_trans (dvd_mul_right U V) (dvd_of_eq he)) h₁
  have hv' := sixth_cover hv hs hg hr he' (dvd_trans (dvd_mul_left V U) (dvd_of_eq he)) h₂
  have h₀ := lpos (by decide : 1 < (2:ℕ))
  obtain ⟨_,hhi,hlo⟩ := early_loss hx hy hh ha hb ht hl hm
  have h₃ : 1000*L 2 ≤ L H := by linarith only [h₀,hlo,hl]
  have h₄ := lmono hX (show X ≤ 2*Y by omega)
  rw [lmul (by decide) hy] at h₄
  have h₅ := lmono (Nat.mul_pos hy hH) (show Y*H ≤ U from Nat.le_succ _)
  rw [lmul hy hH] at h₅
  have h₆ := lmono hu (show U ≤ V from Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega)))
  exact ⟨compare_size hh (sixth_pos ..) hr hR h₃ hu' (by linarith only [h₀,h₃,h₄,h₅,hhi]) hu,
    compare_size hh (sixth_pos ..) hr hR h₃ hv' (by linarith only [h₀,h₃,h₄,h₅,h₆,hhi]) hv⟩

end A211384ABC
