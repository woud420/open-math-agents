import A211384GlobalSix

/-!
# Scales at fifteen and eighteen and a threshold of thirty-one

For f(i)=a(ix)/a(x), the scales at 3,5,10, the monotonicity and
divisibility force f(15)≥35 and f(18)≥40. This makes the quotient
comparison strict for every difference d≥31.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 30000
set_option synthInstance.maxHeartbeats 9000000

private theorem mono {x : ℕ} (hx : 0<x) : StrictMono (fun i => mult i x) := by
  intro i j hij
  have h := increasing (Nat.mul_lt_mul_of_pos_right hij hx)
  rw [mult_eq,mult_eq j] at h
  exact Nat.lt_of_mul_lt_mul_right h

private theorem divides {x : ℕ} (hx : 0<x) {i j : ℕ} (hd : i∣j) :
    mult i x∣mult j x := by
  have h := term_dvd (Nat.mul_dvd_mul_right hd x)
  rw [mult_eq,mult_eq j] at h
  exact Nat.dvd_of_mul_dvd_mul_right (pos _ hx) h

private theorem from_scale {x s C : ℕ} (hx : 0<x) (hs : Scale s C) : C≤ mult s x := by
  have h := hs _ hx
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ hx)

set_option maxHeartbeats 65000000 in
private theorem small :
    ∀ e : Fin 9, 7≤e.val →
    ∀ z : Fin 35, 4*e.val≤z.val → e.val∣z.val →
    ∀ c : Fin 9, 4≤c.val → c.val<e.val → c.val∣z.val →
    ∀ b : Fin 9, 2≤b.val → b.val<c.val →
    ∀ j : Fin 35, 21≤j.val → j.val<z.val → e.val∣j.val → b.val∣j.val →
    ∀ f : Fin 35, e.val<f.val → f.val<j.val → c.val∣f.val → b.val∣f.val →
    ∀ r : Fin 35, j.val<r.val → r.val<z.val → f.val∣r.val →
    ∀ g : Fin 35, f.val<g.val → g.val<j.val →
    ∀ w : Fin 35, r.val<w.val → w.val<z.val → b.val∣w.val → g.val∣w.val →
    False := by decide +kernel

theorem fifteen : Scale 15 35 := by
  intro x hx
  rw [mult_eq]
  apply Nat.mul_le_mul_right
  by_contra! h
  have hm : ∀ {i j : ℕ}, i<j → mult i x< mult j x := fun h => mono hx h
  have hd : ∀ {i j : ℕ}, i∣j → mult i x∣mult j x := fun h => divides hx h
  have ht : 4*mult 5 x≤ mult 15 x := scale_mult hx (by decide : 0<5)
    (show Scale 3 4 from fun _ h => triple h)
  have h₀ := hm (by decide : 2<3)
  have h₁ := hm (by decide : 3<5)
  have h₂ := hm (by decide : 6<7)
  have h₃ := hm (by decide : 7<10)
  have h₄ := hm (by decide : 10<12)
  have h₅ := hm (by decide : 12<14)
  have h₆ := hm (by decide : 14<15)
  exact small ⟨mult 5 x,by omega⟩ (from_scale hx five)
    ⟨mult 15 x,h⟩ ht (hd (by decide : 5∣15))
    ⟨mult 3 x,by omega⟩ (from_scale hx (show Scale 3 4 from fun _ h => triple h))
      h₁ (hd (by decide : 3∣15))
    ⟨mult 2 x,by omega⟩ (mult_lower hx 2) h₀
    ⟨mult 10 x,by omega⟩ (from_scale hx ten) (by dsimp;omega) (hd (by decide : 5∣10))
      (hd (by decide : 2∣10))
    ⟨mult 6 x,by omega⟩ (hm (by decide : 5<6)) (by dsimp;omega)
      (hd (by decide : 3∣6)) (hd (by decide : 2∣6))
    ⟨mult 12 x,by omega⟩ h₄ (by dsimp;omega) (hd (by decide : 6∣12))
    ⟨mult 7 x,by omega⟩ h₂ h₃
    ⟨mult 14 x,by omega⟩ h₅ h₆ (hd (by decide : 2∣14)) (hd (by decide : 7∣14))

private theorem next {s C : ℕ} (h : Scale s C) : Scale (s+1) (C+1) := by
  intro x hx
  rw [mult_eq]
  exact Nat.mul_le_mul_right _
    ((from_scale hx h).trans_lt (show mult s x< mult (s+1) x from mono hx (Nat.lt_succ_self s)))

theorem eighteen : Scale 18 40 := by
  intro x hx
  rw [mult_eq]
  apply Nat.mul_le_mul_right
  by_contra! h
  have h₀ : 38≤ mult 18 x := from_scale hx (next (next (next fifteen)))
  have h₁ : 4≤ mult 3 x := from_scale hx (show Scale 3 4 from fun _ h => triple h)
  have h₂ : 4*mult 3 x≤ mult 9 x :=
    scale_mult hx (by decide : 0<3) (show Scale 3 4 from fun _ h => triple h)
  have h₃ : mult 9 x< mult 18 x := mono hx (by decide : 9<18)
  have h₄ : ∀ z : Fin 40, 38≤z.val →
      ∀ i : Fin 40, 16≤ i.val → i.val<z.val → i.val∣z.val →
      ∀ c : Fin 40, 4≤c.val → 4*c.val≤ i.val → c.val∣i.val → False := by decide +kernel
  exact h₄ ⟨_,h⟩ h₀ ⟨mult 9 x,by omega⟩ (by dsimp;omega) h₃ (divides hx (by decide : 9∣18))
    ⟨mult 3 x,by omega⟩ h₁ h₂ (divides hx (by decide : 3∣9))

private theorem finish {k l U V : ℕ} (hs : Short k l U V) (hd : 31≤k-l) (hd' : k-l≤40) :
    V+(k-l)<U := by
  have h₀ := hs 15 35 (by decide) (by decide) (by omega) fifteen
  have h₂ : 34<k-l → V+37≤U := fun h => hs 17 37 (by decide) (by decide) h (next (next fifteen))
  have h₃ : 36<k-l → V+40≤U := fun h => hs 18 40 (by decide) (by decide) h eighteen
  have h₄ : 38<k-l → V+41≤U := fun h => hs 19 41 (by decide) (by decide) h (next eighteen)
  omega

theorem forward_thirty_one {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : 31≤k-l) :
    V+(k-l)<U := by
  by_cases h : 41≤k-l
  · exact forward_forty_one (by omega) hpq hu ha hb hn hn' h
  exact finish (forward_short hp hpq hu ha hb hn hn' (by omega)) hd (by omega)

theorem reverse_thirty_one {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (hd : 31≤k-l) :
    V+(k-l)<U := by
  by_cases h : 41≤k-l
  · exact reverse_forty_one hp hpq hu ha hb hn hn' h
  exact finish (reverse_short hp hpq hu ha hb hn hn' (by omega)) hd (by omega)

#print axioms fifteen
#print axioms eighteen
#print axioms forward_thirty_one
#print axioms reverse_thirty_one
end A211384Global
