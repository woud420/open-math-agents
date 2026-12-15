import A211384GlobalTriple

/-!
# Amplification at twenty

For fixed positive x the integers f(i)=a(ix)/a(x) form a strictly
increasing divisibility sequence with f(3i)≥4f(i). A short finite
argument using indices through twenty gives f(20)≥66 for every x.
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

theorem scale_mult {s C x i : ℕ} (hx : 0<x) (hi : 0< i) (hs : Scale s C) :
    C*mult i x ≤ mult (s*i) x := by
  have h := hs _ (Nat.mul_pos hi hx)
  rw [←mul_assoc,mult_eq,mult_eq (s*i),←mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ hx)

theorem four : Scale 4 6 := by
  intro x hx
  have h := triple hx
  rw [mult_eq] at h
  have h₂ := mult_lower hx 2
  have h₃ := Nat.le_of_mul_le_mul_right h (pos _ hx)
  have h₄ : mult 3 x< mult 4 x := mono hx (by decide : 3<4)
  have h₅ : mult 2 x< mult 3 x := mono hx (by decide : 2<3)
  have h₆ := divides hx (by decide : 2∣4)
  have h₇ : 6≤ mult 4 x := by
    by_contra! h'
    rw [show mult 4 x=5 by omega] at h₆
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h₆).elim (by omega) (by omega)
  rw [mult_eq]
  exact Nat.mul_le_mul_right _ h₇

theorem five : Scale 5 7 := by
  intro x hx
  have h := (four x hx).trans_lt
    (increasing (Nat.mul_lt_mul_of_pos_right (show 4<5 by decide) hx))
  rw [mult_eq] at h ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h)

set_option maxHeartbeats 90000000 in
private theorem finite_check :
    ∀ d : Fin 10, 6≤d.val →
    ∀ e : Fin 11, d.val<e.val →
    ∀ b : Fin 10, 2≤b.val → b.val∣d.val →
    ∀ c : Fin 10, 4≤c.val → b.val<c.val → c.val<d.val →
    ∀ j : Fin 33, e.val<j.val → b.val∣j.val → e.val∣j.val →
    ∀ t : Fin 66, 7*d.val≤t.val → 6*e.val≤t.val → j.val<t.val →
      d.val∣t.val → j.val∣t.val →
    ∀ f : Fin 33, e.val<f.val → f.val<j.val → b.val∣f.val → c.val∣f.val →
    ∀ h : Fin 33, f.val<h.val → h.val<j.val → d.val∣h.val →
    ∀ i : Fin 33, h.val< i.val → i.val<j.val → c.val∣i.val → 4*c.val≤ i.val →
    ∀ u : Fin 66, 4*e.val≤u.val → u.val<t.val → c.val∣u.val → e.val∣u.val →
    ∀ v : Fin 66, u.val<v.val → v.val<t.val → h.val∣v.val →
    ∀ w : Fin 66, v.val<w.val → w.val<t.val → f.val∣w.val → i.val∣w.val →
    4*f.val≤w.val → False := by decide +kernel

theorem twenty : Scale 20 66 := by
  intro x hx
  rw [mult_eq]
  apply Nat.mul_le_mul_right
  by_contra! h
  have h₂ := mult_lower hx 2
  have h₃ : 4≤ mult 3 x := by
    have ht := triple hx
    rw [mult_eq] at ht
    exact Nat.le_of_mul_le_mul_right ht (pos _ hx)
  have h₄ : 6≤ mult 4 x := by
    have ht := four x hx
    rw [mult_eq] at ht
    exact Nat.le_of_mul_le_mul_right ht (pos _ hx)
  have h₅ : 7*mult 4 x≤ mult 20 x := scale_mult hx (by decide : 0<4) five
  have h₆ : 6*mult 5 x≤ mult 20 x := scale_mult hx (by decide : 0<5) four
  have h₇ : 2*mult 10 x≤ mult 20 x :=
    scale_mult hx (by decide : 0<10) (show Scale 2 2 by
      intro z hz
      rw [mult_eq]
      exact Nat.mul_le_mul_right _ (mult_lower hz 2))
  have hm : ∀ {i j : ℕ}, i<j → mult i x< mult j x := fun h => mono hx h
  have hd : ∀ {i j : ℕ}, i∣j → mult i x∣mult j x := fun h => divides hx h
  have h₈ := hm (by decide : 3<4)
  have h₉ := hm (by decide : 2<3)
  have h₁₀ := hm (by decide : 6<10)
  have h₁₁ := hm (by decide : 8<10)
  have h₁₂ := hm (by decide : 9<10)
  have h₁₃ := hm (by decide : 15<20)
  have h₁₄ := hm (by decide : 16<20)
  have h₁₅ := hm (by decide : 18<20)
  exact finite_check ⟨mult 4 x,by omega⟩ h₄
    ⟨mult 5 x,by omega⟩ (hm (by decide : 4<5))
    ⟨mult 2 x,by omega⟩ h₂ (hd (by decide : 2∣4))
    ⟨mult 3 x,by omega⟩ h₃ h₉ h₈
    ⟨mult 10 x,by omega⟩ (hm (by decide : 5<10)) (hd (by decide : 2∣10)) (hd (by decide : 5∣10))
    ⟨mult 20 x,h⟩ h₅ h₆ (hm (by decide : 10<20)) (hd (by decide : 4∣20)) (hd (by decide : 10∣20))
    ⟨mult 6 x,by omega⟩ (hm (by decide : 5<6)) h₁₀ (hd (by decide : 2∣6)) (hd (by decide : 3∣6))
    ⟨mult 8 x,by omega⟩ (hm (by decide : 6<8)) h₁₁ (hd (by decide : 4∣8))
    ⟨mult 9 x,by omega⟩ (hm (by decide : 8<9)) h₁₂ (hd (by decide : 3∣9))
    (scale_mult hx (by decide : 0<3) (show Scale 3 4 from fun _ h => triple h))
    ⟨mult 15 x,by omega⟩ (scale_mult hx (by decide : 0<5) (show Scale 3 4 from fun _ h => triple h))
    h₁₃ (hd (by decide : 3∣15)) (hd (by decide : 5∣15))
    ⟨mult 16 x,by omega⟩ (hm (by decide : 15<16)) h₁₄ (hd (by decide : 8∣16))
    ⟨mult 18 x,by omega⟩ (hm (by decide : 16<18)) h₁₅ (hd (by decide : 6∣18)) (hd (by decide : 9∣18))
    (scale_mult hx (by decide : 0<6) (show Scale 3 4 from fun _ h => triple h))

#print axioms twenty
end A211384Global
