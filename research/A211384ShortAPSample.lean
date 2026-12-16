import A211384ShortAPCount
import A211384DilationSteady47

/-!
# Simultaneous samples outside the class one modulo 16380
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global
open Finset Chebyshev
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {m n k t d H : ℕ}

private theorem avoids_stable (hH : H≤100000) (hm : 2^127 ≤ m) (hp : t.Prime) (hl : m < t)
    (hb : d*t < n) (hx : a n ≤ H*a m) (hk : 1 ≤ k) (hu : k ≤ d)
    (hg : a (k*t) < a (k*(t-1))+a m) :
    mult k (t-1)=mult k t := by
  have h₀ : 100001 ≤ m := by norm_num at hm;omega
  have h₁ := increasing ((Nat.mul_le_mul_right t hu).trans_lt hb)
  have h₂ := increasing.monotone (show m≤t-1 by omega)
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left (show t-1<t by omega) hk)
  have h₄ := OMA.A211384.prime_increment t (by omega) hp
  have h₅ : m≤a m := increasing.id_le _
  rw [mult_eq k t,h₄,mul_add,mul_one] at h₁ hg h₃
  rw [mult_eq k (t-1)] at hg h₃
  have h₆ : mult k t≤H :=
    Nat.le_of_mul_le_mul_right (show mult k t*a m≤H*a m from
      (Nat.mul_le_mul_left _ h₂).trans (by omega)) (by omega)
  rcases lt_trichotomy (mult k (t-1)) (mult k t) with hh|hh|hh
  · have := Nat.mul_le_mul_right (a (t-1)) hh
    rw [Nat.succ_mul] at this;omega
  · exact hh
  have := Nat.mul_le_mul_right (a (t-1)) hh
  rw [Nat.succ_mul] at this;omega

theorem avoids_many (hm : 2^127 ≤ m) :
    ∃ f : Fin 100001 ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 9*f i<10*m ∧ f i%16380≠1 := by
  let u := 10*m/9
  let P := (Ioc m u).filter (fun p => p.Prime ∧ p%16380≠1)
  have h₀ : 100001 < P.card :=
    avoids_count hm
  have h : 100001 ≤ (P.erase u).card := by rw [card_erase_eq_ite];split <;> omega
  refine ⟨(P.erase u).orderEmbOfCardLe h,?_⟩
  intro i
  let y := (P.erase u).orderEmbOfCardLe h i
  change y.Prime ∧ m<y ∧ 9*y<10*m ∧ y%16380≠1
  obtain ⟨he,hy⟩ := mem_erase.mp ((P.erase u).orderEmbOfCardLe_mem h i)
  obtain ⟨⟨hl,hu⟩,hp,hr⟩ := (mem_filter.mp hy).imp_left mem_Ioc.mp
  change y≠u at he
  change m<y at hl
  change y≤u at hu
  unfold u at he hu
  exact ⟨hp,hl,by omega,hr⟩

theorem avoids_sample (hH : d*H≤100000) (hd : 1≤d) (hm : 2^127 ≤ m)
    (hb : 10*d*m ≤ 9*n) (hx : a n ≤ H*a m) :
    ∃ t, t.Prime ∧ m<t ∧ d*t<n ∧ t%16380≠1 ∧ ∀ k, 1≤k → k≤d →
      mult k (t-1)=mult k t := by
  have h₀ : 0 < m := by norm_num at hm;omega
  have h₁ := pos _ h₀
  obtain ⟨f,hf⟩ := avoids_many hm
  have h₂ := (Nat.le_mul_of_pos_left H hd).trans hH
  have h₃ (i : Fin 100001) : d*f i < n := by
    have h := Nat.mul_lt_mul_of_pos_left (hf i).2.2.1 hd
    rw [mul_left_comm d 9,←mul_assoc d 10,mul_comm d 10] at h
    omega
  by_contra! h
  have h₄ (i : Fin 100001) : bandMass d (f i-1)+a m ≤ bandMass d (f i) := by
    obtain ⟨hp,hl,_⟩ := hf i
    obtain ⟨k,hk,hu,hne⟩ := h (f i) hp hl (h₃ i) (hf i).2.2.2
    exact bandMass_jump hp.pos ⟨k,hu,hk,le_of_not_gt (fun hg =>
      hne (avoids_stable h₂ hm hp hl (h₃ i) hx hk hu hg))⟩
  have h₅ (i : Fin 100001) : (i.val+1)*a m ≤ bandMass d (f i) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (h₄ ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 100001 := by omega
      have h₆ := f.strictMono (show (⟨i,hi'⟩ : Fin 100001) < ⟨i+1,hi⟩ by simp)
      have h₇ := (ih hi').trans (bandMass_mono
        (show f ⟨i,hi'⟩ ≤ f ⟨i+1,hi⟩-1 by omega))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₇ _).trans (h₄ ⟨i+1,hi⟩)
  have h₆ := (h₅ 100000).trans ((bandMass_top (h₃ 100000)).trans
    (Nat.mul_le_mul_left d hx))
  rw [← mul_assoc] at h₆
  have h₇ := Nat.le_of_mul_le_mul_right h₆ h₁
  exact (show ¬100001≤100000 by decide) (h₇.trans hH)

end A211384Short
#print axioms A211384Short.avoids_many
#print axioms A211384Short.avoids_sample
