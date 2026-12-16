import A211384OddTripleDensity

/-!
# The binary member of a triple and comparison at two odd scales
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}

variable {P : ℕ}

open Finset

def usable (q : ℕ) : Prop := 59≤q ∨ q=29 ∨ q=31 ∨ q=43 ∨ q=47

def Align (q l y : ℕ) : Prop :=
  ¬2∣y ∧ ¬3∣y ∧ y≤q ∧ 20*q≤(20*l-3)*y ∧ 3*y*l<4*q

theorem find_y (hq : usable q) (hl : l=5 ∨ l=7) : ∃ y, Align q l y := by
  have h : 29≤q := by unfold usable at hq;omega
  by_cases hu' : q<100
  · have h₀ : (∃ y, Align q 5 y) ∧ (∃ y, Align q 7 y) := by
      unfold usable at hq
      unfold Align
      constructor
      · by_cases ha : q≤33
        · exact ⟨7,by omega⟩
        by_cases hb : q≤53
        · exact ⟨11,by omega⟩
        by_cases hc : q≤63
        · exact ⟨13,by omega⟩
        by_cases hd : q≤82
        · exact ⟨17,by omega⟩
        by_cases he : q≤92
        · exact ⟨19,by omega⟩
        exact ⟨23,by omega⟩
      by_cases ha : q≤34
      · exact ⟨5,by omega⟩
      by_cases hb : q≤47
      · exact ⟨7,by omega⟩
      by_cases hc : q≤75
      · exact ⟨11,by omega⟩
      by_cases hd : q≤89
      · exact ⟨13,by omega⟩
      exact ⟨17,by omega⟩
    rcases hl with rfl|rfl
    · exact h₀.1
    exact h₀.2
  let v := (20*q-1)/(20*l-3)
  let u := 2*((v+1)/2)+1
  by_cases hd : 3∣u
  · refine ⟨u+2,?_⟩
    unfold Align
    rcases hl with rfl|rfl <;> dsimp [u,v] at * <;> unfold usable at hq <;> omega
  refine ⟨u,?_⟩
  unfold Align
  rcases hl with rfl|rfl <;> dsimp [u,v] at * <;> unfold usable at hq <;> omega

def Slice (l r d : ℕ) : Prop := (20*l-3)*r≤20*d ∧ d≤l*r

theorem Align.bound (h : Align q l y) (hd : Slice l r d) (hr : 0<r) :
    q*r≤y*d ∧ 3*y*d<4*q*r := by
  obtain ⟨_,_,_,h₀,h₁⟩ := h
  obtain ⟨hd₀,hd₁⟩ := hd
  refine ⟨?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_right r h₀,Nat.mul_le_mul_left y hd₀]
  exact (Nat.mul_le_mul_left (3*y) hd₁).trans_lt (by
    rw [←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h₁ hr)

theorem fixed_plan (hs : s.Prime) (ho : ¬2∣s*y*k) (hc : ¬s∣y) :
    ∃ S, Plan s y k S ∧ ∀ e ∈ S,e.s=s := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hy : y=1
    · subst y
      exact ⟨∅,by constructor <;> simp,by simp⟩
    obtain ⟨t,ht,u,hu⟩ := Nat.exists_prime_and_dvd hy
    have hy' : 0<y := by by_contra! he;rw [show y=0 by omega,mul_zero,zero_mul] at ho;simp at ho
    have hu' := Nat.pos_of_mul_pos_left (show 0<t*u by omega)
    have hu₀ : u<y := by rw [hu];simpa using Nat.mul_lt_mul_of_pos_right ht.one_lt hu'
    have hu₁ : u∣y := hu ▸ dvd_mul_left ..
    have ht' : t≠s := by rintro rfl;exact hc (hu ▸ dvd_mul_right ..)
    have hx : s*u*k ∣ s*y*k := Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ hu₁) _
    obtain ⟨S,H,Hy⟩ := ih u hu₀ (fun hh => ho (hh.trans hx)) (fun hh => hc (hh.trans hu₁))
    have hx' : s*t*(u*k)=s*y*k := by rw [hu];ring
    have ht₀ : ¬2∣t := fun hh => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (hh.trans (hu ▸ dvd_mul_right ..)) _) _)
    have h₂ := log_step (by have := ht.two_le;omega : 3≤t) hu'
    rw [←hu] at h₂
    let e := Entry.mk s t (u*k)
    refine ⟨insert e S,?_,?_⟩
    case refine_2 =>
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact rfl
      exact Hy b hb
    constructor
    · exact (card_insert_le ..).trans ((Nat.add_le_add_right H.len 1).trans h₂)
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · have ho' : ¬2∣s*t*(u*k) := by rwa [hx']
        exact ⟨hs,ht,fun h => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _),ht₀,
          ht',fun h => ho' (dvd_mul_of_dvd_right h _),hx'.le⟩
      obtain ⟨h₁,h₃,h₄,h₅,h₆,h₇,h₈⟩ := H.sound _ hb
      exact ⟨h₁,h₃,h₄,h₅,h₆,h₇,
        h₈.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu₀.le))⟩
    intro B d hB hd he
    have hi := H.bound B d hB hd (fun b hb => he b (mem_insert_of_mem hb))
    have hj := le_of_not_gt (he e (mem_insert_self ..))
    have hk : 0<k := by by_contra! ht;rw [show k=0 by omega,mul_zero] at ho;simp at ho
    have h₁ : w d (s*(u*k))+w d (t*(u*k)) ≤ w d (s*t*(u*k))+w d (u*k)+tax B := by
      unfold w
      rw [mul_assoc s (u*k),mul_assoc t (u*k),mul_assoc (s*t),mul_assoc s]
      exact bound_log hs.pos ht.pos (Nat.mul_pos (Nat.mul_pos hu' hk) hd) hB hj
    have h₃ := mul_le_mul_of_nonneg_right
      (show (Nat.log 3 u : ℝ)+1≤Nat.log 3 y by exact_mod_cast h₂)
      (show 0≤tax B by exact Real.log_nonneg (by exact_mod_cast hB))
    rw [hx',←mul_assoc t,←hu,←mul_assoc s] at h₁
    linarith only [hi,h₁,h₃]

theorem Base.stripe (h : Base 2 q r B) (hq : usable q) (hl : l=5 ∨ l=7)
    (ha : mult 2 r ≤ B*mult 2 (l*r)) :
    ∃ S : Finset Entry, S.card≤Nat.log 3 q ∧ ∀ d, Slice l r d → 0<d →
      (∀ u∈S, u.sound (3*q) ∧ u.s=3 ∧ u.s*u.t*u.w*d<2*(2*q*r)) ∧
      ((∀ u∈S, ¬u.dip B d) →
        W (3*d) ≤ price 2 q r + (1+(Nat.log 3 q:ℝ))*tax B + W (2*(l*r))) := by
  obtain ⟨y,hy⟩ := find_y hq hl
  have h₀ := no_two (by decide : ¬2∣3) hy.1
  obtain ⟨S,H,hs⟩ := fixed_plan Nat.prime_three (show ¬2∣3*y*1 by rwa [mul_one]) hy.2.1
  refine ⟨S,H.len.trans (Nat.log_mono_right hy.2.2.1),?_⟩
  intro d hd hd'
  obtain ⟨he₁,he₂⟩ := hy.bound hd h.hr.pos
  refine ⟨?_,?_⟩
  · intro u hu
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.sound _ hu
    rw [mul_one] at h₇
    refine ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇.trans (Nat.mul_le_mul_left _ hy.2.2.1)⟩,?_,?_⟩
    · exact hs _ hu
    apply (Nat.mul_le_mul_right d h₇).trans_lt
    rwa [←mul_assoc 2,←mul_assoc 2]
  intro hn
  have h₁ := H.bound B d h.hb hd' hn
  unfold w at h₁
  simp only [mul_one,one_mul] at h₁
  have h₂ := bound_log (by decide : 0<2) (by omega : 0<l) h.hr.pos h.hb ha
  have h₃ := W_mono hd' hd.2
  have h₄ := W_mono (Nat.mul_pos h.hq.pos h.hr.pos) he₁
  have h₅ := W_mono (Nat.mul_pos (Nat.mul_pos (by decide : 0<3)
    (by have := hy.1;omega : 0<y)) hd')
    (show 3*y*d≤2*(2*q*r) by rw [←mul_assoc 2,←mul_assoc 2];exact he₂.le)
  have h₆ := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.log_mono_right (b:=3) hy.2.2.1))
    (show 0≤tax B by exact Real.log_nonneg (by exact_mod_cast h.hb))
  have h₇ := h.logbound
  unfold W at h₃ h₄ h₅ h₇ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.find_y
#print axioms A211384OddTriple.Weighted.Base.stripe
