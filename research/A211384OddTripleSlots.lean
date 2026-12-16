import A211384OddTripleFactor

/-!
# Five comparisons of the tripling quotient against the doubling quotient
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


def slot (k : ℕ) := k=31 ∨ k=92 ∨ k=116 ∨ k=276 ∨ k=348

def span (r d : ℕ) := 31*d≤r ∧ r≤32*d

def Entry.valid (u : Entry) (q : ℕ) :=
  (u.s=2 ∧ (u.t=5 ∨ u.t=7) ∨ u.s=3) ∧
    u.t.Prime ∧ ¬2∣u.t ∧ u.t≤2*q ∧ 22≤u.w ∧ u.s*u.t*u.w<124*q

def wide (q : ℕ) := q=43 ∨ q=47 ∨ q=53 ∨ 59≤q

theorem fit_slot (hq : wide q) (hk : slot k) :
    ∃ y, ¬2∣y ∧ y≤2*q ∧ 32*q≤y*k ∧ 3*y*k<124*q := by
  unfold wide at hq
  rcases hk with rfl|rfl|rfl|rfl|rfl
  · exact ⟨2*((32*q+30)/62)+1,by omega⟩
  · exact ⟨2*((32*q+91)/184)+1,by omega⟩
  · exact ⟨2*((32*q+115)/232)+1,by omega⟩
  · by_cases he : q<60
    · by_cases hu : q=43
      · exact ⟨5,by omega⟩
      exact ⟨7,by omega⟩
    exact ⟨2*((32*q+275)/552)+1,by omega⟩
  by_cases he : q<76
  · by_cases hu : q<59
    · exact ⟨5,by omega⟩
    exact ⟨7,by omega⟩
  exact ⟨2*((32*q+347)/696)+1,by omega⟩

noncomputable def upper (q r B : ℕ) : ℝ :=
  price 2 q r + Nat.log 3 (2*q)*tax B

theorem Base.slot_bound (h : Base 2 q r B) (hq : wide q) (hk : slot k) :
    ∃ S : Finset Entry, S.card≤Nat.log 3 (2*q) ∧ (∀ u∈S, u.valid q) ∧
      ∀ d, span r d → (∀ u∈S, ¬u.dip B d) →
        W (3*k*d) + W r ≤ W (2*r) + W (k*d) + upper q r B := by
  obtain ⟨y,ho,hy,h₁,h₂⟩ := fit_slot hq hk
  have hk₀ : 22≤k := by unfold slot at hk;omega
  obtain ⟨S,H⟩ := odd_plan Nat.prime_three ho (by omega : 0<k)
  refine ⟨S,H.len.trans (Nat.log_mono_right hy),?_,?_⟩
  · intro u hu
    obtain ⟨hs,ht,ho',hw,he⟩ := H.sound u hu
    refine ⟨.inr hs,ht,ho',?_,hk₀.trans hw,he.trans_lt h₂⟩
    rw [hs,mul_assoc,mul_assoc] at he
    have ht' := Nat.mul_le_mul_left u.t hw
    exact (Nat.le_of_mul_le_mul_right (ht'.trans
      (Nat.le_of_mul_le_mul_left he (by decide))) (by omega)).trans hy
  intro d hd hn
  have hr := h.hr.pos
  obtain ⟨hd₀,hd₁⟩ := hd
  have hd' : 0<d := by omega
  have h₃ : q*r≤y*k*d := by
    nlinarith only [Nat.mul_le_mul_left q hd₁,Nat.mul_le_mul_right d h₁]
  have h₄ : 3*y*k*d<2*(2*q*r) := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right h₂ hd',Nat.mul_le_mul_left q hd₀]
  have h₅ := H.bound B d h.hb hd' hn
  have h₆ := W_mono (Nat.mul_pos h.hq.pos hr) h₃
  have h₇ := W_mono (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<3)
    (by omega : 0<y)) (by omega : 0<k)) hd') h₄.le
  have h₈ := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.log_mono_right (b:=3) hy))
    (show 0≤tax B by exact Real.log_nonneg (by exact_mod_cast h.hb))
  have h₉ := h.logbound
  unfold w at h₅
  unfold W at h₆ h₇ h₉ ⊢
  unfold upper
  linarith only [h₅,h₆,h₇,h₈,h₉]

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.fit_slot
#print axioms A211384OddTriple.Weighted.Base.slot_bound
