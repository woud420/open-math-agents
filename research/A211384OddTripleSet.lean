import A211384OddTripleList

/-!
# Two fixed finite sets of prime pairs below the drop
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
theorem Base.lines (h : Base p q r B) (hp : 2000≤p) (hq : p<q)
    (hf : First p P) (hm : Mid p P x)
    (hl : l=5 ∨ l=7) :
    ∃ S : Finset Entry, S.card ≤ 2*Nat.log 3 (2*q) ∧
      ∀ d, Shift p P r d → 1<d → (∀ u∈S, u.s*u.t*u.w*d<2*(p*q*r)) ∧
      (∀ u∈S, u.sound (2*(p*q))) ∧ ((∀ u∈S, ¬u.dip B d) →
    W (x*l*d) ≤ price p q r + (2*(Nat.log 3 (2*q):ℝ))*tax B + W (P*l*d)) := by
  obtain ⟨y,ht⟩ := hm.last hp hf hl q
  have h₄ : l.Prime := by rcases hl with rfl|rfl <;> decide
  have h₅ : ¬l∣P := by rcases hl with rfl|rfl;exact hf.2.2.2.1;exact hf.2.2.2.2
  have h₆ : ¬2∣x := fun hh => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hm.1).mp hh
    have := hf.1
    have := hm.2.1
    omega
  have h₇ : P≤2*q := by have := hf.2.1;omega
  obtain ⟨S,H⟩ := plan hm.1 (no_two (no_two h₆ ht.1) (by omega : ¬2∣l)) ht.2.1
  obtain ⟨T,J⟩ := plan h₄ (show ¬2∣l*P*1 by rw [mul_one];exact no_two (by omega) hf.2.2.1) h₅
  have hv := Nat.le_mul_of_pos_right y h₄.pos
  have ht' : y*l ≤ 2*q := by
    have hh := hf.2.1
    have hr := ht.2.2
    apply Nat.le_of_mul_le_mul_left _ h.hp.pos
    nlinarith only [Nat.mul_le_mul_left q hh,Nat.mul_le_mul_left p (by omega : 2000≤q),hr]
  refine ⟨S∪T,?_,?_⟩
  · apply (card_union_le ..).trans
    rw [two_mul]
    exact Nat.add_le_add (H.len.trans (Nat.log_mono_right (hv.trans ht')))
      (J.len.trans (Nat.log_mono_right h₇))
  intro d hd hd'
  obtain ⟨h₁,h₂,h₃⟩ := ht.product hp hq hf hm hd h.hr.pos
  have he₂ : l*P*1*d<2*(p*q*r) := by
    rw [mul_one,mul_assoc]
    have hc := Nat.mul_le_mul_left l hd.2
    have hh := Nat.mul_le_mul_right (p*r) (show 2000≤q by omega)
    rcases hl with rfl|rfl <;> nlinarith only [hc,hh,Nat.mul_pos h.hp.pos h.hr.pos]
  refine ⟨?_,?_,?_⟩
  · intro u hu
    rcases mem_union.mp hu with hs|hs
    · exact (Nat.mul_le_mul_right _ (H.sound _ hs).2.2.2.2.2.2).trans_lt h₂
    exact (Nat.mul_le_mul_right _ (J.sound _ hs).2.2.2.2.2.2).trans_lt he₂
  · intro u hu
    rcases mem_union.mp hu with hs|hs
    · obtain ⟨h₀,ha,hb,hc,hd,he,hv⟩ := H.sound _ hs
      refine ⟨h₀,ha,hb,hc,hd,he,hv.trans ?_⟩
      have hf₀ := hf.2.1
      have hv₀ := ht.2.2
      have hm₀ := hm.2.2
      have hy : 1000*(y*l) ≤ 1024*q := by
        apply Nat.le_of_mul_le_mul_left _ h.hp.pos
        nlinarith only [Nat.mul_le_mul_left q hf₀,hv₀,Nat.mul_le_mul_left p
          (show 2000≤q by omega)]
      have hy₀ := Nat.mul_le_mul hm₀ hy
      nlinarith only [hy₀,Nat.mul_pos h.hp.pos h.hq.pos]
    obtain ⟨h₀,ha,hb,hc,hd,he,hv⟩ := J.sound _ hs
    refine ⟨h₀,ha,hb,hc,hd,he,hv.trans ?_⟩
    have hf₀ := hf.2.1
    have hw := Nat.mul_le_mul_left p (show 2000≤q by omega)
    rcases hl with rfl|rfl <;> nlinarith only [hf₀,hw]
  intro he
  have he₁ := H.bound B d h.hb (by omega) (fun u hu => he u (mem_union_left _ hu))
  have he₃ := J.bound B d h.hb (by omega) (fun u hu => he u (mem_union_right _ hu))
  simp only [mul_one] at he₃
  rw [mul_comm l P] at he₃
  have hs := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.log_mono_right (b:=3) h₇))
    (show 0≤tax B by exact Real.log_nonneg (by exact_mod_cast h.hb))
  have hs' := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.log_mono_right (b:=3) (hv.trans h₃)))
    (show 0≤tax B by exact Real.log_nonneg (by exact_mod_cast h.hb))
  have h₈ := W_mono (Nat.mul_pos h.hp.pos h.hr.pos) hd.1
  have h₉ := W_mono (Nat.mul_pos h.hq.pos h.hr.pos) h₁
  have h₁₀ := W_mono (by omega : 0<d) (hd.d_range hp hf)
  have h₁₁ := W_mono (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm.1.pos (by
    have := ht.1;omega : 0<y)) h₄.pos) (by omega : 0<d)) h₂.le
  have ht' := h.logbound
  unfold w at he₁ he₃
  rw [one_mul] at he₃
  unfold tax at he₁ he₃ ⊢
  simp only [tax] at hs hs'
  unfold W at h₈ h₉ h₁₀ h₁₁ ht' ⊢
  linarith only [he₁,he₃,h₈,h₉,h₁₀,h₁₁,hs,hs',ht']

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Base.lines
