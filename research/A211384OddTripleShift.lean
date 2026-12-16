import A211384OddTripleBulk

/-!
# Changing the base of comparison between the rows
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

def First (p P : ℕ) : Prop :=
  201*p≤200*P ∧ 100*P≤101*p ∧ ¬2∣P ∧ ¬5∣P ∧ ¬7∣P

def Mid (p P x : ℕ) : Prop :=
  x.Prime ∧ 1009*P≤700*x ∧ 1000*x≤1944*p

def Last (p q P l x y : ℕ) : Prop :=
  ¬2∣y ∧ ¬x∣y ∧ q*P≤p*(y*l) ∧ p*(y*l)≤q*P+28*p

def Shift (p P r d : ℕ) : Prop :=
  p*r≤P*d ∧ 200*(P*d)≤201*(p*r)

theorem first (hp : 2000≤p) : ∃ P, First p P := by
  let k := 2*(201*p/400)+1
  have hk : 201*p≤200*k+200 ∧ 200*k≤201*p+200 ∧ ¬2∣k := by unfold k;omega
  unfold First
  by_cases h : ¬5∣k+2 ∧ ¬7∣k+2
  · exact ⟨k+2,by omega,by omega,by omega,h⟩
  by_cases h' : ¬5∣k+4 ∧ ¬7∣k+4
  · exact ⟨k+4,by omega,by omega,by omega,h'⟩
  exact ⟨k+6,by omega,by omega,by omega,by omega,by omega⟩

theorem First.mid (hp : 2000≤p) (h : First p P) : ∃ x, Mid p P x := by
  obtain ⟨h₀,h₁,_⟩ := h
  obtain ⟨x,hx,h₂,h₃⟩ := select (by omega : 11≤101*P/100)
  exact ⟨x,hx,by omega,by omega⟩

theorem Mid.last (hp : 2000≤p) (hf : First p P) (h : Mid p P x) (hl : l=5 ∨ l=7)
    (q : ℕ) : ∃ y, Last p q P l x y := by
  have h₀ := hf.1
  have h₁ := h.2.1
  have h₂ : 0<p*l := Nat.mul_pos (by omega) (by omega)
  let v := q*P/(p*l)
  have hv : v*(p*l)≤q*P := Nat.div_mul_le_self _ _
  have hv' : q*P<(v+1)*(p*l) := (Nat.lt_mul_div_succ (q*P) h₂).trans_eq (mul_comm ..)
  let u := 2*((v+1)/2)+1
  have hu : v+1≤u ∧ u≤v+2 ∧ ¬2∣u := by unfold u;omega
  have h : ∃ y, v+1≤y ∧ y≤v+4 ∧ ¬2∣y ∧ ¬x∣y := by
    by_cases hd : x∣u
    · refine ⟨u+2,by omega,by omega,by omega,fun he => ?_⟩
      have hh := Nat.dvd_sub he hd
      rw [show u+2-u=2 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0<2) hh
      omega
    exact ⟨u,hu.1,by omega,hu.2.2,hd⟩
  obtain ⟨y,ha,hb,hc,hd⟩ := h
  refine ⟨y,hc,hd,?_,?_⟩
  · rw [mul_left_comm]
    exact hv'.le.trans (Nat.mul_le_mul_right _ ha)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_right _ hb).trans
  rw [add_mul]
  exact Nat.add_le_add hv (by rcases hl with rfl|rfl <;> omega)

theorem Shift.d_range (hp : 2000≤p) (hf : First p P) (h : Shift p P r d) : d≤r := by
  have h₀ := Nat.mul_le_mul_right d hf.1
  have h₁ := h.2
  by_contra! hh
  have h₂ := Nat.mul_lt_mul_of_pos_left hh (by omega : 0<p)
  nlinarith only [h₀,h₁,h₂]

theorem Last.product (hp : 2000≤p) (hq : p<q) (hf : First p P)
    (hm : Mid p P x) (h : Last p q P l x y) (hd : Shift p P r d)
    (hr : 0<r) :
    q*r≤y*l*d ∧ x*y*l*d<2*(p*q*r) ∧ y*l≤2*q := by
  have h₀ := hf.1
  have h₁ := hf.2.1
  have h₂ := hd.1
  have h₃ := hd.2
  have h₄ := hd.d_range hp hf
  obtain ⟨_,_,h₅,h₆⟩ := h
  have hp' : 0<p := by omega
  have h₇ := Nat.mul_le_mul_right d h₅
  have h₈ := Nat.mul_le_mul_right d h₆
  have h₉ : y*l≤2*q := by
    apply Nat.le_of_mul_le_mul_left _ hp'
    nlinarith only [Nat.mul_le_mul_left q h₁,Nat.mul_le_mul_left p (by omega : 2000≤q),h₆]
  refine ⟨?_,?_,h₉⟩
  · apply Nat.le_of_mul_le_mul_left _ hp'
    nlinarith only [h₇,Nat.mul_le_mul_left q h₂]
  have hu : 100*(y*l*d)≤102*(q*r) := by
    apply Nat.le_of_mul_le_mul_left _ hp'
    have ht : 2000*d ≤ q*r :=
      Nat.mul_le_mul (by omega) h₄
    nlinarith only [h₈,Nat.mul_le_mul_left q h₃,Nat.mul_le_mul_left p ht]
  have hv := Nat.mul_le_mul hm.2.2 hu
  nlinarith only [hv,Nat.mul_pos (Nat.mul_pos hp' (by omega : 0<q)) hr]

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.first
#print axioms A211384OddTriple.Weighted.First.mid
#print axioms A211384OddTriple.Weighted.Mid.last
#print axioms A211384OddTriple.Weighted.Last.product
