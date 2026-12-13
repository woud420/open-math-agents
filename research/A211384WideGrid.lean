import A211384WideArcCurve

/-!
# Exact remainder tests from earlier multiples in a short interval

Assume every scaled term Q·a(n) with M−w≤n≤M lies in [A−W,A).
If M%t≤w and Q·a(t)>W, division by Q·a(t) recovers the deficit
at the last multiple of t. Consequently the residues at any two
such moduli have the same order as M%t. Their difference is a
multiple of Q·a(g) and has size at least Q·a(g) times the number
of intervening multiples of g, for any common index divisor g.
-/

namespace A211384Wide
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384BoxUpper
set_option maxHeartbeats 1900000

def Grid (A Q M w W : ℕ) : Prop :=
  0<Q ∧ ∀ n : ℕ, M≤n+w → n≤M → Q*a n<A ∧ A≤Q*a n+W

def Sample (Q M w W t : ℕ) : Prop :=
  M%t≤w ∧ W<Q*a t

variable {A Q M w W t s : ℕ}

theorem Grid.value (h : Grid A Q M w W) (ht : Sample Q M w W t) :
    0<A%(Q*a t) ∧ A%(Q*a t)≤W ∧
    Q*a (M-M%t)+A%(Q*a t)=A := by
  have h₀ := Nat.mod_add_div M t
  obtain ⟨hr,hw⟩ := ht
  obtain ⟨h₁,h₂⟩ := h.2 (M-M%t) (by omega) (by omega)
  have h₃ : Q*a t∣Q*a (M-M%t) := mul_dvd_mul dvd_rfl (term_dvd ⟨M/t,by omega⟩)
  have h₄ : A%(Q*a t)=A-Q*a (M-M%t) := by
    have h₅ : A-Q*a (M-M%t) ≡ A [MOD Q*a t] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (by
        rw [show A-(A-Q*a (M-M%t))=Q*a (M-M%t) by omega]
        exact h₃)
    unfold Nat.ModEq at h₅
    rw [Nat.mod_eq_of_lt (by omega : A-Q*a (M-M%t)<Q*a t)] at h₅
    exact h₅.symm
  omega

theorem Grid.order (h : Grid A Q M w W)
    (ht : Sample Q M w W t) (hs : Sample Q M w W s) :
    A%(Q*a t) ≤ A%(Q*a s) ↔ M%t ≤ M%s := by
  have h₀ := (h.value ht).2.2
  have h₁ := (h.value hs).2.2
  have h₂ : Q*a (M-M%s)≤Q*a (M-M%t) ↔ M-M%s≤M-M%t :=
    (Nat.mul_le_mul_left_iff h.1).trans SuperGrowth.increasing.le_iff_le
  have h₃ := Nat.mod_add_div M t
  have h₄ := Nat.mod_add_div M s
  omega

theorem multiple_spacing {g m n : ℕ} (hg : 0<g) (hmn : m≤n)
    (hm : g∣m) (hn : g∣n) :
    a g ∣ a n-a m ∧ a g * (n-m) ≤ g * (a n-a m) := by
  have h₀ : a g ∣ a n-a m := Nat.dvd_sub (term_dvd hn) (term_dvd hm)
  obtain ⟨j,rfl⟩ := hm
  obtain ⟨k,rfl⟩ := hn
  have hjk := Nat.le_of_mul_le_mul_left hmn hg
  have h₁ : StrictMono (fun i : ℕ => a (g*i)/a g) := by
    intro i l hil
    apply Nat.lt_of_mul_lt_mul_left (a:=a g)
    dsimp
    rw [Nat.mul_div_cancel' (term_dvd (dvd_mul_right ..)),
      Nat.mul_div_cancel' (term_dvd (dvd_mul_right ..))]
    exact SuperGrowth.increasing (Nat.mul_lt_mul_of_pos_left hil hg)
  have h₂ := Nat.mul_le_mul_left (a g) (h₁.add_le_nat (k-j) j)
  rw [Nat.sub_add_cancel hjk,mul_add,Nat.mul_div_cancel' (term_dvd (dvd_mul_right ..)),
    Nat.mul_div_cancel' (term_dvd (dvd_mul_right ..))] at h₂
  refine ⟨h₀,?_⟩
  rw [←Nat.mul_sub,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Grid.spacing (h : Grid A Q M w W)
    (ht : Sample Q M w W t) (hs : Sample Q M w W s)
    (hr : M%t≤M%s) {g : ℕ} (hg : 0<g) (h₁ : g∣M-M%t) (h₂ : g∣M-M%s) :
    Q*a g ∣ A%(Q*a s)-A%(Q*a t) ∧
    Q*a g*(M%s-M%t) ≤ g*(A%(Q*a s)-A%(Q*a t)) := by
  have h₃ := (h.value ht).2.2
  have h₄ := (h.value hs).2.2
  have h₅ := Nat.mod_add_div M t
  have h₆ := Nat.mod_add_div M s
  obtain ⟨hd,hg'⟩ := multiple_spacing hg (by omega) h₂ h₁
  rw [show A%(Q*a s)-A%(Q*a t)=Q*(a (M-M%t)-a (M-M%s)) by rw [Nat.mul_sub];omega]
  rw [show M-M%t-(M-M%s)=M%s-M%t by omega] at hg'
  refine ⟨mul_dvd_mul dvd_rfl hd,?_⟩
  rw [mul_assoc,mul_left_comm g]
  exact Nat.mul_le_mul_left _ hg'

#print axioms Grid.spacing
end A211384Wide
