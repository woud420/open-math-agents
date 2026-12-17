import A211384Dyn19AllLink

/-!
# A shifted reciprocal chain for the exceptional difference two

Take the reverse orientation n=lq, n−1=kp. Write X=a(p), Y=a(q).
When U=V+2, the width D=Y−X satisfies VD=2X+1. Between p−1 and
q−1 there is the same width D. A chain of two links cannot fit if
one endpoint is strict, since it then has width at most D−1.
-/
namespace A211384Dyn19.Uniform
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Adjacent
open A211384GreedyTable.Fifth
set_option maxHeartbeats 4000000
variable {p q n k l m u b c C X Y d t U V : ℕ}

structure Reverse (n p q l V : ℕ) : Prop extends Pair n p q (l+3) l (V+2) V where
  n_eq : n=l*q
  prev : n-1=(l+3)*p
  now : a n=a q*V
  before : a (n-1)=a p*(V+2)

theorem Reverse.identity (h : Reverse n p q l V) :
    V*(a q-a p)=2*a p+1 := by
  have h₀ := h.bad.2.2.2.2
  rw [h.now,h.before,mul_add] at h₀
  rw [Nat.mul_sub,mul_comm V,mul_comm V,mul_comm 2]
  omega

theorem Reverse.parameters (h : Reverse n p q l V) :
    17≤V ∧ 4≤l ∧ q<2*p ∧ 3*p+1=l*(q-p) := by
  have hn : 5000000<n := lt_of_not_ge fun hh => bounded n hh h.bad
  have hp := h.odd
  have hq := h.sep
  have hx := h.prev
  have hy := h.n_eq
  have h₀ : 0<l := Nat.pos_of_mul_pos_right (show 0<l*q by omega)
  have h₁ : 4*p≤n := (Nat.mul_le_mul_right p (by omega : 4≤l+3)).trans h.high
  have h₂ : 17≤V := by
    have hg := large_grid h₁ h.bad
    have hh := h.bad.2.2.2.2
    rw [h.before] at hh
    have : p≤a p := increasing.id_le _
    by_contra! hv
    have hg' := Nat.mul_le_mul_left (a p) (show V+2≤18 by omega)
    rw [mul_comm (a p) 18] at hg'
    omega
  have h₃ : q<2*p := by
    by_contra! hd
    have ht := Nat.mul_le_mul_right (a p) (mult_lower (by omega : 0<p) 2)
    rw [←mult_eq] at ht
    have := increasing.monotone hd
    have hi := h.identity
    have : p≤a p := increasing.id_le _
    have := Nat.mul_le_mul h₂ (show a p≤a q-a p by omega)
    omega
  rw [add_mul] at hx
  have h₄ : 3*p+1=l*(q-p) := by rw [Nat.mul_sub];omega
  have h₅ : 4≤l := by
    by_contra! hd
    have := Nat.mul_le_mul (show l≤3 by omega) (show q-p≤p by omega)
    omega
  exact ⟨h₂,h₅,h₃,h₄⟩

theorem Reverse.predecessors (h : Reverse n p q l V)
    {b : ℕ} (hp : b∣p-1) (hq : b∣q-1) : a b∣3 := by
  have ht := h.odd
  have hz := h.sep
  have hr := residue (by omega) ht h.right h.left h.bad h.now h.before
    (term_dvd hq) (term_dvd hp)
  have hv := (Nat.modEq_iff_dvd' (by omega : V≤V+2+1)).mp hr
  rwa [show V+2+1-V=3 by omega] at hv

theorem Reverse.separated (h : Reverse n p q l V) : 4<q-p := by
  have ht := h.odd
  have hz := h.sep
  have hp := h.left.eq_two_or_odd.resolve_left (by omega)
  have hq := h.right.eq_two_or_odd.resolve_left (by omega)
  have hn := h.parameters.2.2.2
  by_contra! hd
  rcases (show q-p=2 ∨ q-p=4 by omega) with e|e
  · rw [e] at hn
    have hd₀ : p*q<n := by rw [h.n_eq];exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hh := h.bad.2.2.2.2
    have hg : (a p).Coprime (a q) := by
      have hc : (a (n-1)).Coprime (a n) := by rw [hh];simp
      exact (hc.of_dvd_left (show a p∣a (n-1) by rw [h.before];exact dvd_mul_right ..)).of_dvd_right
        (show a q∣a n by rw [h.now];exact dvd_mul_right ..)
    have h₀ := hg.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right p q)) (term_dvd (dvd_mul_left q p))
    have h₁ := (Nat.le_of_dvd (pos _ (Nat.mul_pos h.left.pos h.right.pos)) h₀).trans_lt (increasing hd₀)
    rw [h.now,mul_comm (a q)] at h₁
    have h₂ := Nat.lt_of_mul_lt_mul_right h₁
    have h₃ := increasing (show p<p+1 by omega)
    have h₄ := increasing (show p+1<q by omega)
    have h₅ := Nat.mul_le_mul_left V (show 2≤a q-a p by omega)
    rw [h.identity] at h₅
    omega
  rw [e] at hn
  have h₀ := h.predecessors (by omega : 4∣p-1) (by omega : 4∣q-1)
  rw [show a 4=6 by decide] at h₀
  omega

theorem widths (hx : 3≤X) (hxy : X+2≤Y) (hv : 17≤V)
    (h : V*(Y-X)=2*X+1) (hw : 2*(X-1)*(Y-2)≤Y*V*(Y-X-1)) : False := by
  rw [mul_assoc Y, Nat.mul_sub V,mul_one,h] at hw
  have h₀ : 2*X+1-V≤2*X-9 := by omega
  have h₁ := hw.trans (Nat.mul_le_mul_left Y h₀)
  have h₂ : V≤2*X+1 := by
    have := Nat.le_mul_of_pos_right V (show 0<Y-X by omega)
    omega
  generalize hz : X-1=x at h₁
  generalize ht : Y-2=y at h₁
  generalize hs : 2*X-9=s at h₁
  have ha : X=x+1 := by omega
  have hb : Y=y+2 := by omega
  have hc : s+7=2*x := by omega
  rw [hb,←hc] at h₁
  nlinarith only [h₁,hc,show x≤y by omega]

theorem Reverse.no_chain (h : Reverse n p q l V) (hm : p-1≤ m*u)
    (hj : (m+2)*u≤q-1) (hl : m+1≤l) : False := by
  have ht := h.odd
  have hz := h.sep
  have hp := OMA.A211384.prime_increment _ ht h.left
  have hq := OMA.A211384.prime_increment q (by omega) h.right
  have h₀ : 0< m*u := by omega
  have h₁ := Nat.pos_of_mul_pos_right h₀
  have h₂ := Nat.pos_of_mul_pos_left h₀
  have h₃ := Nat.mul_lt_mul_of_pos_left (show (m+2)*u<q by omega) (show 0<l by have := h.parameters.2.1;omega)
  have hh : (m+2-1)*((m+2)*u)<n := by
    rw [show m+2-1=m+1 by omega,h.n_eq]
    exact (Nat.mul_le_mul_right _ hl).trans_lt h₃
  have h₄ := chain h₁ h₂ 2 hh
  have h₅ : 2*a (m*u)*a ((m+2)*u)≤a n*(a ((m+2)*u)-a (m*u)) :=
    h₄.trans (Nat.mul_le_mul_right _ (increasing.monotone (Nat.sub_le n 1)))
  have h₇ := increasing.monotone hm
  have h₈ := increasing.monotone hj
  have h₉ : p-1< m*u ∨ (m+2)*u<q-1 := by
    rcases hm.eq_or_lt with e|e
    · rcases hj.eq_or_lt with f|f
      · have h₀ := h.predecessors (e.symm ▸ dvd_mul_left u m : u∣p-1)
          (by rw [←f];exact dvd_mul_left ..)
        have h₁ := Nat.le_of_dvd (by decide : 0<3) h₀
        have h₂ : u≤a u := increasing.id_le _
        have h₃ := h.separated
        rw [add_mul] at f
        have : u=3 ∨ u≤2 := by omega
        rcases this with he|he
        · rw [he,show a 3=4 by decide] at h₀
          omega
        omega
      exact .inr f
    exact .inl e
  rw [h.now] at h₅
  have h₁₀ := pos _ h₀
  have h₁₁ := pos _ (show 0<(m+2)*u by positivity)
  have h₁₂ : p≤a p := increasing.id_le _
  have h₁₃ := increasing (show p<p+1 by omega)
  have h₁₄ := increasing (show p+1<q by omega)
  apply widths (by omega : 3≤a p) (by omega : a p+2≤a q) h.parameters.1 h.identity
  rcases h₉ with e|e
  · have := increasing e
    have hw := widen h₁₀ h₁₁ (by omega : a p≤a (m*u)) (by omega : a ((m+2)*u)≤a q-1) h₅
    rw [show a q-1-a p=a q-a p-1 by omega] at hw
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)) (by omega : a q-2≤a q-1)).trans hw
  have := increasing e
  have hw := widen h₁₀ h₁₁ (by omega : a p-1≤a (m*u)) (by omega : a ((m+2)*u)≤a q-2) h₅
  rwa [show a q-2-(a p-1)=a q-a p-1 by omega] at hw

end A211384Dyn19.Uniform
#print axioms A211384Dyn19.Uniform.Reverse.no_chain
