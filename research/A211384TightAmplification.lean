import A211384TightProduct

/-!
# An obstruction at the fourth multiplier

If every quotient Q(j,t) agrees with Q(j,t−1), for a prime t,
then Q(j,t) is divisible by a(j). The fourth quotient cannot equal
a(4), since the terms at 2t−1 and 4t−2 would then be incompatible.
This improvement propagates across all successive factors up to
the first increase larger than a doubling.
-/

namespace A211384Product
open Finset SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1500000

variable {u v k j t : ℕ}

private theorem quarter (ht : 3≤t) (he : a t = a (t-1)+1)
    (he₂ : Q 2 t = Q 2 (t-1)) (h₂ : 3 ∣ Q 2 t) (h₄ : 6 ∣ Q 4 t) :
    12 ≤ Q 4 t := by
  have ht₀ : 0<a t := (Nat.zero_le _).trans_lt (increasing (by omega : 0<t))
  have hq₂ : 0<Q 2 t := Nat.pos_of_mul_pos_right (show 0<Q 2 t*a t by
    rw [mul_Q];exact (Nat.zero_le _).trans_lt (increasing (by omega : 0<2*t)))
  have hq₂₄ : Q 2 t < Q 4 t := Nat.lt_of_mul_lt_mul_right (show Q 2 t*a t < Q 4 t*a t by
    rw [mul_Q,mul_Q];exact increasing (by omega))
  by_contra! hn
  have h₂' : Q 2 t = 3 := by omega
  have h₄' : Q 4 t = 6 := by omega
  have h₁ := mul_Q 2 (t-1)
  have h₃ := mul_Q 2 t
  have h₅ := mul_Q 4 t
  rw [←he₂,h₂'] at h₁
  rw [h₂'] at h₃
  rw [h₄'] at h₅
  have h₆ := increasing (by omega : 2*(t-1)<2*t-1)
  have h₇ := increasing (by omega : 2*t-1<2*t)
  have h₈ := increasing (by omega : 2*(2*t-1)<4*t)
  have ht' : t≤a t := increasing.id_le _
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ a (2*t-1))
  have hd : 3 ∣ a (2*(2*t-1)) :=
    (by decide : 3 ∣ a 2).trans (term_dvd (dvd_mul_right ..))
  have hd' := hc.mul_dvd_of_dvd_of_dvd hd (term_dvd (dvd_mul_left ..))
  have hl := Nat.le_of_dvd ((Nat.zero_le _).trans_lt
    (increasing (by omega : 0<2*(2*t-1)))) hd'
  omega

private theorem stable (hj : 0<j) (ht : 3≤t) (he : a t = a (t-1)+1)
    (h₁ : Q j t < a (t-1)) (h₂ : a (j*t) < a (j*(t-1))+a t) :
    Q j t = Q j (t-1) ∧ a j ∣ Q j t := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left (show t-1<t by omega) hj)
  have h₃ := mul_Q j (t-1)
  have h₄ := mul_Q j t
  rw [he,mul_add,mul_one] at h₄
  have h₅ : Q j t = Q j (t-1) := by
    rcases lt_trichotomy (Q j t) (Q j (t-1)) with h|h|h
    · have hh := Nat.mul_le_mul_right (a (t-1)) (show Q j t+1 ≤ Q j (t-1) by omega)
      rw [add_mul,one_mul] at hh
      omega
    · exact h
    have hh := Nat.mul_le_mul_right (a (t-1)) (show Q j (t-1)+1 ≤ Q j t by omega)
    rw [add_mul,one_mul] at hh
    omega
  rw [←h₅] at h₃
  have hd : a j ∣ a (j*t)-a (j*(t-1)) :=
    Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_right ..))
  exact ⟨h₅, by rwa [show a (j*t)-a (j*(t-1))=Q j t by omega] at hd⟩

def Gradual (k : ℕ) : Prop :=
  ∀ i, 4 ≤ i → i<k → a (i+1)≤2*a i

theorem increment (hk : 4≤k) (hg : Gradual k) (ht : t.Prime) (ht₃ : 3≤t)
    (hq : Q k t < a (t-1)) :
    2*a k ≤ Q k t ∨ ∃ j, 2≤j ∧ j≤k ∧ a (j*(t-1))+a t ≤ a (j*t) := by
  have he := OMA.A211384.prime_increment t ht₃ ht
  have ht₀ : 0<t := by omega
  have mono : StrictMono (fun i => Q i t) := by
    intro i j hij
    exact Nat.lt_of_mul_lt_mul_right (show Q i t*a t < Q j t*a t by
      rw [mul_Q,mul_Q];exact increasing (Nat.mul_lt_mul_of_pos_right hij ht₀))
  by_cases h : ∃ j, 2≤j ∧ j≤k ∧ a (j*(t-1))+a t ≤ a (j*t)
  · exact .inr h
  left
  have h' (j : ℕ) (hj : 2≤j) (hj' : j≤k) :=
    stable (by omega : 0<j) ht₃ he ((mono.monotone hj').trans_lt hq)
      (lt_of_not_ge fun hh => h ⟨j,hj,hj',hh⟩)
  suffices ∀ i, 4 ≤ i → i≤k → 2*a i ≤ Q i t from this k hk le_rfl
  intro i hi
  induction i,hi using Nat.le_induction with
  | base =>
    intro h₄
    have hf := h' 4 (by omega) h₄
    have hs := h' 2 (by omega) (by omega)
    rw [show a 4 = 6 by decide] at hf ⊢
    rw [show a 2 = 3 by decide] at hs
    exact quarter ht₃ he hs.1 hs.2 hf.2
  | succ i hi ih =>
    intro hik
    have h₀ := (hg i hi hik).trans (ih (by omega))
    have h₁ := h₀.trans_lt (mono (Nat.lt_succ_self i))
    obtain ⟨s,hs⟩ := (h' (i+1) (by omega) hik).2
    change a (i+1)<Q (i+1) t at h₁
    rw [hs] at h₁ ⊢
    have h₂ : 1<s := Nat.lt_of_mul_lt_mul_left (show a (i+1)*1 < a (i+1)*s by simpa using h₁)
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ h₂

private theorem count {u v k : ℕ} {S : Finset ℕ} (hu : 0<u)
    (hS : ∀ t∈S, u<t ∧ t≤v) (hw : (k-1)*(v-u)≤u)
    (h : ∀ t∈S, ∃ j, 2≤j ∧ j≤k ∧ a (j*(t-1))+a u≤a (j*t)) :
    (#S+2)*a u ≤ a (k*v) ∨ k<2 ∨ v<u := by
  by_cases h₀ : k<2 ∨ v<u
  · exact .inr h₀
  left
  push Not at h₀
  have hu₀ : 0<a u := hu.trans_le (increasing.id_le _)
  have hd : 2*a u ≤ a (2*u) := by
    have hz := increasing (by omega : u<2*u)
    obtain ⟨n,hn⟩ := term_dvd (dvd_mul_left u 2)
    rw [hn] at hz ⊢
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (show 1<n from Nat.lt_of_mul_lt_mul_left
      (show a u*1 < a u*n by simpa using hz))
  choose! j h₂ hk hc using h
  have inj (x : ℕ) (hx : x∈S) (y : ℕ) (hy : y∈S)
      (he : j x*x < j y*y) : j x*x ≤ j y*(y-1) := by
    obtain ⟨hx₀,hx₁⟩ := hS x hx
    obtain ⟨hy₀,hy₁⟩ := hS y hy
    have hx₂ := hk x hx
    have hy₂ := hk y hy
    have sep (b c : ℕ) (hb : b<c) (hc : c≤k) : b*v≤c*u := by
      have ha := (Nat.mul_le_mul_right (v-u) (show b≤k-1 by omega)).trans hw
      have hd' := Nat.mul_le_mul_right u (show b+1≤c by omega)
      rw [Nat.add_mul,Nat.one_mul] at hd'
      rw [Nat.mul_sub] at ha
      omega
    rcases lt_trichotomy (j x) (j y) with hlt|heq|hgt
    · exact (Nat.mul_le_mul_left _ hx₁).trans
        ((sep _ _ hlt hy₂).trans (Nat.mul_le_mul_left _ (by omega)))
    · rw [heq] at he ⊢
      exact Nat.mul_le_mul_left _ (by have := Nat.lt_of_mul_lt_mul_left he; omega)
    exact (he.not_ge ((Nat.mul_le_mul_left _ hy₁).trans
      ((sep _ _ hgt hx₂).trans (Nat.mul_le_mul_left _ hx₀.le)))).elim
  have dis (x : ℕ) (hx : x∈S) (y : ℕ) (hy : y∈S) (hxy : x≠y) :
      a (j x*x) + a u ≤ a (j y*y) ∨ a (j y*y)+a u ≤ a (j x*x) := by
    rcases lt_trichotomy (j x*x) (j y*y) with lt|eq|gt
    · exact .inl ((Nat.add_le_add_right (increasing.monotone (inj x hx y hy lt)) _).trans
        (hc y hy))
    · have hs : j x = j y := by
        have h₁ := h₂ x hx
        have h₂' := h₂ y hy
        have hx' := hS x hx
        have hy' := hS y hy
        have hf {b c u' v' : ℕ} (hb : b<c) (hc : c≤k) (hv' : v'≤v) (hu' : u<u') :
            b*v' < c*u' := by
          have ha := (Nat.mul_le_mul_right (v-u) (show b≤k-1 by omega)).trans hw
          have hd' := Nat.mul_le_mul_right u (show b+1≤c by omega)
          rw [Nat.add_mul,Nat.one_mul] at hd'
          rw [Nat.mul_sub] at ha
          exact ((Nat.mul_le_mul_left _ hv').trans (by omega : b*v ≤ c*u)).trans_lt
            (Nat.mul_lt_mul_of_pos_left hu' (by omega))
        exact le_antisymm (le_of_not_gt fun hg => eq.symm.not_lt (hf hg (hk x hx) hy'.2 hx'.1))
          (le_of_not_gt fun hg => eq.not_lt (hf hg (hk y hy) hx'.2 hy'.1))
      rw [hs] at eq
      exact (hxy (Nat.eq_of_mul_eq_mul_left (by have := h₂ y hy;omega) eq)).elim
    exact .inr ((Nat.add_le_add_right (increasing.monotone (inj y hy x hx gt)) _).trans
      (hc x hx))
  let f (x : ℕ) := a (j x*x)/a u
  have flt {x y : ℕ} (hle : a (j x*x)+a u≤a (j y*y)) : f x < f y := by
    apply (Nat.le_div_iff_mul_le hu₀).mpr
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self ..) _).trans hle
  have h₁ : 2*a u ≤ a (k*v) :=
    hd.trans (increasing.monotone (Nat.mul_le_mul h₀.1 h₀.2))
  have hcard : #S ≤ #(Ioc 2 (a (k*v)/a u)) := by
    apply card_le_card_of_injOn f
    · intro x hx
      have hx' := hS x hx
      exact mem_Ioc.mpr ⟨(Nat.le_div_iff_mul_le hu₀).mpr (by
        rw [Nat.succ_mul]
        exact (Nat.add_le_add_right (hd.trans (increasing.monotone
          (Nat.mul_le_mul (h₂ x hx) (by omega)))) _).trans (hc x hx)),
        Nat.div_le_div_right (increasing.monotone (Nat.mul_le_mul (hk x hx) hx'.2))⟩
    intro x hx y hy he
    by_contra hxy
    exact (dis x hx y hy hxy).elim (fun h => (flt h).ne he) (fun h => (flt h).ne he.symm)
  rw [Nat.card_Ioc] at hcard
  have := (Nat.le_div_iff_mul_le hu₀).mpr h₁
  exact (Nat.le_div_iff_mul_le hu₀).mp (by omega)

theorem amplified (hu : 2≤u) (huv : u≤v) (hw : (k-1)*(v-u)≤u)
    (hk : 4≤k) (hg : Gradual k) {S : Finset ℕ}
    (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v) :
    min (2*a k) (#S+2) * a u ≤ a (k*v) := by
  by_contra! hn
  have hc : #S ≤ v-u := by
    rw [← Nat.card_Ioc]
    exact card_le_card (fun t ht => mem_Ioc.mpr (hS t ht).2)
  have hu' : #S+2 ≤ a u := by
    have := (Nat.mul_le_mul_right (v-u) (show 3≤k-1 by omega)).trans hw
    exact le_trans (show #S+2 ≤ u by omega) (increasing.id_le u)
  have hh (t : ℕ) (ht : t∈S) : ∃ j, 2≤j ∧ j≤k ∧ a (j*(t-1))+a u≤a (j*t) := by
    obtain ⟨htp,ht₁,ht₂⟩ := hS t ht
    have h₁ := (increasing.monotone (Nat.mul_le_mul_left k ht₂)).trans_lt hn
    have h₂ : Q k t < min (2*a k) (#S+2) := by
      apply Nat.lt_of_mul_lt_mul_right (a:=a t)
      rw [mul_Q]
      exact h₁.trans_le (Nat.mul_le_mul_left _ (increasing ht₁).le)
    have h₃ := h₂.trans_le ((min_le_right ..).trans
      (hu'.trans (increasing.monotone (show u≤t-1 by omega))))
    obtain ⟨j,hj,hj',hc'⟩ := (increment hk hg htp (by omega) h₃).resolve_left
      (h₂.trans_le (min_le_left ..)).not_ge
    exact ⟨j,hj,hj',(Nat.add_le_add_left (increasing ht₁).le _).trans hc'⟩
  have h₁ := (count (by omega : 0<u) (fun t ht => (hS t ht).2) hw hh).resolve_right (by omega)
  exact hn.not_ge ((Nat.mul_le_mul_right _ (min_le_right ..)).trans h₁)

end A211384Product

#print axioms A211384Product.amplified
