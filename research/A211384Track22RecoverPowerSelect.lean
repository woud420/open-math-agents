import A211384Track22RecoverPowerDiff

/-!
# Selecting exponent vectors of fixed total and comparing their coordinates
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {P : Finset ℕ} {v w : ℕ → ℕ} {T S : Finset (ℕ → ℕ)}
variable {H E R Y F c₀ : ℕ} {f : (ℕ → ℕ) → (ℕ → ℕ)}

structure PowerMatch (P : Finset ℕ) (H E F : ℕ) (v w : ℕ → ℕ) : Prop where
  bot : supportedExp P E v
  top : supportedExp P E w
  apart : ∀ p, 0 < v p → w p=0
  down : F*powerProd P H v ≤ F*powerProd P H w + powerProd P H w
  up : F*powerProd P H w ≤ F*powerProd P H v + powerProd P H v

theorem power_match (hp : StepPool P Y b)
    (hv : supportedExp P E v) (hw : supportedExp P E w)
    (h₁ : F*powerProd P H v ≤ F*powerProd P H w+powerProd P H w)
    (h₂ : F*powerProd P H w ≤ F*powerProd P H v+powerProd P H v) :
    PowerMatch P H E F (v-w) (w-v) :=
  ⟨hv.diff _,hw.diff _,fun p h => by simp only [Pi.sub_apply] at *;omega,
    power_cancel_close hp h₁,power_cancel_close hp h₂⟩

structure PowerChoice (P : Finset ℕ) (H E F R : ℕ) (S : Finset (ℕ → ℕ))
    (f : (ℕ → ℕ) → (ℕ → ℕ)) : Prop where
  card : #S=R
  good : ∀ v ∈ S, PowerMatch P H E F v (f v)
  total : ∀ v ∈ S, ∀ w ∈ S, (∑ p ∈ P, v p) = ∑ p ∈ P, w p

theorem power_select (hp : StepPool P Y b) (hb : b^(H*E*#P) < 2^c₀)
    (hs : c₀*(2*F+1)*((#P*E+1)*R)^2 < E^#P) :
    ∃ S f, PowerChoice P H E F R S f := by
  classical
  obtain ⟨T,ht,ht'⟩ := power_box P E
  have hh (v) (hv : v ∈ T) : 0 < powerProd P H v ∧ powerProd P H v < 2^c₀ :=
    let h := hp.powerBound (ht' v hv) H
    ⟨h.1,h.2.2.1.trans_lt hb⟩
  obtain ⟨U,hu,hu',he⟩ := step_cluster (powerProd P H) hh (by rw [ht];exact hs)
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_lt_of_lt hu')
  obtain ⟨V,hv,hv'⟩ := power_diff_large hu' a
  have hc (x) (hx : x ∈ V) : ∃ y, PowerMatch P H E F x y := by
    obtain ⟨w,hw,h⟩ := hv' x hx
    rcases h with rfl|rfl
    · exact ⟨_,power_match hp (ht' a (hu ha)) (ht' w (hu hw)) (he a ha w hw) (he w hw a ha)⟩
    exact ⟨_,power_match hp (ht' w (hu hw)) (ht' a (hu ha)) (he w hw a ha) (he a ha w hw)⟩
  choose! f hf using hc
  have hV (v) (hv : v ∈ V) : (∑ p ∈ P, v p) ∈ range (#P*E+1) := by
    apply mem_range.mpr
    have hx := sum_le_card_nsmul P v E (hf v hv).bot.1
    rw [smul_eq_mul] at hx
    exact Nat.lt_succ_of_le hx
  obtain ⟨W,hw,hw',hg⟩ := step_fiber (S:=V) (T:=range (#P*E+1))
    (R:=R) (fun v : ℕ → ℕ => ∑ p ∈ P, v p) hV (by rw [card_range];exact hv)
  obtain ⟨S,h₁,h₂⟩ := exists_subset_card_eq hw'.le
  exact ⟨S,f,h₂,fun v h => hf v (hw (h₁ h)),fun v h w h' => hg v (h₁ h) w (h₁ h')⟩

theorem PowerChoice.exists_lt (h : PowerChoice P H E F R S f)
    (hv : v ∈ S) (hw : w ∈ S) (he : v ≠ w) :
    ∃ p ∈ P, v p < w p := by
  by_contra! hn
  apply he
  funext p
  by_cases hp : p ∈ P
  · exact le_antisymm (le_of_not_gt fun hh => (h.total w hw v hv).not_lt
      (sum_lt_sum hn ⟨p,hp,hh⟩)) (hn p hp)
  exact ((h.good v hv).bot.2 p hp).trans ((h.good w hw).bot.2 p hp).symm

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_match
#print axioms A211384Rounding.LastFall.power_select
#print axioms A211384Rounding.LastFall.PowerChoice.exists_lt
