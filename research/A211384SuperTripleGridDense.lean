import A211384SuperTripleGridUnconditional

/-!
# Logarithms of smooth ratios between prescribed positive real bounds
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


variable {b c s : ℕ}


variable {a' : ℝ}

variable {α β X' Y' : ℝ}

/-- No positive multiple of α can equal a nonnegative multiple of β. -/
def Independent (α β : ℝ) := ∀ i j : ℕ, 0< i → (i:ℝ)*α ≠ j*β

theorem Independent.approx (h : Independent α β) (ha : 0<α) (hb : 0<β)
    {ε : ℝ} (he : 0<ε) :
    ∃ i j : ℕ, 0 < (i:ℝ)*α - j*β ∧ (i:ℝ)*α - j*β < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (β/ε)
  have hn₀ := (div_pos hb he).trans hn
  let g (j : ℕ) := ⌊j*α/β⌋₊
  let f (j : ℕ) := ((j:ℝ)*α-(g j:ℝ)*β)/ε
  have h₁ (j) : 0≤f j ∧ f j<n := by
    have h₀ : 0≤(j:ℝ)*α/β := by positivity
    have hg := (le_div_iff₀ hb).mp (Nat.floor_le h₀)
    have hg' := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one ((j:ℝ)*α/β))
    unfold f g
    exact ⟨div_nonneg (by linarith only [hg]) he.le,
      lt_trans (by exact (div_lt_div_iff_of_pos_right he).mpr (by linarith only [hg'])) hn⟩
  let label (j : Fin (n+1)) : Fin n := ⟨⌊f j⌋₊,(Nat.floor_lt (h₁ j).1).mpr (h₁ j).2⟩
  obtain ⟨u,v,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simp)
  have eq : ⌊f u⌋₊ = ⌊f v⌋₊ := congrArg Fin.val heq
  obtain ⟨x,y,hxy,eq'⟩ : ∃ x y : ℕ, x<y ∧ ⌊f x⌋₊ = ⌊f y⌋₊ := by
    have hne' : u.val ≠ v.val := fun hh => hne (Fin.ext hh)
    rcases lt_or_gt_of_ne hne' with h'|h'
    · exact ⟨_,_,h',eq⟩
    exact ⟨_,_,h',eq.symm⟩
  have hf₀ := Nat.floor_le (h₁ x).1
  have hf₁ := Nat.floor_le (h₁ y).1
  have hf₂ := Nat.lt_floor_add_one (f x)
  have hf₃ := Nat.lt_floor_add_one (f y)
  rw [eq'] at hf₀ hf₂
  have hxy₁ : f y < f x+1 := by linarith only [hf₀,hf₃]
  have hxy₂ : f x < f y+1 := by linarith only [hf₁,hf₂]
  have hg : g x≤g y := Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy.le) ha.le) hb.le)
  let i := y-x
  let j := g y-g x
  let δ := (i:ℝ)*α - j*β
  have hi : 0< i := Nat.sub_pos_of_lt hxy
  have hδ : δ=ε*(f y-f x) := by
    unfold δ i j f
    rw [Nat.cast_sub hxy.le,Nat.cast_sub hg]
    field_simp
    ring
  have hδ' : δ≠0 := sub_ne_zero.mpr (h _ _ hi)
  rcases lt_or_gt_of_ne hδ' with h'|h'
  · let k := ⌊α/(-δ)⌋₊
    have h₀ := neg_pos.mpr h'
    have h₂ := (le_div_iff₀ h₀).mp (Nat.floor_le (div_pos ha h₀).le)
    have h₃ := (div_lt_iff₀ h₀).mp (Nat.lt_floor_add_one (α/(-δ)))
    have h₄ : -δ < ε := by rw [hδ];nlinarith only [mul_lt_mul_of_pos_left hxy₂ he]
    have h₅ : ((1+k*i:ℕ):ℝ)*α - ((k*j:ℕ):ℝ)*β = α+(k:ℝ)*δ := by
      unfold δ
      push_cast
      ring
    have h₆ : α+(k:ℝ)*δ ≠ 0 := h₅ ▸ sub_ne_zero.mpr (h _ _ (by omega : 0<1+k*i))
    refine ⟨1+k*i,k*j,?_⟩
    rw [h₅]
    change (k:ℝ)*(-δ)≤α at h₂
    change α<((k:ℝ)+1)*(-δ) at h₃
    exact ⟨lt_of_le_of_ne (by linarith only [h₂]) h₆.symm,by linarith only [h₃,h₄]⟩
  exact ⟨i,j,h',by change δ<ε;rw [hδ];nlinarith only [mul_lt_mul_of_pos_left hxy₁ he]⟩


theorem Independent.interval (h : Independent α β) (ha : 0<α) (hb : 0<β)
    (hx : X'<Y') :
    ∃ i j : ℕ, X' < (i:ℝ)*α - j*β ∧ (i:ℝ)*α - j*β < Y' := by
  obtain ⟨i,j,h₁,h₂⟩ := h.approx ha hb (sub_pos.mpr hx)
  let δ := (i:ℝ)*α - j*β
  obtain ⟨m,hm⟩ := exists_nat_gt (-X'/β)
  have hm' := (div_lt_iff₀ hb).mp hm
  let A := X'+m*β
  have hA : 0<A := by unfold A;linarith only [hm']
  let k := ⌊A/δ⌋₊+1
  have hl : A < k*δ := (div_lt_iff₀ h₁).mp (by
    simpa only [k,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (A/δ))
  have hu : ((k:ℝ)-1)*δ ≤ A := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact (le_div_iff₀ h₁).mp (Nat.floor_le (div_pos hA h₁).le)
  refine ⟨k*i,k*j+m,?_⟩
  unfold A δ at hl hu
  push_cast
  constructor <;> linarith only [hl,hu,h₂]

theorem prime_independent (hb : b.Prime) (hc : c.Prime) (hne : b≠c) :
    Independent (L b) (L c) := by
  intro i j hi he
  rw [←L_pow,←L_pow] at he
  have hp := Nat.pow_pos hb.pos (n:=i)
  have hq := Nat.pow_pos hc.pos (n:=j)
  have h₀ := Nat.le_antisymm (L_le hp hq he.le) (L_le hq hp he.ge)
  have h₁ : b∣c^j := by rw [←h₀];exact dvd_pow_self _ hi.ne'
  exact hne ((Nat.prime_dvd_prime_iff_eq hb hc).mp (hb.dvd_of_dvd_pow h₁))

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Independent.interval
#print axioms SuperGrowth.Triple.Uniform.Grid.prime_independent
