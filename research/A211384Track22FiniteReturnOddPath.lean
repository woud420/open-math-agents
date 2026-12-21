import A211384Track22FiniteReturnOddCap

/-!
# Optimal bounds for a chain with the odd intervening multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnOddBack (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, k => k
  | w+1, j, k => returnOddBack f w (j-1) (returnOddCap f j k)

def ReturnOddPath (f : Nat → Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, _, l, k => l≤k
  | w+1, j, l, k => ∃ v o u, 0<u ∧ u≤v ∧ v≤k ∧ returnPrefixPitch f j∣v ∧
    returnOddMod f j∣o ∧ u*f (j-1)<o ∧ o<v*f j ∧ ReturnOddPath f w (j-1) l u

theorem return_odd_back_le {f : Nat → Nat} (w j k : Nat) :
    returnOddBack f w j k≤returnPitchBack f w j k := by
  induction w generalizing j k with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    rw [returnOddBack,returnPitchBack]
    exact Nat.le_trans (ih _ _) (return_pitch_back_mono (min_le_left ..) _ _)

theorem return_pitch_back_le {f : Nat → Nat} (w j k : Nat) :
    returnPitchBack f w j k≤k := by
  induction w generalizing j k with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    rw [returnPitchBack]
    exact Nat.le_trans (ih _ _) (Nat.div_mul_le_self ..)

theorem return_odd_path {f : Nat → Nat} (hj : w+1≤j) (hb : 0<b)
    (hf : ∀ d, 1≤d → d≤j → 0<f d) :
    ReturnOddPath f w j b k ↔ b≤returnOddBack f w j k := by
  induction w generalizing j k with
  | zero => exact Iff.rfl
  | succ w ih =>
    rw [ReturnOddPath,returnOddBack]
    have hp : 0<f (j-1) := hf _ (by omega) (by omega)
    have ih' (k : Nat) : ReturnOddPath f w (j-1) b k ↔ b≤returnOddBack f w (j-1) k :=
      ih (by omega) (fun d hd hl=>hf _ hd (by omega))
    constructor
    · rintro ⟨v,o,u,hu,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
      have hl := (return_odd_cap_iff (f:=f) hu hp).mpr ⟨v,o,h₁,h₂,h₃,h₄,h₅,h₆⟩
      have hm {w j u v : Nat} (hh : u≤v) :
          ReturnOddPath f w j b u → ReturnOddPath f w j b v := by
        cases w with
        | zero => exact fun h=>Nat.le_trans h hh
        | succ w =>
          rw [ReturnOddPath,ReturnOddPath]
          rintro ⟨i,o,t,hp,hi,hu,ht⟩
          exact ⟨i,o,t,hp,hi,Nat.le_trans hu hh,ht⟩
      exact (ih' _).mp (hm hl h₇)
    intro hh
    have h₁ := Nat.le_trans hh (Nat.le_trans (return_odd_back_le ..) (return_pitch_back_le ..))
    have h₂ := Nat.lt_of_lt_of_le hb h₁
    obtain ⟨v,o,hu,hv,hd,hd',hl,hr⟩ := (return_odd_cap_iff (f:=f) h₂ hp).mp (Nat.le_refl _)
    exact ⟨v,o,_,h₂,hu,hv,hd,hd',hl,hr,(ih' _).mpr hh⟩

end A211384Rounding
#print axioms A211384Rounding.return_odd_back_le
#print axioms A211384Rounding.return_pitch_back_le
#print axioms A211384Rounding.return_odd_path
