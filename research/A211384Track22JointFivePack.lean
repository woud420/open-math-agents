import A211384Track22JointFiveRange

/-!
# A uniform compression table for up to eleven low doubling intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat}

def FivePack (_n b A H j m : Nat) :=
  ∀ x d, FiveEnough b A j x → 10^10≤x → 1<d → 10^9*d≤x →
    Q m d≤b^12*H

theorem FiveRange.pack (hr : FiveRange A b H j m t)
    (h : Prior n) (hn : 2*A<n) (hb : 0<b)
    (ht : 0<t) (hm : 0<m) (hw : m*t≤19997000) (hu : m≤500) (hj : j+1≤12) :
    FivePack n b A H (j+1) m := by
  rintro x d ⟨l,hl,ho,hc⟩ hx hd hh
  cases l with
  | nil => simp at hl
  | cons y l =>
    obtain ⟨hy,hA,_⟩ := hc y (List.mem_cons_self ..)
    have h₁ := Nat.le_mul_of_pos_left y ht
    obtain ⟨k,hk,h₀,h₂,h₃⟩ := odd_above (by omega : 0<10000000*d) (by omega : 0<t*y)
    rw [Nat.mul_left_comm k] at h₂ h₃
    have h₄ := Nat.mul_le_mul_left m (Nat.le_of_lt h₃)
    rw [Nat.mul_left_comm m 10000000,Nat.mul_add,←Nat.mul_assoc m t,
      Nat.mul_left_comm m 2,Nat.mul_left_comm m 10000000] at h₄
    have h₅ := Nat.mul_le_mul_right y hw
    have h₆ := Nat.mul_le_mul_right d hu
    have he : m*(k*d)≤2*y := by omega
    have hh' := h.row hm hk hd (.inr h₀) (by omega)
    have hv := hr _ _ (by omega) hl ho (fun i hi => (hc i hi).2) (k*d) (by
      have := Nat.le_mul_of_pos_left d hk;omega) h₂ he
    exact Nat.le_trans hh' (Nat.le_trans hv (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hj)))

def FiveTable (n b A H : Nat) :=
  FivePack n b A H 2 5 ∧ FivePack n b A H 3 8 ∧ FivePack n b A H 4 13 ∧
  FivePack n b A H 5 20 ∧ FivePack n b A H 6 30 ∧ FivePack n b A H 7 45 ∧
  FivePack n b A H 8 68 ∧ FivePack n b A H 9 102 ∧ FivePack n b A H 10 153 ∧
  FivePack n b A H 11 230

theorem Prior.five_table (h : Prior n) (hn : 2*A<n) (hb : 0<b) (hd : HighAt A d) :
    FiveTable n b A (Q 2 d) := by
  have h₁ := h.five_start (b:=b) hn hd.best
  have h₂ := h₁.push (p:=5) (t:=3333787) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := h₂.push (p:=7) (t:=2222828) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃' := h₂.push (p:=8) (t:=2222828) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := h₃.push (p:=13) (t:=1482089) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₅ := h₄.push (p:=17) (t:=988198) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₅' := h₄.push (p:=20) (t:=988198) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₆ := h₅.push (p:=29) (t:=658893) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₆' := h₅.push (p:=30) (t:=658893) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₇ := h₆.push (p:=39) (t:=439327) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₇' := h₆.push (p:=45) (t:=439327) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₈ := h₇.push (p:=67) (t:=292930) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₈' := h₇.push (p:=68) (t:=292930) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₉ := h₈.push (p:=91) (t:=195319) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₉' := h₈.push (p:=102) (t:=195319) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₁₀ := h₉.push (p:=151) (t:=130237) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₁₀' := h₉.push (p:=153) (t:=130237) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₁₁ := h₁₀.push (p:=228) (t:=86843) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₁₁' := h₁₀.push (p:=230) (t:=86843) h hn
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h₂.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₃'.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₄.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₅'.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₆'.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₇'.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₈'.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₉'.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₁₀'.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide),
    h₁₁'.pack h hn hb (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end A211384Rounding
#print axioms A211384Rounding.FiveRange.pack
#print axioms A211384Rounding.Prior.five_table
