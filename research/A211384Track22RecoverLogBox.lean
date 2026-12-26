import A211384Track22RecoverLogSeparate

/-!
# Finite boxes of exponent vectors, and products of consecutive integer powers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {S : Finset ℕ} {E Y : ℕ} {v w : ℕ → ℕ}

def supportedExp (S : Finset ℕ) (E : ℕ) (v : ℕ → ℕ) : Prop :=
  (∀ i ∈ S, v i ≤ E) ∧ (∀ i, i ∉ S → v i=0)

theorem power_box (S : Finset ℕ) (E : ℕ) : ∃ T : Finset (ℕ → ℕ),
    #T=E^#S ∧ ∀ v ∈ T, supportedExp S E v := by
  classical
  let f : (S → Fin E) → (ℕ → ℕ) := fun v i => if hi : i ∈ S then v ⟨i,hi⟩ else 0
  have hf : Function.Injective f := by
    intro x y he
    funext i
    have hh := congrFun he i.val
    simp only [f,dif_pos i.property] at hh
    exact Fin.ext hh
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ hf,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_coe]
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  constructor
  · intro i hi
    rw [show f x i=(x ⟨i,hi⟩).val by simp [f,hi]]
    exact (x ⟨i,hi⟩).isLt.le
  exact fun i hi => by simp [f,hi]

theorem supportedExp.diff (hv : supportedExp S E v) (w : ℕ → ℕ) :
    supportedExp S E (v-w) :=
  ⟨fun i hi => (Nat.sub_le _ _).trans (hv.1 i hi),fun i hi => by simp [hv.2 i hi]⟩

theorem stepSmooth.pow (hv : stepSmooth b x) (n : ℕ) : stepSmooth b (x^n) :=
  fun p hp hd => hv p hp (hp.dvd_of_dvd_pow hd)

theorem stepSmooth.prod {α : Type} {T : Finset α} {g : α → ℕ}
    (h : ∀ i ∈ T, stepSmooth b (g i)) :
    stepSmooth b (∏ i ∈ T, g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun p hp hd => hp.not_dvd_one (by simpa using hd) |>.elim
  | @insert i T hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def logNumber (b E : ℕ) (v : ℕ → ℕ) : ℕ :=
  ∏ i ∈ range 32, (b+i+1)^v i * (b+i)^(E-v i)

theorem logNumber_bound (hb : 0 < b) (hy : b+33 ≤ Y) (hv : supportedExp (range 32) E v) :
    0 < logNumber b E v ∧ logNumber b E v ≤ Y^(E*32) ∧ stepSmooth Y (logNumber b E v) := by
  have hh (i) (hi : i ∈ range 32) : b+i+1 ≤ Y := by have := mem_range.mp hi;omega
  unfold logNumber
  refine ⟨prod_pos (fun i _ => by positivity),?_,stepSmooth.prod fun i hi =>
    ((stepSmooth.small (Nat.succ_pos _) (hh i hi)).pow _).mul
      ((stepSmooth.small (by omega : 0 < b+i) (by have := hh i hi;omega)).pow _)⟩
  rw [Nat.pow_mul,←card_range 32,←prod_const]
  apply prod_le_prod'
  intro i hi
  have he := hv.1 i hi
  have hh' := hh i hi
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hh' _) (Nat.pow_le_pow_left
    (by omega : b+i ≤ Y) _)).trans_eq (by rw [←Nat.pow_add,Nat.add_sub_of_le he])

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_box
#print axioms A211384Rounding.LastFall.supportedExp.diff
#print axioms A211384Rounding.LastFall.stepSmooth.pow
#print axioms A211384Rounding.LastFall.stepSmooth.prod
#print axioms A211384Rounding.LastFall.logNumber_bound
