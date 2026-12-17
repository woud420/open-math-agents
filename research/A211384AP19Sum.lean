import A211384AP19Table

/-!
# Reading one coordinate of an integer certificate
-/
noncomputable section
namespace A211384AP19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 (base rep pick offset pick_rep pick_add)
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {x y n j i b m : ℕ} {r : Row} {L : List Row}

theorem col_surj (hj : j<9) : ∃ i, col i=j := by
  interval_cases j
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨5,by decide⟩ |
    exact ⟨7,by decide⟩ | exact ⟨11,by decide⟩ | exact ⟨13,by decide⟩ |
    exact ⟨17,by decide⟩ | exact ⟨19,by decide⟩ | exact ⟨23,by decide⟩

theorem Good.item (h : Good r) (n i : ℕ) :
    pick (r.item n) (col i) + r.minus*point (n/r.d) =
      r.entry (n/r.d) i + r.plus*point (n/r.d) + r.minus := by
  have h₁ := h.2.1
  have h₂ := h.2.2.1
  have h₃ := h.2.2.2.1
  have hl (u : ℕ) (hu : u≤offset) :
      pick (r.get (n/r.d) + u*rep) (col i) = r.entry (n/r.d) i + u := by
    have hx : ∀ j, j<9 → pick (r.get (n/r.d)) j + pick (u*rep) j<base := by
      intro j hj
      obtain ⟨t,rfl⟩ := col_surj hj
      rw [pick_rep (hu.trans_lt (by decide : offset<base)) hj]
      have := h.bound (n/r.d) t
      unfold Row.entry at this
      unfold base
      unfold offset at *
      omega
    rw [pick_add hx _ (col_le i),pick_rep (hu.trans_lt (by decide : offset<base)) (col_le i)]
    rfl
  unfold Row.item
  dsimp only
  have := point_le (n/r.d)
  rcases (show point (n/r.d) = 0 ∨ point (n/r.d)=1 by omega) with e|e
  · simp [e,hl _ h₂]
  simp [e,hl _ h₁,add_assoc]

def posRows (L : List Row) : Rows := L.map fun r => (r.d,r.plus)
def negRows (L : List Row) : Rows := L.map fun r => (r.d,r.minus)

def offsetSum (L : List Row) : ℕ := L.length * offset

def twisted (n i : ℕ) : List Row → ℕ
  | [] => 0
  | r::rs => r.entry (n/r.d) i + twisted n i rs

def value (L : List Row) (n i : ℕ) : ℝ :=
  (dots n (posRows L) : ℝ) - dots n (negRows L) + twisted n i L - offsetSum L

theorem value_cons (r : Row) (L : List Row) (n i : ℕ) :
    value (r::L) n i = value L n i + (r.entry (n/r.d) i:ℝ) - offset +
      r.plus*(point (n/r.d):ℝ) - r.minus*(point (n/r.d):ℝ) := by
  simp only [value,posRows,negRows,dots,List.map_cons,twisted,offsetSum,List.length_cons,add_mul,one_mul]
  push_cast
  ring

theorem value_bound (h : clean L) (n i : ℕ) : value L n i ≤ totalCap L := by
  induction L with
  | nil => simp [value,twisted,posRows,negRows,dots,totalCap,offsetSum]
  | cons r L ih =>
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at h
    have h₀ : (r.entry (n/r.d) i:ℝ) + r.plus ≤ (offset:ℝ) + r.cap := by
      exact_mod_cast h.1.bound (n/r.d) i
    have h₁ : (r.plus:ℝ)*(point (n/r.d):ℝ) ≤ r.plus := by
      exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast point_le (n/r.d))
    rw [value_cons,totalCap,Nat.cast_add]
    linarith only [ih h.2,h₀,h₁,show 0≤(r.minus:ℝ)*(point (n/r.d):ℝ) by positivity]

theorem from_pack (h : clean L) (hl : bias L + totalCap L < base) (n i : ℕ) :
    (pick (pack n L) (col i):ℝ) = value L n i + bias L := by
  induction L generalizing i with
  | nil =>
    have hh (j : ℕ) : pick 0 j=0 := by
      induction j with
      | zero => simp [pick]
      | succ j ih => simpa [pick] using ih
    simp [pack,hh,value,twisted,posRows,negRows,dots,bias,offsetSum]
  | cons r L ih =>
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [bias,totalCap] at hl
    have ih' := ih h.2 (by omega)
    have hr (t : ℕ) : (pick (r.item n) (col t):ℝ) =
        r.entry (n/r.d) t + (r.plus:ℝ)*point (n/r.d) + r.minus - (r.minus:ℝ)*point (n/r.d) := by
      apply eq_sub_of_add_eq
      exact_mod_cast h.1.item n t
    have hb (j : ℕ) (hj : j < 9) : pick (r.item n) j + pick (pack n L) j < base := by
      obtain ⟨t,rfl⟩ := col_surj hj
      have hh : pick (pack n L) (col t) ≤ totalCap L + bias L := by
        exact_mod_cast (ih' t).trans_le (add_le_add_left (value_bound h.2 n t) _)
      have hh' := h.1.item n t
      have hh₀ := h.1.bound (n/r.d) t
      have hh₁ := Nat.mul_le_mul_left r.plus (point_le (n/r.d))
      rw [mul_one] at hh₁
      omega
    rw [pack,pick_add hb _ (col_le i),Nat.cast_add,hr,ih',value_cons,bias]
    push_cast
    ring

end A211384AP19
#print axioms A211384AP19.value_bound
#print axioms A211384AP19.from_pack
