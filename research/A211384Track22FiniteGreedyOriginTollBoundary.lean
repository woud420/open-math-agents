import A211384Track22FiniteGreedyOriginTollShift

/-!
# All interior levels cancel in the multiplier ratio along a prime chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originUpperRim (p : Nat) (l : Finset Nat) (i : Nat) :=
  originTill p l i \ originTill 1 l i

def originLowerRim (p : Nat) (l : Finset Nat) (i : Nat) :=
  originTill 1 l i \ originTill p l i

theorem origin_till_lift (hp : IsPrime p) (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    p*u∈originTill (p*q) l i ↔ u∈originTill q l i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  simp only [origin_till_iff (Nat.mul_pos hp' hq) hl hi,origin_till_iff hq hl hi,
    Nat.mul_assoc,Nat.mul_dvd_mul_iff_left hp']

theorem origin_till_edge (hp : IsPrime p) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    originTill (p*p) l i \ originTill p l i = (originUpperRim p l i).image (fun u=>p*u) ∧
    originTill p l i \ originTill (p*p) l i = (originLowerRim p l i).image (fun u=>p*u) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have h₁ : ∀ u,p*u∈originTill p l i ↔ u∈originTill 1 l i := by
    intro u
    simpa only [Nat.mul_one] using origin_till_lift (u:=u) hp (by decide : 0<1) hl hi
  have h₂ : ∀ u,¬p∣u → (u∈originTill (p*p) l i ↔ u∈originTill p l i) := by
    intro u hn
    rw [origin_till_shift hp hp' hl hi,Finset.mem_union,Finset.mem_filter,Finset.mem_image,
      and_iff_left hn]
    apply or_iff_right
    exact fun ⟨_,_,h⟩=>hn (by rw [←h];exact Nat.dvd_mul_right ..)
  have h₃ : ∀ (s : Finset Nat) u,p*u∈s.image (fun w=>p*w) ↔ u∈s := by
    intro s u
    rw [Finset.mem_image]
    exact ⟨fun ⟨w,hw,he⟩=>Nat.mul_left_cancel hp' he ▸ hw,fun h=>⟨u,h,rfl⟩⟩
  have h₅ : ∀ (s : Finset Nat) u,¬p∣u → u∉s.image (fun w=>p*w) :=
    fun _ _ hn h=>hn (by obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h;exact Nat.dvd_mul_right ..)
  constructor <;> ext u <;> by_cases h : p∣u
  · obtain ⟨v,rfl⟩ := h
    rw [Finset.mem_sdiff,h₃,origin_till_lift hp hp' hl hi,h₁,originUpperRim,Finset.mem_sdiff]
  · simp [Finset.mem_sdiff,h₂ u h,h₅ _ _ h]
  · obtain ⟨v,rfl⟩ := h
    rw [Finset.mem_sdiff,h₃,origin_till_lift hp hp' hl hi,h₁,originLowerRim,Finset.mem_sdiff]
  · simp [Finset.mem_sdiff,h₂ u h,h₅ _ _ h]

end A211384Rounding
#print axioms A211384Rounding.origin_till_lift
#print axioms A211384Rounding.origin_till_edge
