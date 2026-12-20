import A211384Track22FiniteSpanRiseOne

/-!
# A restriction on every large prime side with a small support
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_rise_reset (h : Prior n) {l : List Nat} (hx : 26≤x)
    (hp : IsPrime p) (hm : a (p*x)=modulus (p*x)) (hn : p*x<n)
    (hl : ∀ d, d∈l ↔ Removed p x d)
    (c b : Nat → Nat) (hc : ∀ d ∈ l, 0<c d ∧ ¬2∣c d)
    (he : ∀ d ∈ l, Q p d*a x ≤ a (c d*x)*spanRise x^(b d)) :
    p ≤ 2*(3^(l.map b).sum*(l.map c).prod) := by
  apply Nat.le_of_not_lt
  intro ht
  have h₁ : 0<(l.map c).prod := by
    exact List.prod_pos (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (hc _ hj).1)
  have h₂ := h.span_rise hx h₁ ht hn
  have h₃ := Nat.le_mul_of_pos_left (l.map c).prod (Nat.pow_pos (by decide : 0<3)
    (n:=(l.map b).sum))
  have h₄ := h.span_rise_list hx c b (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right x (by omega)) hn) hc he
  have h₅ := deletion_bound hp (by omega : 0<x) hl
    (by rw [Nat.one_mul];exact Nat.le_of_eq hm : a (p*x)≤1*modulus (p*x))
  rw [Nat.one_mul] at h₅
  have h₆ := Nat.mul_le_mul_right (a x) h₅
  rw [quot] at h₆
  rw [Nat.mul_comm] at h₂
  exact Nat.not_lt_of_le (Nat.le_trans h₆ h₄) h₂

theorem Prior.span_rise_uniform (h : Prior n) {l : List Nat} (hx : 26≤x)
    (hp : IsPrime p) (hm : a (p*x)=modulus (p*x)) (hn : p*x<n)
    (hl : ∀ d, d∈l ↔ Removed p x d)
    (hc : 0<c) (ho : ¬2∣c)
    (hd : ∀ d, Removed p x d → 3≤d ∧ p*d≤c*x)
    (ha : a (x-1)^2<4*a x) :
    p ≤ 2*(9*c)^l.length := by
  have h₁ := h.span_rise_reset hx hp hm hn hl (fun _ => c) (fun _ => 2)
    (fun _ _ => ⟨hc,ho⟩) (fun d ht => span_rise_after hx ha (hd d ((hl d).mp ht)).1
      (hd d ((hl d).mp ht)).2)
  have h₂ : 3^(l.map (fun _ => 2 : Nat → Nat)).sum*(l.map (fun _ => c)).prod=(9*c)^l.length := by
    clear h₁ hl
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,Nat.pow_add,
        @Nat.pow_succ' (9*c) l.length,←ih,show (3:Nat)^2=9 by decide]
      ac_rfl
  rwa [h₂] at h₁

theorem Prior.span_rise_early (h : Prior n) {l : List Nat} (hx : 26≤x)
    (hp : IsPrime p) (hm : a (p*x)=modulus (p*x)) (hn : p*x<n)
    (hl : ∀ d, d∈l ↔ Removed p x d)
    (hd : ∀ d, Removed p x d → 3≤d ∧ p*d<x)
    (ha : a (x-1)^2<4*a x) :
    p ≤ 2*3^l.length := by
  have h₁ := h.span_rise_reset hx hp hm hn hl (fun _ => 1) (fun _ => 1)
    (fun _ _ => by decide) (fun d ht => span_rise_before hx ha (hd d ((hl d).mp ht)).1
      (hd d ((hl d).mp ht)).2)
  have h₂ : 3^(l.map (fun _ => 1 : Nat → Nat)).sum*(l.map (fun _ => 1)).prod=3^l.length := by
    clear h₁ hl
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,Nat.pow_add,
        @Nat.pow_succ' 3 l.length,←ih,Nat.one_mul,Nat.pow_one]
      ac_rfl
  rwa [h₂] at h₁

end A211384Rounding
#print axioms A211384Rounding.Prior.span_rise_reset
#print axioms A211384Rounding.Prior.span_rise_uniform
#print axioms A211384Rounding.Prior.span_rise_early
