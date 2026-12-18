import A211384Dyn19Rough

/-!
# Joint samples in the shorter interval

If there is no earlier bad step below 4m, then 6 a(r)<a(4m)
whenever 20r≤36m. As a(2r)≥a(3m)=27a(m), this forces Q₂(r)≥5.
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 4000000
variable {m t r x y k q : ℕ}

theorem small_r (h : Plateau m) (he : ¬Earlier (4*m)) (hl : 3*m≤2*r)
    (hu : 5*r≤9*m) : 5≤ mult 2 r := by
  have hm := h.large
  have hh := A211384Short.Mid.double_tenth (by norm_num at hm ⊢;omega : 2^127≤r)
    (by omega) le_rfl he
  rw [h.four] at hh
  have h₁ := increasing.monotone hl
  rw [h.thrice] at h₁
  by_contra! hb
  have h₂ := Nat.mul_le_mul_right (a r) (show mult 2 r≤4 by omega)
  rw [←mult_eq] at h₂
  omega

theorem short_pattern (h : Plateau m) (he : ¬Earlier (4*m))
    (hp : t.Prime) (hl : m<t) (hu : 5*t<6*m) (hc : t%16=11)
    (hj : Joint t) (hr : 2*r=3*t-1) :
    A211384Low18.Pattern t r ∧ a (3*t-1)=a (3*(t-1))+24 ∧
    (a (t-1)%27=3 ∨ a (t-1)%27=6) ∧
    (∀ i, i∣3*(t-1) → ¬9∣a i) := by
  have h₁ := small_r h he (by omega : 3*m≤2*r) (by omega)
  have h₂ := increasing (show 3*t<4*m by omega)
  have h₃ := increasing hl
  rw [h.four,mult_eq 3 t] at h₂
  have hv := Nat.lt_of_mul_lt_mul_right
    (show mult 3 t*a t<36*a t by omega)
  have heq := hj.2.2
  rw [show side t=r by unfold side;omega] at heq
  have hm := (by decide : 200≤2^128).trans h.large
  have hh := A211384Low18.forced_pattern (by omega) h₁ hp hc hr hv hj.2.1 heq
  refine ⟨hh,?_⟩
  have h₄ := mult_eq 2 r
  have h₅ := mult_eq 2 (r-1)
  have h₆ := mult_eq 3 (t-1)
  rw [hr] at h₄
  rw [show 2*(r-1)=3*(t-1) by omega,heq] at h₅
  rw [hj.2.1] at h₆
  have h₇ := (by decide : 18∣a 8).trans (term_dvd hh.2.1)
  have h₈ : a (3*t-1)=a (3*(t-1))+24 ∧
      (a (t-1)%27=3 ∨ a (t-1)%27=6) ∧ ¬9∣a (3*(t-1)) := by
    rcases hh.2.2.2.2.2.1 with ⟨e,f⟩|⟨e,f⟩ <;>
      rcases hh.2.2.2.2.1 with g|g <;> rw [e] at h₄ h₅ <;> rw [g] at h₆ <;> omega
  exact ⟨h₈.1,h₈.2.1,fun i hi hh' => h₈.2.2 (hh'.trans (term_dvd hi))⟩

theorem short_samples (h : Plateau m) (he : ¬Earlier (4*m))
    (hk : 1000000*k*A211384Bit19.costLog m≤3*m) :
    ∃ f : Fin (k-50) ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧
      f i%16=11 ∧ Joint (f i) ∧ A211384Low18.Pattern (f i) (side (f i)) ∧
      a (3*f i-1)=a (3*(f i-1))+24 ∧
      (a (f i-1)%27=3 ∨ a (f i-1)%27=6) ∧
      (∀ j, j∣3*(f i-1) → ¬9∣a j) ∧
      (f i%32=11 → ∀ d, 2*d∣f i-1 → 1<d → 1063≤d) := by
  classical
  have hm := h.large
  obtain ⟨f,hf⟩ := A211384Six18.supply_log (by norm_num at hm ⊢;omega) hk
  let S := univ.image f
  let T := S.filter (fun t => ¬Joint t)
  have hs : S.card=k := (card_image_of_injective _ f.injective).trans
    (card_univ.trans (Fintype.card_fin _))
  have ht := charge_total h T (by
    intro t h₀
    obtain ⟨hi,hh⟩ := mem_filter.mp h₀
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,hl,hu,_⟩ := hf i
    exact ⟨hp,hl,by omega,hh⟩)
  have hu := le_card_sdiff T S
  have h₁ : k-50 ≤ (S\T).card := by omega
  refine ⟨(S\T).orderEmbOfCardLe h₁,fun j => ?_⟩
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp ((S\T).orderEmbOfCardLe_mem h₁ j)
  obtain ⟨i,_,hh⟩ := mem_image.mp hi
  rw [←hh] at hi' ⊢
  have hj : Joint (f i) := by
    by_contra hb
    exact hi' (mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ i,rfl⟩,hb⟩)
  obtain ⟨hp,hl,hx,hc⟩ := hf i
  have hr : 2*side (f i)=3*f i-1 := by unfold side;omega
  obtain ⟨hp',h₂,h₃,h₄⟩ := short_pattern h he hp hl hx hc hj hr
  refine ⟨hp,hl,hx,hc,hj,hp',h₂,h₃,h₄,fun hc' d hd hdl => ?_⟩
  have hv := (hp'.2.2.2.2.2.2 (by omega)).2.1
  exact rough h (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hp,by omega,hc'⟩) hj hr hv hd hdl

end A211384Dyn19
#print axioms A211384Dyn19.short_samples
