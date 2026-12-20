import A211384Track22FiniteSpanRisePeak

/-!
# The case with only one prime below the prime side
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_rise_first {l : List Nat} (c : Nat → Nat) (d : Nat)
    (hd : l.Nodup) (hc : ∀ i∈l, i≠d → c i=1) (hu : 0<c d) :
    (l.map c).prod ≤ c d := by
  induction l with
  | nil => simp;omega
  | cons i l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,List.prod_cons]
    by_cases he : i=d
    · subst i
      have h₁ : l.map c = l.map (fun _=>1) := List.map_congr_left fun j hj=>
        hc j (.tail _ hj) (by intro hh;subst j;contradiction)
      have h₂ : (l.map (fun _=>1 : Nat → Nat)).prod=1 := by
        clear * -
        induction l with
        | nil => rfl
        | cons i l ih => rw [List.map_cons,List.prod_cons,ih,Nat.one_mul]
      rw [h₁,h₂,Nat.mul_one]
    rw [hc i (.head _) he,Nat.one_mul]
    exact ih hl (fun j hj=>hc j (.tail _ hj))

theorem span_odd_round (hr : 0<r) (hp : r≤p) :
    ∃ c, 0<c ∧ ¬2∣c ∧ p≤c*r ∧ c*r≤3*p := by
  obtain ⟨k,hk,hl,hu⟩ := ceil_mul hr (by omega : 0<p)
  by_cases ho : 2∣k
  · exact ⟨k+1,by omega,by omega,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega⟩
  exact ⟨k,hk,ho,hl,by omega⟩

theorem Prior.span_rise_first (h : Prior n) {l : List Nat} (hx : 26≤x)
    (hp : IsPrime p) (hm : a (p*x)=modulus (p*x)) (hn : p*x<n)
    (hl : ∀ i, i∈l ↔ Removed p x i) (hw : l.Pairwise (· < ·))
    (ha : a (x-1)^2<4*a x) (hd : ∀ i, Removed p x i → 3≤ i)
    (hr : 0<r) (he : x=r*d) (hrp : r≤p)
    (hf : ∀ i, Removed p x i → i≠d → p*i<x) :
    r ≤ 6*9^l.length := by
  obtain ⟨c,hc,ho,hc₁,hc₂⟩ := span_odd_round hr hrp
  let b : Nat → Nat := fun i=> if i=d then c else 1
  have hs : ∀ i∈l, 0<b i ∧ ¬2∣b i := by
    intro i _
    unfold b
    split
    · exact ⟨hc,ho⟩
    decide
  have ht : ∀ i∈l, Q p i*a x≤a (b i*x)*spanRise x^2 := by
    intro i hi
    apply span_rise_after hx ha (hd i ((hl i).mp hi))
    unfold b
    split
    · next h₀ => rw [h₀,he,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hc₁
    next h₀ =>
      rw [Nat.one_mul]
      exact Nat.le_of_lt (hf _ ((hl i).mp hi) h₀)
  have hv := h.span_rise_reset hx hp hm hn hl b (fun _=>2) hs ht
  have h₁ : 3^(l.map (fun _=>2 : Nat → Nat)).sum = 9^l.length := by
    clear * -
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.pow_add,ih,
        @Nat.pow_succ' 9 l.length,show (3:Nat)^2=9 by decide]
  rw [h₁] at hv
  have hz : (l.map b).prod ≤ c := by
    have hd' : b d=c := by simp [b]
    rw [←hd']
    exact A211384Rounding.span_rise_first b d (hw.imp fun hh=>Nat.ne_of_lt hh)
      (fun _ _ hi=>if_neg hi) (by rwa [hd'])
  have hu := Nat.mul_le_mul_right r hv
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<p)
  apply Nat.le_trans hu
  rw [Nat.mul_assoc 2,Nat.mul_assoc (9^_)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_trans (Nat.mul_le_mul_right r hz) hc₂))) (Nat.le_of_eq
      (by rw [show 6=2*3 by decide];ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.span_rise_first
#print axioms A211384Rounding.span_odd_round
#print axioms A211384Rounding.Prior.span_rise_first
