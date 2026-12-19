import A211384Track22FourListCenters

/-!
# Predecessors at every scaled triple from the five-factor bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat} {l : List Nat}

theorem PrimesOver.three_low (h : OddBand n b y) (hl : PrimesOver l t)
    (he : 0<l.length) (ht : l.length≤4) (hd : l.prod∣y)
    (hf : ∀ m : List Nat, PrimesOver m t → m.prod∣y → 1<m.prod → m.length≤4 →
      Q 2 (m.prod-1)≤Q 2 m.prod) (hv : 12≤t) :
    Q 2 l.prod≤b ∧ (3∣l.prod-1 → Q 2 ((l.prod-1)/3)≤b) := by
  have hh : t≤l.prod := by
    cases l with
    | nil => simp at he
    | cons p l =>
      have hp : p∣(p::l).prod := by rw [List.prod_cons];exact Nat.dvd_mul_right ..
      exact Nat.le_trans (hl p (List.mem_cons_self ..)).2 (Nat.le_of_dvd
        (Nat.pos_of_dvd_of_pos hd (by have := h.low.1;omega : 0<y)) hp)
  obtain ⟨_,hn,hc⟩ := h.part hd (by omega)
  exact ⟨hc,fun ht' => h.before.low_div ht' (by decide) (by omega) (by omega)
    (Nat.le_trans (hf l hl hd (by omega) ht) hc)⟩

theorem four_over_third (h : OddBand n b y)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (h₁ : t≤p) (h₂ : t≤q) (h₃ : t≤r)
    (hx : x=1 ∨ (IsPrime x ∧ t≤x)) (hd : p*(q*(r*x))∣y)
    (hf : ∀ m : List Nat, PrimesOver m t → m.prod∣y → 1<m.prod → m.length≤4 →
      Q 2 (m.prod-1)≤Q 2 m.prod) (hv : 12≤t) :
    Q 2 (p*(q*(r*x)))≤b ∧ (3∣p*(q*(r*x))-1 → Q 2 ((p*(q*(r*x))-1)/3)≤b) := by
  rcases hx with rfl|hh
  · have hl : PrimesOver [p,q,r] t := List.forall_mem_cons.mpr ⟨⟨hp,h₁⟩,
      List.forall_mem_cons.mpr ⟨⟨hq,h₂⟩,List.forall_mem_cons.mpr ⟨⟨hr,h₃⟩,by simp⟩⟩⟩
    simpa using PrimesOver.three_low h hl (by simp) (by simp) hd hf hv
  have hl : PrimesOver [p,q,r,x] t := List.forall_mem_cons.mpr ⟨⟨hp,h₁⟩,
    List.forall_mem_cons.mpr ⟨⟨hq,h₂⟩,List.forall_mem_cons.mpr ⟨⟨hr,h₃⟩,
      List.forall_mem_cons.mpr ⟨hh,by simp⟩⟩⟩⟩
  simpa using PrimesOver.three_low h hl (by simp) (by simp) (by simpa using hd) hf hv

theorem four_extra (h : OddBand n b (p*(q*(r*(s*x)))))
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hi : p<q) (hj : q<r) (hk : r<s) (ht : t≤p)
    (hh : FourSupport p q r s x)
    (hf : ∀ l : List Nat, PrimesOver l t → l.prod∣p*(q*(r*(s*x))) → l.length≤5) :
    x=1 ∨ (IsPrime x ∧ t≤x) := by
  have hy := h.low.1
  have hx : 0<x := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (by omega : 0<p*(q*(r*(s*x)))))))
  by_cases he : x=1
  · exact .inl he
  obtain ⟨i,h₁,j,he'⟩ := prime_factor (by omega : 1<x)
  have hi' := hh i h₁ ⟨j,he'⟩
  by_cases he'' : j=1
  · rw [he'',Nat.mul_one] at he'
    exact .inr ⟨by rw [he'];exact h₁,by omega⟩
  have hj' := Nat.pos_of_mul_pos_left (by omega : 0<i*j)
  obtain ⟨k,h₂,u,hu⟩ := prime_factor (by omega : 1<j)
  have hk' := hh k h₂ (Nat.dvd_trans ⟨u,hu⟩ (by rw [he'];exact Nat.dvd_mul_left ..))
  have hl : PrimesOver [p,q,r,s,i,k] t := by
    simp only [PrimesOver,List.forall_mem_cons]
    exact ⟨⟨hp,ht⟩,⟨hq,by omega⟩,⟨hr,by omega⟩,⟨hs,by omega⟩,⟨h₁,by omega⟩,⟨h₂,by omega⟩,by simp⟩
  have := hf _ hl ⟨u,by simp [he',hu,Nat.mul_assoc]⟩
  simp at this

end A211384Rounding
#print axioms A211384Rounding.PrimesOver.three_low
#print axioms A211384Rounding.four_over_third
#print axioms A211384Rounding.four_extra
