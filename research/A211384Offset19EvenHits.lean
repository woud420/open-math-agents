import A211384MidRatio
import A211384Bit19After

/-!
# A short doubling alternative with many even exceptions
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

/-- In a steady row of quotient three the unit increment occurs
at the even endpoint, by the parity of the other two terms. -/
theorem bad_at_double (hp : t.Prime) (ht : 20≤t) (hc : t%3=2)
    (hx : mult 2 (t-1)=3) (hy : mult 2 t=3) :
    Bad (2*t) ∧ a (t-1)%12=6 ∧ t%8≠1 ∧
    (∀ i, i∣2*t-1 → ¬3∣a i) ∧ (∀ i, i∣t-1 → ¬4∣a i) := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have h₀ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₁ := increasing (show 2*t-1<2*t by omega)
  have h₂ := mult_eq 2 t
  have h₃ := mult_eq 2 (t-1)
  have h₄ := OMA.A211384.prime_increment t (by omega) hp
  rw [hy] at h₂
  rw [hx] at h₃
  have h₅ := (by decide : 4∣a 3).trans (term_dvd (show 3∣2*t-1 by omega))
  have h₆ := (by decide : 6∣a 4).trans (term_dvd (show 4∣2*(t-1) by omega))
  have h₇ := (by decide : 3∣a 2).trans (term_dvd (show 2∣t-1 by omega))
  refine ⟨⟨by omega,?_,by omega,by omega,by omega⟩,by omega,?_,?_,?_⟩
  · intro hq
    rcases (Nat.dvd_prime hq).mp (dvd_mul_right 2 t) with h|h <;> omega
  · intro he
    have := (by decide +kernel : 4∣a 16).trans (term_dvd (show 16∣2*(t-1) by omega))
    omega
  · intro i hi h
    have := h.trans (term_dvd hi)
    omega
  intro i hi h
  have := h.trans (term_dvd hi)
  omega

def DoubleHit (t : ℕ) : Prop :=
  t.Prime ∧ t%3=2 ∧ mult 2 (t-1)=3 ∧ mult 2 t=3 ∧ Bad (2*t) ∧
    a (t-1)%12=6 ∧ t%8≠1 ∧
    (∀ i, i∣2*t-1 → ¬3∣a i) ∧ (∀ i, i∣t-1 → ¬4∣a i)

def Doubles (m n k : ℕ) : Prop :=
  ∃ f : Fin k ↪o ℕ, ∀ i, m<f i ∧ 9*f i<10*m ∧ 2*f i<n ∧ DoubleHit (f i)

private theorem alternative (hm : 2^127≤ m) (hu : 20*m≤9*n) (hb : a n≤6*a m)
    (hp : t.Prime) (hl : m<t) (hs : 9*t<10*m) (hc : t%3=2) :
    mult 2 t=3 ∧ (DoubleHit t ∨ mult 2 (t-1)=2) := by
  have ht : 20≤t := by norm_num at hm;omega
  have h₀ := increasing hl
  have h₁ := increasing (show 2*t<n by omega)
  have h₂ := prime_multiple hp (by omega)
  have h₃ := mult_lower hp.pos 2
  have h₄ := Nat.lt_of_mul_lt_mul_right
    (show mult 2 t*a t<6*a t by rw [←mult_eq];omega)
  have h₅ : mult 2 t=3 := by omega
  have h₆ := increasing (show 2*(t-1)<2*t by omega)
  rw [mult_eq 2 (t-1),mult_eq 2 t,h₅,OMA.A211384.prime_increment t (by omega) hp] at h₆
  have h₇ : t-1≤a (t-1) := increasing.id_le (t-1)
  have h₈ := Nat.lt_of_mul_lt_mul_right
    (show mult 2 (t-1)*a (t-1)<4*a (t-1) by omega)
  have h₉ := mult_lower (show 0<t-1 by omega) 2
  refine ⟨h₅,?_⟩
  rcases (show mult 2 (t-1)=3 ∨ mult 2 (t-1)=2 by omega) with h|h
  · exact .inl ⟨hp,hc,h,h₅,bad_at_double hp ht hc h h₅⟩
  exact .inr h

theorem all_doubles (hm : 2^127≤ m) (hu : 20*m≤9*n) (hb : a n≤6*a m)
    (hg : 2*a n≤3*a (2*m)) : Doubles m n 100001 := by
  obtain ⟨f,hf⟩ := A211384AP.MidAP.many_three hm
  refine ⟨f,fun i => ?_⟩
  obtain ⟨hp,hl,hs,hc⟩ := hf i
  refine ⟨hl,hs,by omega,?_⟩
  obtain ⟨hx,h⟩ := alternative hm hu hb hp hl hs hc
  apply h.resolve_right
  intro hy
  have h₀ := increasing.monotone (show 2*m≤2*(f i-1) by omega)
  have h₁ := increasing (show 2*f i<n by omega)
  have h₂ := increasing (show f i-1<f i by omega)
  rw [mult_eq 2 (f i-1),hy] at h₀
  rw [mult_eq 2 (f i),hx] at h₁
  omega

theorem many_doubles (hm : 2^127≤ m) (hu : 20*m≤9*n) (hb : a n≤6*a m)
    (hg : 4*a n≤9*a (2*m)) :
    Doubles m n 100000 := by
  classical
  obtain ⟨f,hf⟩ := A211384AP.MidAP.many_three hm
  have H (i j : Fin 100001) (hij : i<j) (hi : ¬DoubleHit (f i)) (hj : ¬DoubleHit (f j)) :
      False := by
    obtain ⟨hp,hl,hs,hc⟩ := hf i
    obtain ⟨hp',hl',hs',hc'⟩ := hf j
    obtain ⟨hx,hy⟩ := alternative hm hu hb hp hl hs hc
    obtain ⟨hx',hy'⟩ := alternative hm hu hb hp' hl' hs' hc'
    have h₁ := increasing.monotone (show 2*f i≤2*(f j-1) by have := f.strictMono hij;omega)
    have h₂ := increasing (show 2*f j<n by omega)
    have h₃ := increasing (show f j-1<f j by omega)
    have h₄ := increasing (show f i-1<f i by omega)
    rw [mult_eq 2 (f i),hx,mult_eq 2 (f j-1),hy'.resolve_left hj] at h₁
    rw [mult_eq 2 (f j),hx'] at h₂
    have h₈ := increasing.monotone (show 2*m≤2*(f i-1) by omega)
    rw [mult_eq 2 (f i-1),hy.resolve_left hi] at h₈
    omega
  let S := univ.filter fun i => ¬DoubleHit (f i)
  have hs : S.card≤1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨_,hi⟩ := mem_filter.mp hi
    obtain ⟨_,hj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (H i j h hi hj).elim
    · exact h
    exact (H j i h hj hi).elim
  have hu' : 100000≤(univ\S).card := by
    have := le_card_sdiff S univ
    rw [card_univ,Fintype.card_fin] at this
    omega
  refine ⟨((univ\S).orderEmbOfCardLe hu').trans f,fun i => ?_⟩
  let j := (univ\S).orderEmbOfCardLe hu' i
  have hj : j∉S := (mem_sdiff.mp ((univ\S).orderEmbOfCardLe_mem hu' i)).2
  obtain ⟨_,hl,hs',_⟩ := hf j
  exact ⟨hl,hs',show 2*f j<n by omega,by
    change DoubleHit (f j)
    by_contra h
    exact hj (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem double_tenth_hits (hm : 2^127≤ m) (hu : 20*m≤9*n) (hb : a n≤6*a m) :
    Doubles m n 99999 := by
  classical
  obtain ⟨f,hf⟩ := A211384AP.MidAP.many_three hm
  let S := univ.filter fun i => ¬DoubleHit (f i)
  have gain (i : Fin 100001) (hi : i∈S) : 3*a (2*(f i-1))<2*a (2*f i) := by
    obtain ⟨hp,hl,hs,hc⟩ := hf i
    obtain ⟨hx,hy⟩ := alternative hm hu hb hp hl hs hc
    have h₂ := (mem_filter.mp hi).2
    rw [mult_eq 2 (f i-1),hy.resolve_left h₂,mult_eq 2 (f i),hx]
    have := increasing (show f i-1<f i by omega)
    omega
  have hs : S.card≤2 := by
    by_contra! ht
    have h₀ : 3≤S.card := by omega
    let g := S.orderEmbOfCardLe h₀
    have h₁ := gain (g 0) (S.orderEmbOfCardLe_mem _ _)
    have h₂ := gain (g 1) (S.orderEmbOfCardLe_mem _ _)
    have h₃ := gain (g 2) (S.orderEmbOfCardLe_mem _ _)
    have h₄ := f.strictMono (g.strictMono (by decide : (0 : Fin 3)<1))
    have h₅ := f.strictMono (g.strictMono (by decide : (1 : Fin 3)<2))
    have h₆ := increasing.monotone (show 2*m≤2*(f (g 0)-1) by have := (hf (g 0)).2.1;omega)
    have h₇ := increasing.monotone (show 2*f (g 0)≤2*(f (g 1)-1) by omega)
    have h₈ := increasing.monotone (show 2*f (g 1)≤2*(f (g 2)-1) by omega)
    have h₉ := increasing (show 2*f (g 2)<n by have := (hf (g 2)).2.2.1;omega)
    have h₁₀ : 2*a m≤a (2*m) := by
      rw [mult_eq]
      exact Nat.mul_le_mul_right _ (mult_lower (by norm_num at hm;omega) _)
    omega
  have hu' : 99999≤(univ\S).card := by
    have := le_card_sdiff S univ
    rw [card_univ,Fintype.card_fin] at this
    omega
  refine ⟨((univ\S).orderEmbOfCardLe hu').trans f,fun i => ?_⟩
  let j := (univ\S).orderEmbOfCardLe hu' i
  have hj : j∉S := (mem_sdiff.mp ((univ\S).orderEmbOfCardLe_mem hu' i)).2
  obtain ⟨_,hl,hs',_⟩ := hf j
  exact ⟨hl,hs',show 2*f j<n by omega,by
    change DoubleHit (f j)
    by_contra h
    exact hj (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end A211384Offset19
#print axioms A211384Offset19.many_doubles
#print axioms A211384Offset19.all_doubles
#print axioms A211384Offset19.double_tenth_hits
