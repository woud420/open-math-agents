import A211384SixthGap

/-!
# Counting solutions with arbitrary sixth-power coefficients

For T < H ≤ 2T, 3H² ≤ X and 2NX ≤ (KT)³, where 0<K≤T,
each pair of positive coefficients A,B permits at most K distinct X.
Allowing both coefficients to range from 1 to L permits at most L²K.
-/

namespace A211384Sixth

set_option maxHeartbeats 1800000
open Finset

structure Point (A B K T X H N C D : ℕ) : Prop where
  ht : T<H
  hh : H ≤ 2*T
  hn : 0<N
  hx : 3*H^2 ≤ X
  size : 2*N*X ≤ (K*T)^3
  hu : N*((X-1)*H+1)=(H-1)*A*C^6
  hv : N*(X*H+1)=(H+1)*B*D^6

variable {A B K T X Z H J N M C D E F : ℕ}

private theorem powers (ha : 0<A) (hb : 0<B) (hT : 0<T)
    (p : Point A B K T X H N C D) :
    C^6 ≤ (K*T)^3 ∧ D^6 ≤ (K*T)^3 := by
  have hh : 1<H := Nat.lt_of_le_of_lt hT p.ht
  have hX : 0<X := lt_of_lt_of_le (by positivity) p.hx
  constructor
  · refine le_trans (Nat.le_mul_of_pos_left _ ha) (le_trans ?_ p.size)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H-1 by omega)
    rw [← mul_assoc,←p.hu]
    have hl : (X-1)*H+1 ≤ X*H := by
      have hxp := congrArg (fun i => i*H) (Nat.sub_add_cancel (show 1 ≤ X by omega))
      nlinarith only [hxp,hh]
    have hk := Nat.mul_le_mul_right (N*X) (show H ≤ 2*(H-1) by omega)
    nlinarith only [hk,Nat.mul_le_mul_left N hl]
  refine le_trans (Nat.le_mul_of_pos_left _ hb) (le_trans ?_ p.size)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H+1 by omega)
  rw [← mul_assoc,←p.hv]
  nlinarith only [Nat.le_mul_of_pos_right N hX,Nat.zero_le (N*X*H),Nat.zero_le (N*X)]

private theorem spacing (ha : 0<A) (hb : 0<B) (hT : 0<T)
    (p : Point A B K T X H N C D) (q : Point A B K T Z J M E F)
    (hj : H<J) :
    2*T < K*(J-H) := by
  have hg := gap (Nat.lt_of_le_of_lt hT p.ht) hj p.hx q.hx p.hn q.hn hb p.hu p.hv q.hu q.hv
  have hp := (powers ha hb hT p).2
  have hq := (powers ha hb hT q).1
  have hde : D*E ≤ K*T := by
    by_contra! hl
    have hr := Nat.pow_lt_pow_left hl (by decide : 6 ≠ 0)
    rw [mul_pow D E,show (K*T)^6=(K*T)^3*(K*T)^3 by ring] at hr
    exact hr.not_ge (Nat.mul_le_mul hp hq)
  have hge := hg.trans_le (Nat.mul_le_mul_right (J-H) hde)
  have hsq := Nat.pow_le_pow_left (show T ≤ H-1 by have := p.ht;omega) 2
  apply Nat.lt_of_mul_lt_mul_left (a:=T)
  nlinarith only [hge,hsq]

private theorem unique (ha : 0<A) (hb : 0<B) (hT : 0<T) (hk : K≤T)
    (p : Point A B K T X H N C D) (q : Point A B K T Z H M E F) :
    Z ≤ X := by
  by_contra! hz
  have hg := fixed_gap (Nat.lt_of_le_of_lt hT p.ht) p.hx hz p.hn q.hn hb ha p.hu p.hv q.hu q.hv
  have htx : K*T ≤ X := by
    have hh := Nat.pow_le_pow_left p.ht.le 2
    have hm := Nat.mul_le_mul_right T hk
    nlinarith only [hh,hm,p.hx,sq_nonneg H]
  have hp := Nat.pow_le_pow_left htx 3
  have hrs : N*M*Z*X ≤ X^6 := by
    have h₁ : N*X ≤ X^3 := by nlinarith only [p.size,hp,Nat.zero_le (N*X)]
    have h₂ : M*Z ≤ X^3 := by nlinarith only [q.size,hp,Nat.zero_le (M*Z)]
    nlinarith only [Nat.mul_le_mul h₁ h₂]
  have hh : 1<H := Nat.lt_of_le_of_lt hT p.ht
  have hx : 0<X := lt_of_lt_of_le (by positivity) p.hx
  have hq := Nat.mul_lt_mul_of_pos_right hg hx
  have hh₁ := Nat.le_mul_of_pos_left (X^6) (show 0 < 32*A*B by positivity)
  nlinarith only [hh₁,hq,hrs]

private def bucket (K T H : ℕ) := K*(H-T-1)/T

private theorem bucket_lt (ha : 0<A) (hb : 0<B) (hT : 0<T)
    (p : Point A B K T X H N C D) (q : Point A B K T Z J M E F)
    (hj : H<J) :
    bucket K T H < bucket K T J := by
  have h := spacing ha hb hT p q hj
  unfold bucket
  have he : K*(H-T-1) + K*(J-H) = K*(J-T-1) := by
    rw [← mul_add]
    congr 1
    have := p.ht
    omega
  have hm := Nat.div_le_div_right (show K*(H-T-1)+T ≤ K*(J-T-1) by omega) (c:=T)
  rw [Nat.add_div_right _ hT] at hm
  exact hm

theorem count (ha : 0<A) (hb : 0<B) (hT : 0<T) (hk : K ≤ T) (hk₀ : 0<K)
    (s : Finset ℕ)
    (hs : ∀ X ∈ s, ∃ H N C D, Point A B K T X H N C D) :
    s.card ≤ K := by
  choose! H N C D h using hs
  have inj : Set.InjOn (fun x => bucket K T (H x)) s := by
    intro x hx y hy he
    have hp := h x hx
    have hq := h y hy
    rcases lt_trichotomy (H x) (H y) with hl|hl|hl
    · exact False.elim ((bucket_lt ha hb hT hp hq hl).ne he)
    · rw [hl] at hp
      exact Nat.le_antisymm (unique ha hb hT hk hq hp) (unique ha hb hT hk hp hq)
    exact False.elim ((bucket_lt ha hb hT hq hp hl).ne he.symm)
  rw [← Finset.card_image_of_injOn inj]
  apply le_trans (Finset.card_le_card (t:=range K) ?_) (card_range K).le
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [mem_range]
  apply (Nat.div_lt_iff_lt_mul hT).mpr
  apply Nat.mul_lt_mul_of_pos_left _ hk₀
  have := (h y hy).hh
  omega

theorem count_twists {L : ℕ} (hT : 0<T) (hk : K ≤ T) (hk₀ : 0<K)
    (s : Finset ℕ)
    (hs : ∀ X ∈ s, ∃ A B H N C D, 0<A ∧ A≤L ∧ 0<B ∧ B≤L ∧
      Point A B K T X H N C D) :
    s.card ≤ L^2*K := by
  classical
  let t := (Icc 1 L) ×ˢ (Icc 1 L)
  let u := fun i : ℕ × ℕ =>
    s.filter (fun X => ∃ H N C D, Point i.1 i.2 K T X H N C D)
  have hsub : s ⊆ t.biUnion u := by
    intro X hx
    obtain ⟨A,B,H,N,C,D,ha,ha',hb,hb',hp⟩ := hs X hx
    exact mem_biUnion.mpr ⟨(A,B),mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha,ha'⟩,mem_Icc.mpr ⟨hb,hb'⟩⟩,
      mem_filter.mpr ⟨hx,H,N,C,D,hp⟩⟩
  calc
    _ ≤ (t.biUnion u).card := card_le_card hsub
    _ ≤ ∑ i ∈ t, (u i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ t, K := by
      apply sum_le_sum
      intro i hi
      obtain ⟨ha,hb⟩ := mem_product.mp hi
      exact count (mem_Icc.mp ha).1 (mem_Icc.mp hb).1 hT hk hk₀ (u i)
        (fun _ hx => (mem_filter.mp hx).2)
    _ = _ := by simp [t,sq]

end A211384Sixth
