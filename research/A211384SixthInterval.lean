import A211384SixthTwist
import A211384SixthCount
import A211384SixthSplit

/-!
# A bound on the exceptional set in each multiplier interval

The two residual factors satisfy (RD)¹⁰ < H. Thus both coefficients
are bounded by the tenth root of 2T and the smaller coefficient by
its twentieth root. The gap inequalities give a bound on the number
of points with each pair of coefficients.
-/

namespace A211384Sixth
open Finset

set_option maxHeartbeats 1800000

private theorem rectangle {K T I J : ℕ} (hT : 0<T) (hk : K ≤ T) (hk₀ : 0<K)
    (s : Finset ℕ)
    (hs : ∀ X ∈ s, ∃ A B H N C D, 0<A ∧ A≤I ∧ 0<B ∧ B≤J ∧
      Point A B K T X H N C D) :
    s.card ≤ I*J*K := by
  classical
  let t := (Icc 1 I) ×ˢ (Icc 1 J)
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
    _ = _ := by simp [t]

private theorem levels {T : ℕ} (ht : 3456 ≤ T) :
    let L := Nat.nthRoot 10 (2*T)
    0<L ∧ 4*L ≤ T ∧ 2*T ≤ (4*L^2)^8 := by
  intro L
  have hl : 1 ≤ L := (Nat.le_nthRoot_iff (by decide : 10≠0)).mpr
    (show 1^10 ≤ 2*T by norm_num; omega)
  have hp : L^10 ≤ 2*T := (Nat.le_nthRoot_iff (by decide : 10≠0)).mp le_rfl
  have hm : 2*T < (L+1)^10 := Nat.lt_pow_nthRoot_add_one (by decide) _
  refine ⟨hl,?_,?_⟩
  · by_cases h : L ≤ 1
    · omega
    have h₁ := Nat.pow_le_pow_left (show 2 ≤ L by omega) 9
    have h₂ := Nat.mul_le_mul_right L h₁
    rw [← pow_succ] at h₂
    norm_num at h₂
    omega
  apply hm.le.trans
  rw [show 4*L^2=(2*L)^2 by ring,←pow_mul]
  exact (Nat.pow_le_pow_left (show L+1 ≤ 2*L by omega) 10).trans
    (Nat.pow_le_pow_right (by omega : 0 < 2*L) (by decide))

private theorem upper {X H T D L : ℕ} (hl : X^32 < H^100) (ht : H ≤ 2*T)
    (hp : 2*T ≤ (4*L^2)^8) (hd : D ≤ L) :
    2*D*X ≤ (4*L*T)^3 := by
  have h₁ : X ≤ (2*T)^3*(4*L^2) := by
    apply (Nat.pow_left_strictMono (by decide : 32≠0)).le_iff_le.mp
    refine hl.le.trans ((Nat.pow_le_pow_left ht 100).trans ?_)
    rw [mul_pow ((2*T)^3),←pow_mul,show (2*T)^100=(2*T)^(3*32)*(2*T)^4 by ring]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left hp 4).trans (by rw [← pow_mul])
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) h₁).trans (by ring_nf; exact le_rfl)

private theorem combine {T : ℕ} (ht : 3456 ≤ T)
    (s : Finset ℕ)
    (hs : ∀ X ∈ s, ∃ A B H N C D, 0<A ∧ 0<B ∧ (A*B)^10 ≤ 2*T ∧
      Point A B (4*Nat.nthRoot 10 (2*T)) T X H N C D) :
    s.card^4 ≤ 8192*T := by
  classical
  let L := Nat.nthRoot 10 (2*T)
  let I := Nat.nthRoot 20 (2*T)
  let t := s.filter (fun X => ∃ A B H N C D, 0<A ∧ A≤I ∧ 0<B ∧ B≤L ∧
    Point A B (4*L) T X H N C D)
  obtain ⟨hl,hk,_⟩ := levels ht
  have h₁ : t.card ≤ I*L*(4*L) :=
    rectangle (by omega : 0<T) hk (by omega) t (fun _ hx => (mem_filter.mp hx).2)
  have h₂ : (s \ t).card ≤ L*I*(4*L) := by
    apply rectangle (by omega : 0<T) hk (by omega)
    intro X hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨A,B,H,N,C,D,ha,hb,hp,hpt⟩ := hs X hx
    have h₃ : A*B ≤ L := (Nat.le_nthRoot_iff (by decide)).mpr hp
    have h₄ : B ≤ A := by
      by_contra! h
      have hm := Nat.pow_le_pow_left (Nat.mul_le_mul_left A h.le) 10
      rw [←sq,←pow_mul] at hm
      have ha' : A ≤ I := (Nat.le_nthRoot_iff (by decide)).mpr (hm.trans hp)
      have hb' := (Nat.le_mul_of_pos_left _ ha).trans h₃
      exact hn (mem_filter.mpr ⟨hx,A,B,H,N,C,D,ha,ha',hb,hb',hpt⟩)
    have hm := Nat.pow_le_pow_left (Nat.mul_le_mul_right B h₄) 10
    rw [←sq,←pow_mul] at hm
    have hb' : B ≤ I := (Nat.le_nthRoot_iff (by decide)).mpr (hm.trans hp)
    have ha' := (Nat.le_mul_of_pos_right _ hb).trans h₃
    exact ⟨A,B,H,N,C,D,ha,ha',hb,hb',hpt⟩
  have ht' : t ⊆ s := filter_subset _ _
  have h₃ : s.card ≤ 8*I*L^2 := by
    rw [← card_sdiff_add_card_eq_card ht']
    nlinarith only [h₁,h₂]
  have hI : I^2 ≤ L := by
    apply (Nat.le_nthRoot_iff (by decide : 10≠0)).mpr
    rw [← pow_mul]
    exact (Nat.le_nthRoot_iff (by decide : 20≠0)).mp le_rfl
  have hL : L^10 ≤ 2*T := (Nat.le_nthRoot_iff (by decide : 10≠0)).mp le_rfl
  calc
    _ ≤ (8*I*L^2)^4 := Nat.pow_le_pow_left h₃ 4
    _ = 4096*(I^2)^2*L^8 := by ring
    _ ≤ 4096*L^2*L^8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hI 2))
    _ ≤ _ := by rw [mul_assoc,←pow_add,show 2+8=10 by decide]; omega

theorem interval {T : ℕ} (ht : 3456 ≤ T) (s : Finset ℕ)
    (hs : ∀ X ∈ s, ∃ Y H G P R D : ℕ,
      X=Y+1 ∧ T<H ∧ H≤2*T ∧ X^32 < H^100 ∧ H^100 < X^35 ∧ G ∣ X*Y ∧
      (Y*H+1)*(X*H+1) = G*P^6*R ∧ H^2-1 = G*D ∧ (R*D)^10 < H) :
    s.card^4 ≤ 8192*T := by
  apply combine ht
  intro X hx
  obtain ⟨Y,H,G,P,R,D,hxy,h₁,h₂,hl,hr,hg,huv,hd,hm⟩ := hs X hx
  obtain ⟨A,B,C,F,ha,hb,_,_,hab,_,hu,hv⟩ := split hxy (by omega) hg huv hd
  have hs₁ := (sizes (ht.trans h₁.le) hl hr).1
  have hs₂ : 0<R*D := by rw [←hab]; positivity
  have hd₀ := Nat.pos_of_mul_pos_left hs₂
  have hd₁ := Nat.pos_of_mul_pos_right hs₂
  have hh : (R*D)^10 ≤ 2*T := hm.le.trans h₂
  have hd₂ := (Nat.le_mul_of_pos_left _ hd₁).trans
    ((Nat.le_nthRoot_iff (by decide : 10≠0)).mpr hh)
  have hsize := upper hl h₂ (levels ht).2.2 hd₂
  rw [←hab] at hh
  rw [←show X-1=Y by omega] at hu
  exact ⟨A,B,H,D,C,F,ha,hb,hh,h₁,h₂,hd₀,hs₁,hsize,hu,hv⟩

end A211384Sixth
