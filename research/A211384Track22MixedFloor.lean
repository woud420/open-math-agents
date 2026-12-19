import A211384Track22JointManyTotal
import A211384Track22MixedRepeatOverlap
import A211384Track22OffsetLEvenPeak

/-!
# An odd minimum in one residue class at a first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure OddFloor (n b t u c y : Nat) extends FlatStart n c y where
  odd : ¬2∣y
  residue : y%3=1
  upper : c≤b
  threshold : t+2≤u
  floor : Lower n 2 u c
  beyond : u≤y
  many : ThreeLarge y u
  small : ¬(3∣y ∨ 5∣y ∨ 7∣y ∨ 11∣y)
  four : ∃ p q r s, Factor y p ∧ Factor y q ∧ Factor y r ∧ Factor y s ∧
    7≤p ∧ p<q ∧ q<r ∧ r<s ∧ p*(q*(r*s))∣y

theorem OddFloor.same (h : OddFloor n b t u c y) (hd : d∣y) (hu : u≤d) :
    Q 2 d=c := by
  have ht := h.threshold
  have hn := h.early
  have := Nat.le_of_dvd (by have := h.large;omega : 0<y) hd
  exact Nat.le_antisymm (Nat.le_trans (h.before.odd_divisor (by omega) h.odd hd hn)
    (Nat.le_of_eq h.low)) (h.floor d hu (by omega))

theorem floor_common (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x c, Prior n → w≤x → 2*x<n → c≤b → Q 2 x≤c →
      ∃ y, t≤y ∧ y≤x ∧ ¬2∣y ∧ y%3=1 ∧ Q 2 y≤c ∧ c<Q 2 (y-1) ∧ a y≤c*modulus y := by
  induction b with
  | zero =>
    refine ⟨1,?_⟩
    intro n x c h hx _ hc hl
    have := q_pos (by decide : 0<2) (by omega : 0<x)
    omega
  | succ b ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := hg.many_early (b+1) t
    refine ⟨v+w,?_⟩
    intro n x c h hx hn hc hl
    by_cases he : c=b+1
    · subst c
      exact hw _ _ h (by omega) hn hl
    exact hv _ _ _ h (by omega) hn (by omega) hl

theorem AboveTwo.odd_floor (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ u c y, u≤w ∧ OddFloor n b t u c y ∧ ∃ p, Factor y p ∧ u+b+t<p := by
  obtain ⟨i,hi⟩ := hg.odd_small b b
  obtain ⟨j,hj⟩ := hg.mixed_seven b b
  obtain ⟨k,hk⟩ := hg.mixed_eleven b b
  obtain ⟨m,hm⟩ := hg.odd_four_distinct b b
  let F := fun u => Classical.choose (hg.three_large b u)+u+i+j+k+m+3+
    Classical.choose (hg.triples.large_factor b (u+b+t+1))
  let A := fun u => Classical.choose (floor_common hg b (F u))
  obtain ⟨w,hw⟩ := low_floor b (t+2) A
  refine ⟨w,?_⟩
  intro n x h hx hn hc
  obtain ⟨u,c,z,hu,hu',hb,hf,hz,hi',he⟩ := hw n x hx hn hc
  obtain ⟨y,hy,hl,ho,hr,hc',hd,hcost⟩ := Classical.choose_spec (floor_common hg b (F u))
    n z c h hz hi' hb (Nat.le_of_eq he)
  unfold F at hy
  have h₁ := hf y (by omega) (by omega)
  have h₂ := Nat.le_trans hc' hb
  have h₃ := Nat.le_trans hcost (Nat.mul_le_mul_right _ hb)
  have h₄ : OddBand n b y := ⟨h,⟨by omega,by omega,h₂⟩,ho⟩
  obtain ⟨p,hp,hpd,hlp⟩ := Classical.choose_spec (hg.triples.large_factor b (u+b+t+1))
    n y h (by omega) (by omega) ho h₂
  refine ⟨u,c,y,hu',⟨⟨h,by omega,by omega,by omega,hd,hcost⟩,ho,hr,hb,hu,hf,
    by omega,Classical.choose_spec (hg.three_large b u) n y h (by omega) (by omega) h₂ h₃,
    ?_,hm n y h (by omega) (by omega) ho h₂ h₃⟩,p,⟨hp,hpd⟩,by omega⟩
  intro hs
  apply Nat.not_lt_of_ge h₃
  rcases hs with he|he|he|he
  · exact hi _ _ h (by omega) (by omega) ho (.inl he) h₂
  · exact hi _ _ h (by omega) (by omega) ho (.inr he) h₂
  · exact hj _ _ h₄ (by omega) he
  exact hk _ _ h₄ (by omega) he

theorem OddFloor.prime_interval (h : OddFloor n b t u c y)
    (hp : Factor y p) (hl : u+1≤p) (hb : b+1≤p) :
    Q 2 p=c ∧ Q 2 (p-1)=c ∧ a (2*p)=a (2*p-2)+c ∧ 3∣c := by
  have hm := h.same hp.dvd (by omega)
  have hu := h.threshold
  have hi := h.large
  have hn := h.early
  have hs := Nat.le_of_dvd (by omega : 0<y) hp.dvd
  have hv := h.upper
  have hc := h.floor (p-1) (by omega) (by omega)
  have he := prime_step hp.prime (by omega)
  have ht := gap (by omega : 1≤p)
  rw [show a 1=1 by decide] at ht
  have hh : Q 2 (p-1)=c := by
    apply Nat.le_antisymm _ hc
    apply Nat.le_of_not_gt
    intro hk
    have := unit_carry (by decide : 0<2) hp.prime.large he (by omega : c+1≤a p) hk
    omega
  have ha : a (2*p)=a (2*p-2)+c := by
    rw [show 2*p-2=2*(p-1) by omega,←quot 2 p,←quot 2 (p-1),hm,hh,he,Nat.mul_add,Nat.mul_one]
  have hd := divides (Nat.dvd_mul_right 2 p)
  have hd' := divides (show 2∣2*p-2 by omega)
  rw [show a 2=3 by decide] at hd hd'
  exact ⟨hm,hh,ha,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.OddFloor.same
#print axioms A211384Rounding.floor_common
#print axioms A211384Rounding.AboveTwo.odd_floor
#print axioms A211384Rounding.OddFloor.prime_interval
