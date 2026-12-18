import A211384Offset19Tail

/-!
# Primes congruent to five modulo seven between two high rows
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

theorem five_seven (hp : p.Prime) (hl : 20≤p) (hc : p%7=5)
    (hx : 2*x=3*p-1) (hx' : 6≤ mult 2 x) (hx'' : mult 2 x≤12)
    (he : mult 2 (x-1)=mult 2 x) (hs : mult 3 (p-1)=mult 3 p)
    (h₀ : 48< mult 3 p) (h₁ : mult 3 p<56) : False := by
  have h₂ := scale_constant_dvd (by omega) hp hs
  rw [show a 3=4 by decide] at h₂
  have h₃ : mult 3 p=52 := by omega
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have h₄ := (by decide : 3∣a 2).trans (term_dvd (show 2∣p-1 by omega))
  have h₅ := (by decide +kernel : 39∣a 14).trans (term_dvd (show 14∣3*p-1 by omega))
  have h₆ := increasing (show 3*(p-1)<3*p-1 by omega)
  have h₇ := increasing (show 3*p-1<3*p by omega)
  rw [mult_eq 3 p,h₃,OMA.A211384.prime_increment p (by omega) hp] at h₇
  rw [mult_eq 3 (p-1),hs,h₃] at h₆
  have h₈ : a (3*p-1)=52*a (p-1)+39 := by omega
  have h₉ := mult_eq 2 (x-1)
  rw [show 2*(x-1)=3*(p-1) by omega,mult_eq 3 (p-1),hs,h₃,he] at h₉
  rw [←hx,mult_eq 2 x,h₉] at h₈
  have h₁₀ : mult 2 x ∣ 39 :=
    (Nat.dvd_add_right (dvd_mul_right (mult 2 x) (a (x-1)))).mp
      (h₈ ▸ dvd_mul_right (mult 2 x) (a x))
  interval_cases mult 2 x <;> omega

def inSeven (t u : ℕ) : Finset ℕ := (Ioc t u).filter fun i => i.Prime ∧ i%7=5

theorem Tail.seven_change (h : Tail m r) (he : ∀ s, r≤ s → s≤3*u/2 → 6≤ mult 2 s)
    (ht : 2*r=3*t-1) (hu : 3*u<4*m) (hr : mult 3 u=52)
    (hp : p∈inSeven t u) :
    a (3*(p-1))+mult 2 (3*p/2)*a m+a m≤
      a (3*p)+mult 2 (3*(p-1)/2)*a m := by
  obtain ⟨⟨hl,hp'⟩,hp,hc⟩ := (mem_filter.mp hp).imp_left mem_Ioc.mp
  have hm := h.large
  have hm' : 20≤ m := (by decide : 20≤2^128).trans hm
  have hi := h.inside
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  let x := 3*p/2
  have hx : 2*x=3*p-1 := by unfold x;omega
  have hx' : 3*(p-1)/2=x-1 := by omega
  change a (3*(p-1))+mult 2 x*a m+a m≤_
  rw [hx']
  have h₀ := h.down (show r≤x-1 by omega) (show x-1≤x by omega) (by omega)
  have h₁ := increasing (show 3*(p-1)<3*p by omega)
  by_contra! hh
  have h₂ := Nat.mul_le_mul_right (a m) h₀
  have h₃ : mult 2 (x-1)=mult 2 x := by
    by_contra! hj
    have := Nat.mul_le_mul_right (a m) (show mult 2 x+1≤ mult 2 (x-1) by omega)
    rw [Nat.succ_mul] at this
    omega
  have h₄ := bounded_steady (by decide) hm hp (by omega) (by omega : 3*p<4*m) h.right
    (by decide : 1≤3) le_rfl (by omega)
  have h₅ := increasing (show 2*r<3*p by omega)
  have h₆ := increasing.monotone hp'
  have h₇ := increasing (show 3*u<4*m by omega)
  rw [mult_eq 3 u,hr] at h₇
  have h₈ := h.left
  have h₉ := h.right
  have h₁₀ := increasing (show m<p by omega)
  have h₁₁ := increasing (show 3*p<4*m by omega)
  apply five_seven hp (by omega) hc hx (he x (by omega) (by omega))
    (h.low_at (by omega) (by omega)) h₃ h₄
  · exact Nat.lt_of_mul_lt_mul_right (show 48*a p< mult 3 p*a p by rw [←mult_eq];omega)
  exact Nat.lt_of_mul_lt_mul_right (show mult 3 p*a p<56*a p by rw [←mult_eq];omega)

theorem Tail.seven_bound (h : Tail m r) (he : ∀ s, r≤ s → s≤3*u/2 → 6≤ mult 2 s)
    (ht : 2*r=3*t-1) (hu : 3*u<4*m) (hr : mult 3 u=52) (hl : t≤u) :
    (inSeven t u).card+mult 2 (3*u/2)<4+mult 2 r := by
  have hm := h.large
  have hi := h.inside
  have estimate (S : Finset ℕ) (hs : S⊆inSeven t u) (j : ℕ) (hj : t≤j) (hj' : j≤u)
      (hb : ∀ i ∈ S, i≤j) :
      a (3*t)+mult 2 (3*j/2)*a m+S.card*a m ≤ a (3*j)+mult 2 r*a m := by
    induction S using Finset.induction_on_max generalizing j with
    | empty =>
      have ha := increasing.monotone (show 3*t≤3*j by omega)
      have hc := Nat.mul_le_mul_right (a m)
        (h.down le_rfl (by omega : r≤3*j/2) (by omega))
      simp only [card_empty,zero_mul,add_zero]
      omega
    | @insert i S hmax ih =>
      have hi' := hs (mem_insert_self i S)
      have hj₀ := hb i (mem_insert_self i S)
      have hj₁ := (mem_Ioc.mp (mem_filter.mp hi').1).1
      have h₀ : i∉S := fun h => (hmax i h).false
      have h₁ := ih ((subset_insert i S).trans hs) (i-1) (by omega) (by omega) fun l hh => by
        have := hmax l hh
        omega
      have h₂ := h.seven_change he ht hu hr hi'
      have h₃ := increasing.monotone (show 3*i≤3*j by omega)
      have h₄ := Nat.mul_le_mul_right (a m)
        (h.down (by omega : r≤3*i/2) (by omega : 3*i/2≤3*j/2) (by omega))
      rw [card_insert_of_notMem h₀,add_mul,one_mul]
      omega
  have hh := estimate _ le_rfl u hl le_rfl fun i hi => (mem_Ioc.mp (mem_filter.mp hi).1).2
  have h₀ := h.left.trans_le (increasing.monotone (show 2*r≤3*t by omega))
  have h₁ := (increasing (show 3*u<4*m by omega)).trans_le h.right
  apply Nat.lt_of_mul_lt_mul_right (a:=a m)
  rw [add_mul,add_mul]
  omega

theorem Tail.seven (h : Tail m r) (he : ¬ManyBefore (4*m) 100000)
    (ht : 2*r=3*t-1) (hu : 5*u≤6*m) (hr : mult 3 u=52) (hl : t≤u) :
    (inSeven t u).card+6<4+mult 2 r := by
  have hm := h.large
  have hh := h.seven_bound (u:=u) (fun s h₀ _ => h.floor h₀ (by omega) he)
    ht (by norm_num at hm;omega) hr hl
  have := h.floor (show r≤3*u/2 by omega) (by omega) he
  omega

theorem Tail.seven_between (h : Tail m r) (ht : 2*r=3*t-1)
    (hu : 3*u<4*m) (hr : HighRow u y) (hy : 2*y=3*u-1) (hl : t≤u) :
    (inSeven t u).card+mult 2 y<4+mult 2 r ∧
    (inSeven t u).card≤9 ∧
    (mult 2 r=mult 2 y → (inSeven t u).card≤3) := by
  have hg : 6≤ mult 2 y := by have := hr.2.2;omega
  have hh := h.seven_bound (u:=u) (fun s h₀ _ => hg.trans
    (h.down h₀ (by omega) (by omega))) ht hu hr.1 hl
  rw [show 3*u/2=y by omega] at hh
  have := h.low
  exact ⟨hh,by omega,by omega⟩

end A211384Offset19
#print axioms A211384Offset19.Tail.seven
#print axioms A211384Offset19.Tail.seven_between
