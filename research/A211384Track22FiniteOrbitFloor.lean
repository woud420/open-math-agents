import A211384Track22FiniteOrbitSplit

/-!
# Building a bounded sheet with the number of distant primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem Prior.orbit_above_floor (h : Prior n) {z B : Nat} (hz : 0<z) (hx : 0<x)
    (ht : 1<t) (hl : (orbitAbove z t).card≤k) (hb : t≤B) (hs : SpanVacant z (spanGridCost k) B)
    (hh : l.Pairwise (· > ·)) (hf : ∀ i∈l, ∃ p, Factor z p ∧ x=p*i)
    (hy : 1<y) (hu : y≤x) (he : ∀ i∈l,y≤ i) (hn : x<n) (hp : p=2 ∨ p=3) :
    ∃ l' : List Nat, l'⊆l ∧ l'.Pairwise (· > ·) ∧ SpanSet z x B l' ∧
      ∃ m,y≤m ∧ m=max y (x/B) ∧ (∀ i∈l', m≤ i) ∧ fee p l*a y≤fee p l'*a m := by
  obtain ⟨front,tail,rfl,hm,h₁,h₂⟩ := orbit_above_split hz hx ht hl hb hs hh hf
  obtain ⟨ho,ho',_⟩ := List.pairwise_append.mp hh
  have ha : ∀ i∈tail, y≤ i := fun _ hi=>he _ (List.mem_append.mpr (.inr hi))
  let m := max y (x/B)
  have h₃ : ∀ i∈front, m≤ i := by
    intro i hi
    obtain ⟨r,fr,hr,hi'⟩ := hm i hi
    have h₀ := fr.prime.large
    have h₄ : x/B≤x/r := Nat.div_le_div_left hr (by omega)
    have h₅ : x/r=i := by rw [hi',Nat.mul_div_cancel_left _ (by omega)]
    have := he _ (List.mem_append.mpr (.inl hi))
    unfold m
    omega
  have h₄ : ∀ i∈tail, y≤ i ∧ spanGridCost k*i≤m :=
    fun i hi=>⟨ha _ hi,Nat.le_trans (h₂ _ hi) (le_max_right _ _)⟩
  have hp' : IsPrime p := hp.elim (fun e=>e.symm ▸ twoPrime) (fun e=>e.symm ▸ threePrime)
  have h₅ : (p=2 ∧ 2*2^k≤spanGridCost k) ∨ (p≠2 ∧ p^k≤spanGridCost k) := by
    unfold spanGridCost
    rcases hp with rfl|rfl
    · exact .inl ⟨rfl,Nat.le_add_right ..⟩
    exact .inr ⟨by decide,Nat.le_add_left ..⟩
  have h₆ := Nat.div_le_self x B
  have hn' : m≤x := by unfold m;omega
  refine ⟨front,fun _ hi=>List.mem_append.mpr (.inl hi),ho,hm,
    m,le_max_left _ _,rfl,h₃,?_⟩
  rw [span_fee_append,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h.span_grid_group hp' h₅ ho' h₁ hy (le_max_left _ _)
    (by omega) h₄)

variable {z B : Nat}

theorem Prior.orbit_above_grid (h : Prior n)
    (hz : 27≤z) (hn : z<n) (hc : SmallFour z) (he : a (2*z)=modulus (2*z))
    (ht : 3≤t) (hl : (orbitAbove z t).card≤k) (hb : t≤B) (hs : SpanVacant z (spanGridCost k) B) :
    ∃ m l, SpanGrid z B m l := by
  obtain ⟨l,ho,hr⟩ := span_removals (p:=2) (by omega : 0<z)
  obtain ⟨e,hm⟩ := span_project_sheet hz hc
  have hh : ∀ i∈l, 6≤ i ∧ 2*i≤z-1 :=
    fun i hi=>hm.2 i ((hm.1 i).mpr ((hr _).mp hi))
  have ha := deletion_bound twoPrime (by omega : 0<z) hr
    (by rw [Nat.one_mul];exact Nat.le_of_eq he : a (2*z)≤1*modulus (2*z))
  rw [Nat.one_mul] at ha
  obtain ⟨front,hf,ho',hp,m,hm',hm'',h₁,h₂⟩ := h.orbit_above_floor (by omega : 0<z)
    (by omega : 0<z) (by omega) hl hb hs ho (by
      intro i hi
      obtain ⟨p,fp,_,he⟩ := (hr _).mp hi
      exact ⟨p,⟨fp,i,he⟩,he⟩) (by decide : 1<6) (by omega)
      (fun i hi=>(hh _ hi).1) hn (Or.inl (rfl : (2:Nat)=2))
  have h₃ := Nat.le_trans (Nat.mul_le_mul ha (by decide : 7≤a 6)) h₂
  rw [span_grid_fee_eq ho'] at h₃

  have h₄ : z/B≤z/3 := Nat.div_le_div_left (by omega) (by decide)
  have h₅ : 3*m≤z := by omega
  refine ⟨m,front.toFinset,hm',h₅,?_,?_,h₃⟩
  · intro i hi
    have hi' := List.mem_toFinset.mp hi
    exact ⟨h₁ i hi',(hh _ (hf hi')).2⟩
  intro i hi
  have hi' := List.mem_toFinset.mp hi
  obtain ⟨p,fp,hp',hi''⟩ := hp _ hi'
  obtain ⟨r,fr,hr',he'⟩ := (hr _).mp (hf hi')
  have h₆ := h₁ i hi'
  have h₇ := Nat.mul_right_cancel (by omega : 0< i) (hi''.symm.trans he')
  have h₈ := fr.large
  exact ⟨p,fp,by omega,hp',hi''⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_above_floor
#print axioms A211384Rounding.Prior.orbit_above_grid
