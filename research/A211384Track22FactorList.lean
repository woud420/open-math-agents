import A211384Track22Repeated

/-!
# A bounded part and a list of distinct large prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat}

structure RestrictedFactors (x t : Nat) : Prop where
  cube : ∀ p, IsPrime p → t≤p → p^3∣x → False
  square : ∀ p q, IsPrime p → IsPrime q → t≤p → t≤q → p*p∣x → q*q∣x → p=q

structure FactorList (x t m d : Nat) (l : List Nat) : Prop where
  smooth : Smooth m t
  factors : LargeFactors x t l
  extra : d=1 ∨ (d∈l ∧ d*d∣x)
  equation : x=m*(d*l.prod)

theorem extract_factors (hr : RestrictedFactors x t) (hx : 0<x) :
    ∃ m d l, FactorList x t m d l := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases he : ∃ p, Factor x p ∧ t≤p
    · obtain ⟨p,⟨hp,ht⟩,hmin⟩ := least_of_exists he
      obtain ⟨k,y,hy,hnd⟩ := strip_power hx hp.prime
      have hk : k≠0 := by
        intro h
        rw [h,Nat.pow_zero,Nat.one_mul] at hy
        exact hnd (hy ▸ hp.dvd)
      have hd : y∣x := ⟨p^k,by rw [Nat.mul_comm,←hy]⟩
      have hy' := Nat.pos_of_dvd_of_pos hd hx
      have hw : k≤2 := Nat.le_of_not_lt fun hh => hr.cube p hp.prime ht
        (Nat.dvd_trans (Nat.pow_dvd_pow p hh) ⟨y,hy⟩)
      have hs : RestrictedFactors y t := ⟨fun q hq hl hv =>
        hr.cube q hq hl (Nat.dvd_trans hv hd),fun q r hq hr' hl hi hv hu =>
        hr.square q r hq hr' hl hi (Nat.dvd_trans hv hd) (Nat.dvd_trans hu hd)⟩
      have hh := lt_index (Nat.one_lt_pow hk hp.prime.large) hy'
      obtain ⟨m,d,l,h⟩ := ih y (by omega) hs hy'
      have ha (q) (hq : q∈l) : Factor x q ∧ t≤q ∧ p<q := by
        obtain ⟨hq',hl⟩ := h.factors.2 q hq
        have hv : Factor x q := ⟨hq'.prime,Nat.dvd_trans hq'.dvd hd⟩
        have hm : p≤q := Nat.le_of_not_lt fun hi => hmin q hi ⟨hv,hl⟩
        have hn : p≠q := fun he => hnd (he ▸ hq'.dvd)
        exact ⟨hv,hl,by omega⟩
      have hf : LargeFactors x t (p::l) := by
        refine ⟨List.pairwise_cons.mpr ⟨fun q hq => (ha q hq).2.2,h.factors.1⟩,?_⟩
        exact List.forall_mem_cons.mpr ⟨⟨hp,ht⟩,fun q hq => ⟨(ha q hq).1,(ha q hq).2.1⟩⟩
      by_cases h₁ : k=1
      · refine ⟨m,d,p::l,h.smooth,hf,h.extra.imp_right (fun h =>
          ⟨List.mem_cons_of_mem p h.1,Nat.dvd_trans h.2 hd⟩),?_⟩
        rw [hy,h₁,Nat.pow_one,h.equation,List.prod_cons]
        ac_rfl
      rw [show k=2 by omega,Nat.pow_two] at hy
      have hu : d=1 := by
        rcases h.extra with h'|⟨hl,hv⟩
        · exact h'
        obtain ⟨hf',ht',hh'⟩ := ha d hl
        have := hr.square p d hp.prime hf'.prime ht ht' ⟨y,hy⟩ (Nat.dvd_trans hv hd)
        omega
      refine ⟨m,p,p::l,h.smooth,hf,.inr ⟨.head _,y,hy⟩,?_⟩
      rw [hy,h.equation,hu,Nat.one_mul,List.prod_cons]
      ac_rfl
    exact ⟨x,1,[],fun p hp hd => Nat.lt_of_not_ge fun hl => he ⟨p,⟨hp,hd⟩,hl⟩,
      ⟨.nil,by simp⟩,.inl rfl,by simp⟩

end A211384Rounding
#print axioms A211384Rounding.extract_factors
