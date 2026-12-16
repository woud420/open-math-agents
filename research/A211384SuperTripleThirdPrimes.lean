import A211384SuperTripleThirdRect

/-!
# Distinct prime pairs with the same reduced overlap
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
namespace Third
variable {i j K L k E u v h m n : ℕ}
open Finset

theorem band_block (hK : 0<K) (hi : 0 < i) :
    ∀ᶠ q : ℕ in atTop, ∃ f : Fin K ↪ ℕ, ∀ t, Band i q (f t) := by
  filter_upwards [block (show 0<20*i by omega) hK] with q hq
  obtain ⟨f,hf⟩ := hq
  refine ⟨f,fun t => ?_⟩
  obtain ⟨hp,ht,hl,hu⟩ := hf t
  rw [mul_assoc] at hl
  rw [add_mul,mul_assoc] at hu
  exact ⟨hp,ht,by omega,by rw [add_mul];omega⟩

theorem separate {a b : ℕ} (f : Fin a ↪ ℕ) (g : Fin (b+a) ↪ ℕ) :
    ∃ z : Fin b ↪ Fin (b+a), ∀ i j, f i≠g (z j) := by
  let S := univ.filter (fun j => g j ∈ univ.image f)
  have hS : #S≤a := by
    rw [←card_image_of_injective S g.injective]
    have h : S.image g ⊆ univ.image f := by
      intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hj).2
    exact (card_le_card h).trans_eq (by rw [card_image_of_injective _ f.injective,
      card_univ,Fintype.card_fin])
  let T := univ \ S
  have hT : Fintype.card (Fin b) ≤ Fintype.card T := by
    rw [Fintype.card_fin,Fintype.card_coe]
    have h := le_card_sdiff S univ
    rw [card_univ,Fintype.card_fin] at h
    unfold T
    omega
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le hT
  refine ⟨z.trans (Function.Embedding.subtype _),fun i j he => ?_⟩
  apply (mem_sdiff.mp (z j).2).2
  exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_univ _,he⟩⟩

structure Witness (c : Fin 4) (k x y q r B L : ℕ) : Prop where
  earlier : ∀ d ∈ (level k x y).properDivisors, d<2*(q*r)
  lower : B*greedy k x y < reduced k x y
  held : reduced k x y ≤ kept c k x y ^ 3
  power : largePrimePower L (kept c k x y)

def PrimeTable (i j k q r B L K : ℕ) : Prop :=
  Rectangle i j k q r B ∧ ∃ c, ∃ f g : Fin K ↪ ℕ, (∀ t, Band i q (f t)) ∧
    (∀ t, Band j r (g t)) ∧ (∀ s t, f s≠g t) ∧
    Function.Injective (fun z : Fin K × Fin K => level k (f z.1) (g z.2)) ∧
    ∀ s t, Witness c k (f s) (g t) q r B L

theorem Rectangle.cell (h : Rectangle i j k q r B) (hL : L.factorial^3≤B)
    (hx : Band i q x) (hy : Band j r y) :
    ∃ c, Witness c k x y q r B L := by
  have hh := h.gain x y hx hy
  obtain ⟨c,hc⟩ := some_side h.pos hx.prime.one_lt hy.prime.one_lt (Nat.zero_lt_of_lt hh)
  refine ⟨c,?_,hh,hc,large_factor ?_⟩
  · intro d hd
    obtain ⟨⟨w,hw⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
    have h₂ : 2≤w := by
      by_contra! h₀
      interval_cases w <;> simp_all
    have hi := h.upper x y hx hy
    have hz := Nat.mul_le_mul_left d h₂
    omega
  have hg := greedy_pos h.pos hx.prime.pos hy.prime.pos
  have ht := (hL.trans (Nat.le_mul_of_pos_right _ hg)).trans_lt (hh.trans_le hc)
  exact lt_of_not_ge fun he => ht.not_ge (Nat.pow_le_pow_left he 3)

theorem distinct (hk : 0<k) (f g : Fin K ↪ ℕ)
    (hf : ∀ t, Band i q (f t)) (hg : ∀ t, Band j r (g t)) (hd : ∀ s t, f s≠g t) :
    Function.Injective (fun z : Fin K × Fin K => level k (f z.1) (g z.2)) := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ he
  change 3*(k*(f s*g t)) = 3*(k*(f s'*g t')) at he
  have hh := Nat.eq_of_mul_eq_mul_left hk (Nat.eq_of_mul_eq_mul_left (by decide) he)
  have hp := (hf s).prime
  have hz : f s ∣ f s'*g t' := hh ▸ dvd_mul_right ..
  have ha := hp.dvd_mul.mp hz
  rw [Nat.prime_dvd_prime_iff_eq hp (hf s').prime,
    Nat.prime_dvd_prime_iff_eq hp (hg t').prime] at ha
  have hs := ha.resolve_right (hd _ _)
  have ht := Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [←hs] at hh : f s*g t=f s*g t')
  exact Prod.ext (f.injective hs) (g.injective ht)

theorem table (hK : 0<K) (hi : 0 < i) (hj : 0 < j) :
    ∃ m, ∀ q r, m≤q → m≤r → ∀ k B L, L.factorial^3≤B →
      Rectangle i j k q r B → PrimeTable i j k q r B L K := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (band_block (by omega : 0<4*K) hi)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (band_block
    (show 0<4^(4*K)*K+4*K by positivity) hj)
  refine ⟨a+b,fun q r hq hr k B L hL h => ?_⟩
  obtain ⟨f,hf⟩ := ha q (by omega)
  obtain ⟨g,hg⟩ := hb r (by omega)
  obtain ⟨z,hz⟩ := separate f g
  choose χ hχ using fun s t => h.cell hL (hf s) (hg (z t))
  obtain ⟨c,w,p,hc⟩ := monochrome χ
  have hu : ∀ s, Band i q (w.trans f s) := fun s => hf _
  have hv : ∀ t, Band j r (p.trans (z.trans g) t) := fun t => hg _
  have hd : ∀ s t, w.trans f s≠p.trans (z.trans g) t := fun s t => hz _ _
  refine ⟨h,c,w.trans f,p.trans (z.trans g),hu,hv,hd,distinct h.pos _ _ hu hv hd,?_⟩
  intro s t
  rw [←hc s t]
  exact hχ _ _

end Third
end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.table
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.distinct
