import A211384OrderData
import A211384SquareGap

/-! # Correctness of the 480 order certificates given an exact prefix -/

namespace A211384OrderData
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Million A211384OrderSquare

set_option maxHeartbeats 1000000

private theorem pow_factor {r g n k : ℕ} (h : r ∣ g) (he : n ≤ k) :
    r^n ∣ g^k := (pow_dvd_pow r he).trans (pow_dvd_pow_of_dvd h k)

private theorem root {r t x z : ℕ} (he : x = r^t) (hx : x < 2^1024)
    (hr : r.Prime) (hd : r ∣ x) (hz : r ∣ z) :
    rootTest x z = true := by
  have ht : t ≤ 1024 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left hr.two_le t
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1024 ≤ t)
    omega
  rw [rootTest,beq_iff_eq,Nat.mod_eq_zero_of_dvd]
  rw [he] at hd ⊢
  exact pow_factor (Nat.dvd_gcd hz hd) ht

private theorem root_fermat {r t x : ℕ} (he : x = r^t) (hx : x < 2^1024)
    (hr : r.Prime) (hd : r ∣ x) (ho : ¬ 2 ∣ x) :
    rootTest x (power 2 x (Nat.log2 (x-1)+1) (x-1) + x - 1) = true := by
  let z := power 2 x (Nat.log2 (x-1)+1) (x-1)
  have hne : ((2:ℕ):ZMod r) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    exact ho ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hr.ne_one ▸ hd)
  have : Fact r.Prime := ⟨hr⟩
  have hdiv : r-1 ∣ x-1 := by
    rw [he]
    simpa using Nat.pow_sub_one_dvd_pow_sub_one r (one_dvd t)
  have hpow : ((2:ℕ):ZMod r)^(x-1) = 1 := by
    obtain ⟨k,hk⟩ := hdiv
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one hne,one_pow]
  have hp : z ≡ 2^(x-1) [MOD x] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_pow]
    exact power_eq _ _ _ _ Nat.lt_log2_self
  have hm : (z:ZMod r) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr (hp.of_dvd hd),Nat.cast_pow,hpow]
  have hle : 1 ≤ z+x := by have := Nat.le_of_dvd (show 0 < x by rw [he]; exact pow_pos hr.pos _) hd; have := hr.two_le; omega
  apply root he hx hr hd
  apply (Nat.modEq_iff_dvd' hle).mp
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_one,Nat.cast_add,hm,(ZMod.natCast_eq_zero_iff ..).mpr hd,add_zero]

private theorem probable_sound {p : ℕ} (hp : p.Prime) (hl : 125000 < p)
    (hk : p ≤ 500000) (hlookup : lookup p = a p) (hx : lookup p < 2^1024)
    (hn : IsPrimePow (a (p^2))) :
    probable p = true := by
  have hd : a p ∣ a (p^2) := term_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  rw [← he] at hd
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp hd
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [pow_zero] at ht
    have : p ≤ a p := increasing.id_le p
    omega
  have hrd : r ∣ a p := by rw [ht]; exact dvd_pow_self _ ht0
  have ho : ¬ 2 ∣ a p := by
    intro h
    have h' : 2 ∣ r^t := ht ▸ h
    have hr2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.prime_two.dvd_of_dvd_pow h')
    subst r
    have hr' := prime_with_even_term_mod_twelve hp (by omega) h
    obtain ⟨j,hj⟩ := power_two_exponent_even (by omega) (fun h => by omega)
      (OMA.A211384.prime_increment p (by omega) hp) ht.symm
    exact A211384Stream.no_prime hp hr' hk (j:=j) (by rw [ht,hj,pow_mul]; rfl)
  rw [hlookup] at hx
  simp only [probable,hlookup,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  exact ⟨⟨prime_passes hp (by omega),by
    by_cases h : r ∣ Nat.factorial 1000
    · exact Or.inr (root ht hx hr hrd h)
    · exact Or.inl (by rw [ht]; exact ((hr.coprime_iff_not_dvd.mpr h).pow_left t).gcd_eq_one)⟩,
    root_fermat ht hx hr hrd ho⟩

private theorem smallPrime_sound {r : ℕ} (h : smallPrime r = true) : r.Prime := by
  rw [smallPrime,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (A211384Million.prime_iff h.1).mp h.2

private theorem mem_of_dvd {r : ℕ} {l : List ℕ} (h : ∀ q ∈ l, Nat.Prime q)
    (hr : r.Prime) (hd : r ∣ l.prod) : r ∈ l := by
  induction l with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons q l ih =>
    rw [List.prod_cons,hr.dvd_mul] at hd
    rcases hd with hd|hd
    · have hh := ((Nat.dvd_prime (h q List.mem_cons_self)).mp hd).resolve_left hr.ne_one
      exact List.mem_cons.mpr (Or.inl hh)
    · exact List.mem_cons.mpr (Or.inr (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hd))

variable (prefix_exact : ∀ d, 0 < d → d ≤ 500000 → lookup d = a d ∧ (125000 < d → Good d))

include prefix_exact in
private theorem valid_sound {p m g : ℕ} {w : Witness} (h : valid p (a p) w = true)
    (hg : g ∣ a p) (he : a (p^2) = g*(a p)^m) (hu : a (p^2) = a (p^2-1)+g) : w.2.2.prod ∣ m := by
  obtain ⟨d,b,l⟩ := w
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hd,hd'⟩,hdvd⟩,hb⟩,hb'⟩,hx⟩,hr⟩ := h
  rw [(prefix_exact d hd hd').1] at hb'
  have hl : ∀ q ∈ l, Nat.Prime q := fun q hq => smallPrime_sound (hr q hq).1
  have hor : orderOf (a p : ZMod b) = l.prod := by
    apply orderOf_eq_of_pow_and_pow_div_prime
      (List.prod_pos (fun r h => (hl r h).pos)) ((returns_iff _ _ _ hb).mp hx)
    intro r hq hdiv heq
    have hh := (hr r (mem_of_dvd hl hq hdiv)).2
    rw [(returns_iff _ _ _ hb).mpr heq] at hh
    contradiction
  rw [← hor]
  apply A211384SquareGap.order (Nat.dvd_of_mod_eq_zero hdvd) (Nat.dvd_of_mod_eq_zero hb') hg he hu
  apply (isUnit_pow_iff (List.prod_pos (fun r h => (hl r h).pos)).ne').mp
  rw [(returns_iff _ _ _ hb).mp hx]
  exact isUnit_one

include prefix_exact in
private theorem period_sound {p m g : ℕ} {ws : List Witness}
    (h : ws.all (valid p (a p)) = true) (hg : g ∣ a p) (he : a (p^2) = g*(a p)^m)
    (hu : a (p^2) = a (p^2-1)+g) : period ws ∣ m := by
  induction ws with
  | nil => exact one_dvd _
  | cons w ws ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact Nat.lcm_dvd (valid_sound prefix_exact h.1 hg he hu) (ih h.2)

include prefix_exact in
private theorem rejects_sound {p m g : ℕ} {ws : List Witness}
    (hl : 125000 < p) (hk : p ≤ 500000) (hm : 0 < m)
    (hg : g ∣ a p) (he : a (p^2) = g*(a p)^m) (hu : a (p^2) = a (p^2-1)+g)
    (h : rejects p ws = true) : False := by
  simp only [rejects,(prefix_exact p (by omega) hk).1,
    Bool.and_eq_true,decide_eq_true_eq] at h
  have hle := Nat.le_of_dvd (by omega : 0 < m) (period_sound prefix_exact h.1 hg he hu)
  have hx : p ≤ a p := increasing.id_le p
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg (by omega)
  have hb := A211384SquareGap.growth_bound (by omega : 1 < a p)
    (show (a p)^m ≤ a (p^2) by rw [he]; exact Nat.le_mul_of_pos_left _ hg0)
  exact h.2.not_ge ((Nat.pow_le_pow_left (Nat.sub_le_sub_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 396 hle)) 14000) 4).trans hb)

private theorem scan_sound {s i p : ℕ} (h : scan s i = true)
    (hl : s < p) (hu : p ≤ s+i) : row p = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases le_or_gt p (s+i) with h'|h'
    · exact ih h.1 h'
    rw [show p=s+i+1 by omega]
    exact h.2

include prefix_exact in
theorem large {p : ℕ} (hp : p.Prime) (hl : 125000 < p)
    (hn : IsPrimePow (a (p^2))) : 500000 < p := by
  by_contra! hk
  obtain ⟨g,m,hg,hm,he,hu⟩ := A211384SquareGap.shape hp (by omega) hn
  have hr := scan_sound step74 hl (by omega)
  simp only [row,Bool.and_eq_true,prime_passes hp (by omega),Bool.not_true,Bool.false_or,
    decide_eq_true_eq] at hr
  have hr' := hr.2
  rw [probable_sound hp hl hk (prefix_exact p hp.pos hk).1 hr.1 hn,Bool.not_true,Bool.false_or,
    List.any_eq_true] at hr'
  obtain ⟨⟨q,ws⟩,_,hw⟩ := hr'
  simp only [Bool.and_eq_true,beq_iff_eq] at hw
  obtain ⟨rfl,hws⟩ := hw
  exact rejects_sound prefix_exact hl hk hm hg he hu hws


end A211384OrderData
