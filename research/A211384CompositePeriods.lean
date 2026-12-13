import A211384CompositeExtended

/-!
# Periods forbidden at composite prime powers

Each triple (p,e,d) certifies d | p^e − 1 and a common factor of a(d)
and a(p^j), with j chosen so that p^j is still covered by the table.
When e | k this contradicts a unit increment at p^k as soon as k ≥ j.
-/

namespace A211384CompositeExtended
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Extended

set_option maxHeartbeats 33000000
set_option maxRecDepth 45000

variable {p j e k d : ℕ}

def exclusions : List (ℕ × ℕ × ℕ) :=
  [(2,2,3),(2,3,7),(2,7,127),(2,11,89),(2,23,47),(2,25,18631),(2,29,233),(2,59,179951),(2,71,228479),(2,79,2687),(2,83,167),(2,97,11447),
    (47,2,32),(47,3,122),(47,5,253),
    (59,4,2320),(59,5,3322),(59,6,7),(59,9,2918),(59,14,645),
    (83,2,3),(83,3,38),
    (107,2,3),(107,3,91),(107,5,422),
    (179,2,3),(179,3,1246),(179,5,11),
    (193,8,493440),(193,12,1959594),(193,18,542032),(193,20,1258752),(193,30,1895264),
    (197,6,8967),(197,8,53655),(197,14,488664),(197,20,3280),
    (229,2,5),(229,3,97),(229,5,836),
    (233,2,9),(233,3,7),(233,5,124),
    (263,4,480),(263,6,927),(263,10,1364),(263,15,966721),
    (283,10,4681),(283,12,224252),(283,14,29),(283,15,140671),(283,18,1160007),
    (359,4,158624),(359,6,2072),(359,10,451),(359,14,2245),
    (383,2,3),(383,3,294146),(383,5,11),
    (419,2,5),(419,3,13),(419,5,589),
    (431,2,6880),(431,5,955),
    (479,2,32),(479,3,1277933),
    (503,2,3),(503,3,3263),
    (569,6,3705),(569,8,22720),(569,10,305),(569,14,8588),
    (587,2,3),(587,3,160271),(587,5,11),
    (599,2,65),(599,3,7),(599,5,6578),
    (677,2,2028),(677,5,29692),
    (683,4,2239152),(683,18,139036),(683,30,487674),
    (719,2,3),(719,3,974),(719,5,11),
    (739,2,820),(739,3,26041),
    (743,2,84),(743,9,7346),
    (751,2,6000),(751,3,188251),(751,5,1383041),
    (839,2,3),(839,5,11),(839,9,398),
    (857,2,2782),(857,9,555992),(857,15,10168),
    (863,2,3),(863,3,49),(863,5,11),
    (883,2,1911),(883,15,72782),
    (887,2,37),(887,5,2851),
    (907,2,604),(907,3,1359),(907,5,1023),
    (967,2,77),(967,3,1206),
    (977,2,32),(977,3,112),(977,5,44),
    (983,2,3),(983,3,967273),(983,5,11),
    (1013,4,979),(1013,6,2093),(1013,10,11166),(1013,14,75486),
    (1019,2,51),(1019,3,7126),(1019,5,2602),
    (1033,2,3784),(1033,3,21672),
    (1061,2,9),(1061,3,35),(1061,5,11),
    (1087,4,305),(1087,6,1256),(1087,10,1496),(1087,15,196119),
    (1103,2,6992),
    (1151,3,36730),(1151,5,3875),(1151,8,5196),(1151,14,2390),
    (1187,42,247377),(1187,72,1086280),
    (1201,2,15025),(1201,15,42700),
    (1231,2,32),(1231,3,9),(1231,5,75),
    (1249,2,10000),(1249,3,117),
    (1259,2,9),(1259,3,1874),(1259,5,814),
    (1283,2,3),(1283,3,13),(1283,5,71),
    (1291,18,13338),(1291,24,57120),(1291,30,65208),(1291,44,15179),
    (1297,18,890568),(1297,42,2157984),(1297,44,25967),(1297,60,133650),
    (1307,2,3918),(1307,3,110294),(1307,5,202),
    (1367,2,3),(1367,3,926),(1367,5,11),
    (1381,2,2073),(1381,3,7),(1381,5,1622),
    (1483,2,318),(1483,3,117),(1483,5,193983),
    (1489,2,32),(1489,3,9),(1489,5,44),
    (1493,2,1119),(1493,3,124)]

def baseDepth (p : ℕ) := if p=2 then 21 else depth p

private def valid (w : ℕ × ℕ × ℕ) : Bool :=
  let (p,e,d) := w
  0<p && p^baseDepth p ≤ 2250000 && 0<d && d ≤ 2250000 &&
    (p^e-1)%d == 0 && Nat.gcd (lookup (p^baseDepth p)) (lookup d) != 1

private theorem all_valid : exclusions.all valid = true := by decide +kernel

def passes (p k : ℕ) : Bool :=
  exclusions.all fun w => w.1 != p || k % w.2.1 != 0

theorem passes_of_dvd (h : passes p k=true) (he : e∣k) : passes p e=true := by
  rw [passes,List.all_eq_true] at *
  rintro ⟨b,f,i⟩ hw
  have hh := h (b,f,i) hw
  simp only [Bool.or_eq_true,bne_iff_ne] at hh ⊢
  exact hh.imp_right (fun h' hs => h' (Nat.mod_eq_zero_of_dvd
    ((Nat.dvd_of_mod_eq_zero hs).trans he)))

theorem passes_of_unit (hu : a (p^k)=a (p^k-1)+1) (hs : 2250000<p^k) :
    passes p k=true := by
  rw [passes,List.all_eq_true]
  rintro ⟨b,e,d⟩ hw
  have hh := List.all_eq_true.mp all_valid (b,e,d) hw
  simp only [Bool.or_eq_true,bne_iff_ne]
  by_cases hb : b=p
  · subst b
    right
    intro he
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hh
    obtain ⟨⟨⟨⟨⟨hp,hsize⟩,hd⟩,hd'⟩,hmod⟩,hne⟩ := hh
    have hj : baseDepth p ≤ k := by
      by_contra! hh
      exact hs.not_ge ((Nat.pow_le_pow_right hp hh.le).trans hsize)
    have hdiv := (Nat.dvd_of_mod_eq_zero hmod).trans
      (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.dvd_of_mod_eq_zero he))
    exact hne (obstruction hdiv (pow_dvd_pow _ hj) (pow_pos hp _) hsize hd hd' hu)
  exact Or.inl hb

def bases := 2 :: survivors

theorem filtered (hp : p.Prime) (hp' : p≤1500) (hk : 2≤k)
    (hu : a (p^k)=a (p^k-1)+1) :
    (p=5 ∧ k=2) ∨ p∈bases ∧ passes p k=true := by
  rcases eq_or_lt_of_le hp.two_le with h|h
  · subst p
    right
    refine ⟨by simp [bases],passes_of_unit hu ?_⟩
    by_contra! h
    have hh := (checked (one_lt_pow₀ (by decide : 1<2) (by omega : k≠0))
      (Nat.Prime.not_prime_pow hk) h).mp hu
    have hd := pow_dvd_pow 2 hk
    rcases hh with hh|hh <;> rw [hh] at hd <;> exact (by decide : ¬ _) hd
  rcases odd_power hp h hk hp' hu with he|hb
  · exact Or.inl he
  right
  refine ⟨by simp [bases,hb],passes_of_unit hu ?_⟩
  by_contra! h'
  have hh := (checked (one_lt_pow₀ hp.one_lt (by omega : k≠0))
    (Nat.Prime.not_prime_pow hk) h').mp hu
  have h47 : ∀ b∈survivors, 47 ≤ b := by decide
  have := (h47 p hb).trans (Nat.le_self_pow (by omega : k≠0) p)
  omega

theorem restricted (hp : p.Prime) (hp' : p≤1500) (hk : 3≤k)
    (hu : a (p^k)=a (p^k-1)+1) (he : e∣k) : p ∈ bases.filter (passes · e) := by
  obtain ⟨hb,ha⟩ := (filtered hp hp' (by omega) hu).resolve_left (by omega)
  exact List.mem_filter.mpr ⟨hb,passes_of_dvd ha he⟩

theorem consequences (hp : p.Prime) (hp' : p≤1500) (hk : 3≤k)
    (hu : a (p^k)=a (p^k-1)+1) :
    (2∣k → p∈[59,193,197,263,283,359,569,683,733,1013,1087,1151,1187,1291,1297]) ∧
    (3∣k → p∈[59,193,197,263,283,359,431,569,677,683,733,743,839,857,883,887,1013,
      1087,1103,1187,1201,1291,1297]) ∧
    (6∣k → p∈[193,283,683,733,1187,1291,1297]) ∧
    (12∣k → p∈[733,1187,1291,1297]) ∧
    (18∣k → p=733 ∨ p=1187) ∧
    (72∣k → p=733) := by
  have alle : ∀ e ∈ [2,3,6,12,18,72], ∀ p ∈ bases.filter (passes · e),
      (e=2 → p∈[59,193,197,263,283,359,569,683,733,1013,1087,1151,1187,1291,1297]) ∧
      (e=3 → p∈[59,193,197,263,283,359,431,569,677,683,733,743,839,857,883,887,1013,
        1087,1103,1187,1201,1291,1297]) ∧
      (e=6 → p∈[193,283,683,733,1187,1291,1297]) ∧
      (e=12 → p∈[733,1187,1291,1297]) ∧
      (e=18 → p=733 ∨ p=1187) ∧
      (e=72 → p=733) := by decide +kernel
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact (alle 2 (by decide) p (restricted hp hp' hk hu h)).1 rfl
  · exact (alle 3 (by decide) p (restricted hp hp' hk hu h)).2.1 rfl
  · exact (alle 6 (by decide) p (restricted hp hp' hk hu h)).2.2.1 rfl
  · exact (alle 12 (by decide) p (restricted hp hp' hk hu h)).2.2.2.1 rfl
  · exact (alle 18 (by decide) p (restricted hp hp' hk hu h)).2.2.2.2.1 rfl
  · exact (alle 72 (by decide) p (restricted hp hp' hk hu h)).2.2.2.2.2 rfl

theorem two (hk : 2≤k) (hu : a (2^k)=a (2^k-1)+1) :
    ∀ d∈[2,3,7,11,23,25,29,59,71,79,83,97], ¬ d∣k := by
  have ha := ((filtered Nat.prime_two (by decide) hk hu).resolve_left (by omega)).2
  have h : ∀ d∈[2,3,7,11,23,25,29,59,71,79,83,97], passes 2 d = false := by decide +kernel
  intro d hd hdk
  exact Bool.false_ne_true ((h d hd).symm.trans (passes_of_dvd ha hdk))

end A211384CompositeExtended

#print axioms A211384CompositeExtended.consequences
#print axioms A211384CompositeExtended.two
