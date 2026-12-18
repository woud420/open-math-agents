import A211384Dyn19SixtyFour
import A211384Dyn19NinetySix
import A211384Bit19LogPrimes

/-!
# A prime distribution forced by small fourth quotients

Count the nonsteady tripling samples among primes in the class
11 modulo 32. When the total fourth quotient is at most 36, the
steady primes are all 11 modulo 192. There are additional local
restrictions at every divisor of the preceding index.
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 3000000
variable {m k t n : ℕ}

def listed (m : ℕ) : Finset ℕ :=
  (Ioc m (2*m)).filter fun t => t.Prime ∧ 3*t<4*m ∧ t%32=11

def steady (m : ℕ) : Finset ℕ :=
  (listed m).filter fun t => mult 3 (t-1)=mult 3 t

def jumps3 (m : ℕ) : Finset ℕ :=
  (listed m).filter fun t => mult 3 (t-1)≠mult 3 t

theorem listed_bound (hm : 2^128≤ m) (hk : 1000000*k*A211384Bit19.costLog m≤3*m) :
    k≤(listed m).card := by
  obtain ⟨f,hf⟩ := A211384Bit19.supply_log hm hk
  let g : Fin k → ↥(listed m) := fun i => ⟨f i,by
    obtain ⟨hp,hl,ht,hr⟩ := hf i
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hp,ht,hr⟩⟩
  have h := Fintype.card_le_of_injective g (fun _ _ e => f.injective (congrArg Subtype.val e))
  rwa [Fintype.card_fin,Fintype.card_coe] at h

theorem jumps_bound (hm : 2^128≤ m) (hu : a (4*m)≤36*a m) :
    mult 3 m+(jumps3 m).card<36 := by
  let S := jumps3 m
  have h₀ (T : Finset ℕ) (hT : T ⊆ S) (x : ℕ) (hx : m≤x)
      (hh : ∀ i∈T, i≤x) : a (3*m)+T.card*a m≤a (3*x) := by
    induction T using Finset.induction_on_max generalizing x with
    | empty => simpa using increasing.monotone (Nat.mul_le_mul_left 3 hx)
    | @insert i T hmax ih =>
      obtain ⟨hi,hn⟩ := mem_filter.mp (hT (mem_insert_self i T))
      obtain ⟨hl,hp,ht,_⟩ := mem_filter.mp hi
      have h₁ := (mem_Ioc.mp hl).1
      have h₂ : i∉T := fun h => (hmax i h).false
      have h₃ := ih ((subset_insert i T).trans hT) (i-1) (by omega) fun j hj => by
        have := hmax j hj
        omega
      have h₄ : a (3*(i-1))+a m≤a (3*i) :=
        le_of_not_gt fun hg => hn (bounded_steady (by decide) hm hp h₁ ht hu
          (by decide : 1≤3) le_rfl hg)
      have h₅ := increasing.monotone (Nat.mul_le_mul_left 3 (hh i (mem_insert_self i T)))
      rw [card_insert_of_notMem h₂,add_mul,one_mul]
      omega
  have h₁ := h₀ S le_rfl ((4*m-1)/3) (by norm_num at hm;omega) fun i hi => by
    have := (mem_filter.mp (mem_filter.mp hi).1).2.2.1
    omega
  have h₂ := increasing (show 3*((4*m-1)/3)<4*m by norm_num at hm;omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=a m)
  rw [add_mul,←mult_eq]
  exact h₁.trans_lt (h₂.trans_le hu)

theorem steady_bound (hm : 2^128≤ m) (hu : a (4*m)≤36*a m)
    (hk : 1000000*k*A211384Bit19.costLog m≤3*m) :
    k+mult 3 m<(steady m).card+36 := by
  have hh := listed_bound hm hk
  have h : (steady m).card+(jumps3 m).card=(listed m).card :=
    card_filter_add_card_filter_not ..
  have := jumps_bound hm hu
  omega

theorem steady_pattern (hu : a (4*m)≤36*a m) (ht : t∈steady m) :
    t%192=11 ∧ (mult 3 t=28 ∨ mult 3 t=32) ∧
    (a (3*t-1)=a (3*(t-1))+12 ∨ a (3*t-1)=a (3*(t-1))+24) ∧
    (∀ j, j∣3*(t-1) → ¬5∣a j ∧ ¬9∣a j) := by
  obtain ⟨hi,hs⟩ := mem_filter.mp ht
  obtain ⟨hl,hp,h₁,hr⟩ := mem_filter.mp hi
  have h₀ := (mem_Ioc.mp hl).1
  have := increasing h₀
  have := increasing h₁
  have hx : mult 3 t<36 := Nat.lt_of_mul_lt_mul_right
    (show mult 3 t*a t<36*a t by rw [←mult_eq];omega)
  have hn : ¬3∣t := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₂ := scale_constant_dvd (by omega) hp hs
  rw [show a 3=4 by decide] at h₂
  have h₃ := (by decide +kernel : 360∣a 32).trans (term_dvd (show 32∣3*t-1 by omega))
  have h₄ := (by decide : 12∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₅ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₆ := increasing (show 3*t-1<3*t by omega)
  have h₇ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  have h₈ : t%64≠43 := fun h => residue64 hp h (by omega) hs
  have h₉ : t%96≠43 := fun h => residue96 hp h (by omega) hs
  have h₁₀ : 28≤ mult 3 t := le_of_not_gt fun h =>
    A211384Reflect19.residue32 hp hr h hs
  refine ⟨by omega,by omega,by omega,?_⟩
  intro j hj
  have h := term_dvd hj
  exact ⟨fun he => by have := he.trans h;omega,fun he => by have := he.trans h;omega⟩

theorem steady_omit (hu : a (4*m)≤36*a m) (ht : t∈steady m) :
    ¬7∣t-1 ∧ ¬11∣t-1 ∧ ¬13∣t-1 ∧ ¬17∣t-1 ∧ ¬19∣t-1 := by
  obtain ⟨hr,_,_,h⟩ := steady_pattern hu ht
  refine ⟨fun hh => (h 42 (by omega)).2 (by decide +kernel),
    fun hh => (h 22 (by omega)).2 (by decide +kernel),
    fun hh => (h 26 (by omega)).1 (by decide +kernel),
    fun hh => (h 51 (by omega)).1 (by decide +kernel),
    fun hh => (h 114 (by omega)).1 (by rw [←A211384GreedyTable.Fifth.table_eq 114 (by decide) (by decide)]; decide +kernel)⟩

end A211384Dyn19
#print axioms A211384Dyn19.jumps_bound
#print axioms A211384Dyn19.steady_bound
#print axioms A211384Dyn19.steady_pattern
#print axioms A211384Dyn19.steady_omit
