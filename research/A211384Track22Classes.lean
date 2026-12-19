import A211384Track22Nineteen

/-!
# Restrictions modulo fifteen on large factors and their pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat}

def Single (p : Nat) := p%15=4 ∨ p%15=11 ∨ p%15=14
def Group (k p : Nat) := p%15=k ∨ p%15=(4*k)%15

structure GoodClasses (x t : Nat) : Prop where
  single : ∀ p, Factor x p → t≤p → Single p ∨ Group 2 p ∨ Group 7 p
  pair : ∀ p q, Factor x p → Factor x q → t≤p → t≤q → p≠q → (p*q)%15≠1

theorem AboveTwo.good_classes (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x u, OddBand n b x → t≤u → GoodClasses x u := by
  obtain ⟨t,ht⟩ := hg.fifteen_pair b
  refine ⟨t+16,?_⟩
  intro n x u h hu
  constructor
  · intro p hp hl
    obtain ⟨_,hn,hc⟩ := h.factor hp
    have hh := ht n p h.before (by omega) hn hc (no_three_prime hp.prime)
    have h₁ : ¬3∣p := by intro he;rcases hp.prime.factors _ he with he|he <;> omega
    have h₂ : ¬5∣p := by intro he;rcases hp.prime.factors _ he with he|he <;> omega
    unfold Single Group
    omega
  intro p q hp hq h₁ h₂ hne
  have hh := Nat.le_mul_of_pos_right p (by omega : 0<q)
  obtain ⟨_,hn,hc⟩ := h.part ((hp.coprime hq hne).mul_dvd_of_dvd_of_dvd hp.dvd hq.dvd)
    (by omega : 1<p*q)
  exact ht n (p*q) h.before (by omega) hn hc (no_three_pair hp.prime hq.prime)

theorem GoodClasses.inject (h : GoodClasses x t) (hf : LargeFactors x t l)
    (ho : ∀ p∈l, Single p) : l.length≤3 := by
  have hd : (l.map (· % 15)).Nodup := by
    apply List.pairwise_map.mpr
    apply hf.1.imp_of_mem
    intro p q hp hq hl he
    obtain ⟨hp',hu⟩ := hf.2 p hp
    obtain ⟨hq',hv⟩ := hf.2 q hq
    apply h.pair p q hp' hq' hu hv (by omega)
    rw [Nat.mul_mod,←he]
    rcases ho p hp with h₁|h₁|h₁ <;> rw [h₁] <;> decide
  have ht : l.map (· % 15) ⊆ [4,11,14] := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    simpa [Single] using ho p hp
  have := hd.length_le_of_subset ht
  simpa using this

theorem GoodClasses.constant (h : GoodClasses x t) (hf : LargeFactors x t l)
    (hk : k=2 ∨ k=7) (ho : ∀ p∈l, Group k p) (hp : p∈l) :
    ∀ q∈l, q%15=p%15 := by
  intro q hq
  by_cases he : p=q
  · rw [he]
  obtain ⟨hp',hu⟩ := hf.2 p hp
  obtain ⟨hq',hv⟩ := hf.2 q hq
  have hh := h.pair p q hp' hq' hu hv he
  rw [Nat.mul_mod] at hh
  rcases hk with rfl|rfl <;> rcases ho p hp with hi|hi <;> rcases ho q hq with hj|hj <;>
    rw [hi,hj] at hh ⊢ <;> first | rfl | exact False.elim (hh (by decide))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.good_classes
#print axioms A211384Rounding.GoodClasses.inject
#print axioms A211384Rounding.GoodClasses.constant
