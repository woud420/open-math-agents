import A211384TightStable

namespace A211384Product
open Finset SuperGrowth OMA.S_oeis_a211384
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem nine {u v : ℕ} (hu : 2≤u) (huv : u≤v)
    (hw : 8*(v-u)≤u) {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v) :
    min 60 (#S+2)*a u ≤ a (9*v) := by
  have hv := prime_factor hu huv (by decide : 2≤3) hw hS
    (by decide +kernel) (by decide +kernel)
  rwa [show 3*a (3*3)=60 by decide +kernel] at hv

theorem twenty_five {u v : ℕ} (hu : 2≤u) (huv : u≤v)
    (hw : 24*(v-u)≤u) {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v) :
    min 1085 (#S+2)*a u ≤ a (25*v) := by
  have hv := prime_factor hu huv (by decide : 2≤5) hw hS
    (by decide +kernel) (by decide +kernel)
  rwa [show 5*a (5*5)=1085 by decide +kernel] at hv

theorem nineteen {u v : ℕ} (hu : 2≤u) (huv : u≤v)
    (hw : 360*(v-u)≤u) {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v) :
    min 1206577273 (#S+2)*a u ≤ a (361*v) := by
  have h : a 19 = 121 ∧ a (19*19) = 63504067 := by decide +kernel
  have hQ : Q 19 19 = 524827 := by rw [Q,h.1,h.2]
  have hv := prime_factor hu huv (by decide : 2≤19) hw hS
    (by rw [hQ];norm_num) (by rw [h.1,hQ];decide)
  rwa [show 19*a (19*19)=1206577273 by rw [h.2]] at hv

end A211384Product
#print axioms A211384Product.nine
#print axioms A211384Product.twenty_five
#print axioms A211384Product.nineteen
