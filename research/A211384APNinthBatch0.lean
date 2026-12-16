import A211384APNinthData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Ninth
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_0 : ∀ n : Fin 100,
    passes (8*(0+n.val)) && passes (9*(0+n.val)) := by decide +kernel

theorem sample_100 : ∀ n : Fin 100,
    passes (8*(100+n.val)) && passes (9*(100+n.val)) := by decide +kernel

theorem sample_200 : ∀ n : Fin 100,
    passes (8*(200+n.val)) && passes (9*(200+n.val)) := by decide +kernel

theorem sample_300 : ∀ n : Fin 100,
    passes (8*(300+n.val)) && passes (9*(300+n.val)) := by decide +kernel

theorem sample_400 : ∀ n : Fin 100,
    passes (8*(400+n.val)) && passes (9*(400+n.val)) := by decide +kernel

theorem sample_500 : ∀ n : Fin 100,
    passes (8*(500+n.val)) && passes (9*(500+n.val)) := by decide +kernel

theorem sample_600 : ∀ n : Fin 100,
    passes (8*(600+n.val)) && passes (9*(600+n.val)) := by decide +kernel

end A211384AP.Ninth
#print axioms A211384AP.Ninth.sample_0
