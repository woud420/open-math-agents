import A211384APNinthData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Ninth
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_4900 : ∀ n : Fin 100,
    passes (8*(4900+n.val)) && passes (9*(4900+n.val)) := by decide +kernel

theorem sample_5000 : ∀ n : Fin 100,
    passes (8*(5000+n.val)) := by decide +kernel

theorem sample_5100 : ∀ n : Fin 100,
    passes (8*(5100+n.val)) := by decide +kernel

theorem sample_5200 : ∀ n : Fin 100,
    passes (8*(5200+n.val)) := by decide +kernel

theorem sample_5300 : ∀ n : Fin 100,
    passes (8*(5300+n.val)) := by decide +kernel

theorem sample_5400 : ∀ n : Fin 100,
    passes (8*(5400+n.val)) := by decide +kernel

theorem sample_5500 : ∀ n : Fin 100,
    passes (8*(5500+n.val)) := by decide +kernel

end A211384AP.Ninth
#print axioms A211384AP.Ninth.sample_4900
