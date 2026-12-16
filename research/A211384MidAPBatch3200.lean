import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_3200 : ∀ n : Fin 100,
    passes (9*(3200+n.val)) && passes (10*(3200+n.val)) := by decide +kernel

theorem sample_3300 : ∀ n : Fin 100,
    passes (9*(3300+n.val)) && passes (10*(3300+n.val)) := by decide +kernel

theorem sample_3400 : ∀ n : Fin 100,
    passes (9*(3400+n.val)) && passes (10*(3400+n.val)) := by decide +kernel

theorem sample_3500 : ∀ n : Fin 100,
    passes (9*(3500+n.val)) && passes (10*(3500+n.val)) := by decide +kernel

theorem sample_3600 : ∀ n : Fin 100,
    passes (9*(3600+n.val)) && passes (10*(3600+n.val)) := by decide +kernel

theorem sample_3700 : ∀ n : Fin 100,
    passes (9*(3700+n.val)) && passes (10*(3700+n.val)) := by decide +kernel

theorem sample_3800 : ∀ n : Fin 100,
    passes (9*(3800+n.val)) && passes (10*(3800+n.val)) := by decide +kernel

theorem sample_3900 : ∀ n : Fin 100,
    passes (9*(3900+n.val)) && passes (10*(3900+n.val)) := by decide +kernel

end A211384AP.MidAP
