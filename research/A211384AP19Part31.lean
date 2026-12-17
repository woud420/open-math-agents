import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 232500 through 239999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_7750 : window 7750 5 := by decide +kernel
private theorem sub_7755 : window 7755 5 := by decide +kernel
private theorem sub_7760 : window 7760 5 := by decide +kernel
private theorem sub_7765 : window 7765 5 := by decide +kernel
private theorem sub_7770 : window 7770 5 := by decide +kernel
private theorem sub_7775 : window 7775 5 := by decide +kernel
private theorem sub_7780 : window 7780 5 := by decide +kernel
private theorem sub_7785 : window 7785 5 := by decide +kernel
private theorem sub_7790 : window 7790 5 := by decide +kernel
private theorem sub_7795 : window 7795 5 := by decide +kernel
private theorem sub_7800 : window 7800 5 := by decide +kernel
private theorem sub_7805 : window 7805 5 := by decide +kernel
private theorem sub_7810 : window 7810 5 := by decide +kernel
private theorem sub_7815 : window 7815 5 := by decide +kernel
private theorem sub_7820 : window 7820 5 := by decide +kernel
private theorem sub_7825 : window 7825 5 := by decide +kernel
private theorem sub_7830 : window 7830 5 := by decide +kernel
private theorem sub_7835 : window 7835 5 := by decide +kernel
private theorem sub_7840 : window 7840 5 := by decide +kernel
private theorem sub_7845 : window 7845 5 := by decide +kernel
private theorem sub_7850 : window 7850 5 := by decide +kernel
private theorem sub_7855 : window 7855 5 := by decide +kernel
private theorem sub_7860 : window 7860 5 := by decide +kernel
private theorem sub_7865 : window 7865 5 := by decide +kernel
private theorem sub_7870 : window 7870 5 := by decide +kernel
private theorem sub_7875 : window 7875 5 := by decide +kernel
private theorem sub_7880 : window 7880 5 := by decide +kernel
private theorem sub_7885 : window 7885 5 := by decide +kernel
private theorem sub_7890 : window 7890 5 := by decide +kernel
private theorem sub_7895 : window 7895 5 := by decide +kernel
private theorem sub_7900 : window 7900 5 := by decide +kernel
private theorem sub_7905 : window 7905 5 := by decide +kernel
private theorem sub_7910 : window 7910 5 := by decide +kernel
private theorem sub_7915 : window 7915 5 := by decide +kernel
private theorem sub_7920 : window 7920 5 := by decide +kernel
private theorem sub_7925 : window 7925 5 := by decide +kernel
private theorem sub_7930 : window 7930 5 := by decide +kernel
private theorem sub_7935 : window 7935 5 := by decide +kernel
private theorem sub_7940 : window 7940 5 := by decide +kernel
private theorem sub_7945 : window 7945 5 := by decide +kernel
private theorem sub_7950 : window 7950 5 := by decide +kernel
private theorem sub_7955 : window 7955 5 := by decide +kernel
private theorem sub_7960 : window 7960 5 := by decide +kernel
private theorem sub_7965 : window 7965 5 := by decide +kernel
private theorem sub_7970 : window 7970 5 := by decide +kernel
private theorem sub_7975 : window 7975 5 := by decide +kernel
private theorem sub_7980 : window 7980 5 := by decide +kernel
private theorem sub_7985 : window 7985 5 := by decide +kernel
private theorem sub_7990 : window 7990 5 := by decide +kernel
private theorem sub_7995 : window 7995 5 := by decide +kernel

theorem sweep_31 : window 7750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_7750 (window.add sub_7755 sub_7760))
    (window.add sub_7765 (window.add sub_7770 sub_7775)))
    (window.add (window.add sub_7780 (window.add sub_7785 sub_7790))
    (window.add sub_7795 (window.add sub_7800 sub_7805))))
    (window.add (window.add (window.add sub_7810 (window.add sub_7815 sub_7820))
    (window.add sub_7825 (window.add sub_7830 sub_7835)))
    (window.add (window.add sub_7840 (window.add sub_7845 sub_7850))
    (window.add (window.add sub_7855 sub_7860)
    (window.add sub_7865 sub_7870)))))
    (window.add (window.add (window.add (window.add sub_7875 (window.add sub_7880 sub_7885))
    (window.add sub_7890 (window.add sub_7895 sub_7900)))
    (window.add (window.add sub_7905 (window.add sub_7910 sub_7915))
    (window.add sub_7920 (window.add sub_7925 sub_7930))))
    (window.add (window.add (window.add sub_7935 (window.add sub_7940 sub_7945))
    (window.add sub_7950 (window.add sub_7955 sub_7960)))
    (window.add (window.add sub_7965 (window.add sub_7970 sub_7975))
    (window.add (window.add sub_7980 sub_7985)
    (window.add sub_7990 sub_7995))))))

end A211384AP19
#print axioms A211384AP19.sweep_31
