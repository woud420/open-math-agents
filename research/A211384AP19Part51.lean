import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 382500 through 389999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_12750 : window 12750 5 := by decide +kernel
private theorem sub_12755 : window 12755 5 := by decide +kernel
private theorem sub_12760 : window 12760 5 := by decide +kernel
private theorem sub_12765 : window 12765 5 := by decide +kernel
private theorem sub_12770 : window 12770 5 := by decide +kernel
private theorem sub_12775 : window 12775 5 := by decide +kernel
private theorem sub_12780 : window 12780 5 := by decide +kernel
private theorem sub_12785 : window 12785 5 := by decide +kernel
private theorem sub_12790 : window 12790 5 := by decide +kernel
private theorem sub_12795 : window 12795 5 := by decide +kernel
private theorem sub_12800 : window 12800 5 := by decide +kernel
private theorem sub_12805 : window 12805 5 := by decide +kernel
private theorem sub_12810 : window 12810 5 := by decide +kernel
private theorem sub_12815 : window 12815 5 := by decide +kernel
private theorem sub_12820 : window 12820 5 := by decide +kernel
private theorem sub_12825 : window 12825 5 := by decide +kernel
private theorem sub_12830 : window 12830 5 := by decide +kernel
private theorem sub_12835 : window 12835 5 := by decide +kernel
private theorem sub_12840 : window 12840 5 := by decide +kernel
private theorem sub_12845 : window 12845 5 := by decide +kernel
private theorem sub_12850 : window 12850 5 := by decide +kernel
private theorem sub_12855 : window 12855 5 := by decide +kernel
private theorem sub_12860 : window 12860 5 := by decide +kernel
private theorem sub_12865 : window 12865 5 := by decide +kernel
private theorem sub_12870 : window 12870 5 := by decide +kernel
private theorem sub_12875 : window 12875 5 := by decide +kernel
private theorem sub_12880 : window 12880 5 := by decide +kernel
private theorem sub_12885 : window 12885 5 := by decide +kernel
private theorem sub_12890 : window 12890 5 := by decide +kernel
private theorem sub_12895 : window 12895 5 := by decide +kernel
private theorem sub_12900 : window 12900 5 := by decide +kernel
private theorem sub_12905 : window 12905 5 := by decide +kernel
private theorem sub_12910 : window 12910 5 := by decide +kernel
private theorem sub_12915 : window 12915 5 := by decide +kernel
private theorem sub_12920 : window 12920 5 := by decide +kernel
private theorem sub_12925 : window 12925 5 := by decide +kernel
private theorem sub_12930 : window 12930 5 := by decide +kernel
private theorem sub_12935 : window 12935 5 := by decide +kernel
private theorem sub_12940 : window 12940 5 := by decide +kernel
private theorem sub_12945 : window 12945 5 := by decide +kernel
private theorem sub_12950 : window 12950 5 := by decide +kernel
private theorem sub_12955 : window 12955 5 := by decide +kernel
private theorem sub_12960 : window 12960 5 := by decide +kernel
private theorem sub_12965 : window 12965 5 := by decide +kernel
private theorem sub_12970 : window 12970 5 := by decide +kernel
private theorem sub_12975 : window 12975 5 := by decide +kernel
private theorem sub_12980 : window 12980 5 := by decide +kernel
private theorem sub_12985 : window 12985 5 := by decide +kernel
private theorem sub_12990 : window 12990 5 := by decide +kernel
private theorem sub_12995 : window 12995 5 := by decide +kernel

theorem sweep_51 : window 12750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_12750 (window.add sub_12755 sub_12760))
    (window.add sub_12765 (window.add sub_12770 sub_12775)))
    (window.add (window.add sub_12780 (window.add sub_12785 sub_12790))
    (window.add sub_12795 (window.add sub_12800 sub_12805))))
    (window.add (window.add (window.add sub_12810 (window.add sub_12815 sub_12820))
    (window.add sub_12825 (window.add sub_12830 sub_12835)))
    (window.add (window.add sub_12840 (window.add sub_12845 sub_12850))
    (window.add (window.add sub_12855 sub_12860)
    (window.add sub_12865 sub_12870)))))
    (window.add (window.add (window.add (window.add sub_12875 (window.add sub_12880 sub_12885))
    (window.add sub_12890 (window.add sub_12895 sub_12900)))
    (window.add (window.add sub_12905 (window.add sub_12910 sub_12915))
    (window.add sub_12920 (window.add sub_12925 sub_12930))))
    (window.add (window.add (window.add sub_12935 (window.add sub_12940 sub_12945))
    (window.add sub_12950 (window.add sub_12955 sub_12960)))
    (window.add (window.add sub_12965 (window.add sub_12970 sub_12975))
    (window.add (window.add sub_12980 sub_12985)
    (window.add sub_12990 sub_12995))))))

end A211384AP19
#print axioms A211384AP19.sweep_51
