import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 322500 through 329999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_10750 : window 10750 5 := by decide +kernel
private theorem sub_10755 : window 10755 5 := by decide +kernel
private theorem sub_10760 : window 10760 5 := by decide +kernel
private theorem sub_10765 : window 10765 5 := by decide +kernel
private theorem sub_10770 : window 10770 5 := by decide +kernel
private theorem sub_10775 : window 10775 5 := by decide +kernel
private theorem sub_10780 : window 10780 5 := by decide +kernel
private theorem sub_10785 : window 10785 5 := by decide +kernel
private theorem sub_10790 : window 10790 5 := by decide +kernel
private theorem sub_10795 : window 10795 5 := by decide +kernel
private theorem sub_10800 : window 10800 5 := by decide +kernel
private theorem sub_10805 : window 10805 5 := by decide +kernel
private theorem sub_10810 : window 10810 5 := by decide +kernel
private theorem sub_10815 : window 10815 5 := by decide +kernel
private theorem sub_10820 : window 10820 5 := by decide +kernel
private theorem sub_10825 : window 10825 5 := by decide +kernel
private theorem sub_10830 : window 10830 5 := by decide +kernel
private theorem sub_10835 : window 10835 5 := by decide +kernel
private theorem sub_10840 : window 10840 5 := by decide +kernel
private theorem sub_10845 : window 10845 5 := by decide +kernel
private theorem sub_10850 : window 10850 5 := by decide +kernel
private theorem sub_10855 : window 10855 5 := by decide +kernel
private theorem sub_10860 : window 10860 5 := by decide +kernel
private theorem sub_10865 : window 10865 5 := by decide +kernel
private theorem sub_10870 : window 10870 5 := by decide +kernel
private theorem sub_10875 : window 10875 5 := by decide +kernel
private theorem sub_10880 : window 10880 5 := by decide +kernel
private theorem sub_10885 : window 10885 5 := by decide +kernel
private theorem sub_10890 : window 10890 5 := by decide +kernel
private theorem sub_10895 : window 10895 5 := by decide +kernel
private theorem sub_10900 : window 10900 5 := by decide +kernel
private theorem sub_10905 : window 10905 5 := by decide +kernel
private theorem sub_10910 : window 10910 5 := by decide +kernel
private theorem sub_10915 : window 10915 5 := by decide +kernel
private theorem sub_10920 : window 10920 5 := by decide +kernel
private theorem sub_10925 : window 10925 5 := by decide +kernel
private theorem sub_10930 : window 10930 5 := by decide +kernel
private theorem sub_10935 : window 10935 5 := by decide +kernel
private theorem sub_10940 : window 10940 5 := by decide +kernel
private theorem sub_10945 : window 10945 5 := by decide +kernel
private theorem sub_10950 : window 10950 5 := by decide +kernel
private theorem sub_10955 : window 10955 5 := by decide +kernel
private theorem sub_10960 : window 10960 5 := by decide +kernel
private theorem sub_10965 : window 10965 5 := by decide +kernel
private theorem sub_10970 : window 10970 5 := by decide +kernel
private theorem sub_10975 : window 10975 5 := by decide +kernel
private theorem sub_10980 : window 10980 5 := by decide +kernel
private theorem sub_10985 : window 10985 5 := by decide +kernel
private theorem sub_10990 : window 10990 5 := by decide +kernel
private theorem sub_10995 : window 10995 5 := by decide +kernel

theorem sweep_43 : window 10750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_10750 (window.add sub_10755 sub_10760))
    (window.add sub_10765 (window.add sub_10770 sub_10775)))
    (window.add (window.add sub_10780 (window.add sub_10785 sub_10790))
    (window.add sub_10795 (window.add sub_10800 sub_10805))))
    (window.add (window.add (window.add sub_10810 (window.add sub_10815 sub_10820))
    (window.add sub_10825 (window.add sub_10830 sub_10835)))
    (window.add (window.add sub_10840 (window.add sub_10845 sub_10850))
    (window.add (window.add sub_10855 sub_10860)
    (window.add sub_10865 sub_10870)))))
    (window.add (window.add (window.add (window.add sub_10875 (window.add sub_10880 sub_10885))
    (window.add sub_10890 (window.add sub_10895 sub_10900)))
    (window.add (window.add sub_10905 (window.add sub_10910 sub_10915))
    (window.add sub_10920 (window.add sub_10925 sub_10930))))
    (window.add (window.add (window.add sub_10935 (window.add sub_10940 sub_10945))
    (window.add sub_10950 (window.add sub_10955 sub_10960)))
    (window.add (window.add sub_10965 (window.add sub_10970 sub_10975))
    (window.add (window.add sub_10980 sub_10985)
    (window.add sub_10990 sub_10995))))))

end A211384AP19
#print axioms A211384AP19.sweep_43
