import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 52500 through 59999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_1750 : window 1750 5 := by decide +kernel
private theorem sub_1755 : window 1755 5 := by decide +kernel
private theorem sub_1760 : window 1760 5 := by decide +kernel
private theorem sub_1765 : window 1765 5 := by decide +kernel
private theorem sub_1770 : window 1770 5 := by decide +kernel
private theorem sub_1775 : window 1775 5 := by decide +kernel
private theorem sub_1780 : window 1780 5 := by decide +kernel
private theorem sub_1785 : window 1785 5 := by decide +kernel
private theorem sub_1790 : window 1790 5 := by decide +kernel
private theorem sub_1795 : window 1795 5 := by decide +kernel
private theorem sub_1800 : window 1800 5 := by decide +kernel
private theorem sub_1805 : window 1805 5 := by decide +kernel
private theorem sub_1810 : window 1810 5 := by decide +kernel
private theorem sub_1815 : window 1815 5 := by decide +kernel
private theorem sub_1820 : window 1820 5 := by decide +kernel
private theorem sub_1825 : window 1825 5 := by decide +kernel
private theorem sub_1830 : window 1830 5 := by decide +kernel
private theorem sub_1835 : window 1835 5 := by decide +kernel
private theorem sub_1840 : window 1840 5 := by decide +kernel
private theorem sub_1845 : window 1845 5 := by decide +kernel
private theorem sub_1850 : window 1850 5 := by decide +kernel
private theorem sub_1855 : window 1855 5 := by decide +kernel
private theorem sub_1860 : window 1860 5 := by decide +kernel
private theorem sub_1865 : window 1865 5 := by decide +kernel
private theorem sub_1870 : window 1870 5 := by decide +kernel
private theorem sub_1875 : window 1875 5 := by decide +kernel
private theorem sub_1880 : window 1880 5 := by decide +kernel
private theorem sub_1885 : window 1885 5 := by decide +kernel
private theorem sub_1890 : window 1890 5 := by decide +kernel
private theorem sub_1895 : window 1895 5 := by decide +kernel
private theorem sub_1900 : window 1900 5 := by decide +kernel
private theorem sub_1905 : window 1905 5 := by decide +kernel
private theorem sub_1910 : window 1910 5 := by decide +kernel
private theorem sub_1915 : window 1915 5 := by decide +kernel
private theorem sub_1920 : window 1920 5 := by decide +kernel
private theorem sub_1925 : window 1925 5 := by decide +kernel
private theorem sub_1930 : window 1930 5 := by decide +kernel
private theorem sub_1935 : window 1935 5 := by decide +kernel
private theorem sub_1940 : window 1940 5 := by decide +kernel
private theorem sub_1945 : window 1945 5 := by decide +kernel
private theorem sub_1950 : window 1950 5 := by decide +kernel
private theorem sub_1955 : window 1955 5 := by decide +kernel
private theorem sub_1960 : window 1960 5 := by decide +kernel
private theorem sub_1965 : window 1965 5 := by decide +kernel
private theorem sub_1970 : window 1970 5 := by decide +kernel
private theorem sub_1975 : window 1975 5 := by decide +kernel
private theorem sub_1980 : window 1980 5 := by decide +kernel
private theorem sub_1985 : window 1985 5 := by decide +kernel
private theorem sub_1990 : window 1990 5 := by decide +kernel
private theorem sub_1995 : window 1995 5 := by decide +kernel

theorem sweep_7 : window 1750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_1750 (window.add sub_1755 sub_1760))
    (window.add sub_1765 (window.add sub_1770 sub_1775)))
    (window.add (window.add sub_1780 (window.add sub_1785 sub_1790))
    (window.add sub_1795 (window.add sub_1800 sub_1805))))
    (window.add (window.add (window.add sub_1810 (window.add sub_1815 sub_1820))
    (window.add sub_1825 (window.add sub_1830 sub_1835)))
    (window.add (window.add sub_1840 (window.add sub_1845 sub_1850))
    (window.add (window.add sub_1855 sub_1860)
    (window.add sub_1865 sub_1870)))))
    (window.add (window.add (window.add (window.add sub_1875 (window.add sub_1880 sub_1885))
    (window.add sub_1890 (window.add sub_1895 sub_1900)))
    (window.add (window.add sub_1905 (window.add sub_1910 sub_1915))
    (window.add sub_1920 (window.add sub_1925 sub_1930))))
    (window.add (window.add (window.add sub_1935 (window.add sub_1940 sub_1945))
    (window.add sub_1950 (window.add sub_1955 sub_1960)))
    (window.add (window.add sub_1965 (window.add sub_1970 sub_1975))
    (window.add (window.add sub_1980 sub_1985)
    (window.add sub_1990 sub_1995))))))

end A211384AP19
#print axioms A211384AP19.sweep_7
