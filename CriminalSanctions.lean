import CriminalSanctions.Basic
import CriminalSanctions.Generated

open CriminalSanctions.Generated

/-
`lake build` elaborates every theorem.
These commands record the axioms of one theorem of each kind.
`tools/verify.py` prints the axioms of every theorem.
-/

#print axioms imprisonment_ranges_ordered
#print axioms imprisonment_fixed_equal
#print axioms imprisonment_maxima_wf
#print axioms imprisonment_minima_wf
#print axioms fine_ranges_ordered
#print axioms fine_fixed_equal
#print axioms fine_maxima_wf
#print axioms fine_minima_wf
#print axioms rates_wf
#print axioms lives_wf
#print axioms imprisonment_range_count
#print axioms life_count
