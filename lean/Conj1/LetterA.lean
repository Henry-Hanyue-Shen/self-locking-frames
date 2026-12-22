import Conj1.LetterADistinct
import Conj1.LetterAThickAssembly
import Conj1.LetterAForestConstruction

/- -/

namespace Conj1.LetterA

theorem letterA_zero_thickness : ZeroThicknessStatement :=
  zero_of_attachment Forest.attachmentPrinciple

theorem letterA_thick : ThickStatement :=
  thick_of_attachment Forest.attachmentPrinciple

#print axioms letterA_zero_thickness
#print axioms letterA_thick
#print axioms letterA_zero_thickness_distinct
#print axioms letterA_thick_distinct
#print axioms letterA_zero_thickness_distinct_with_count
#print axioms letterA_thick_distinct_with_count

end Conj1.LetterA
