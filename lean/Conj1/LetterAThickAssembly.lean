import Conj1.LetterAThickFromLeaves
import Conj1.LetterATraceLeafAssembly

/-! General repeated-support thick assembly. The only remaining construction
hypothesis is the explicit planar forest attachment principle. -/
noncomputable section
namespace Conj1.LetterA

theorem thick_of_attachment (hF : Forest.AttachmentPrinciple) : ThickStatement := by
  intro V _ G χ s hχ
  obtain ⟨D⟩ := exists_terminalData G χ s
  obtain ⟨F⟩ := exists_xStage hF D
  obtain ⟨H⟩ := exists_yStage hF F
  obtain ⟨K⟩ := exists_zStage hF H
  exact thick_of_leafSystem K.zeroRepresentation hχ K.leafSystem

#print axioms thick_of_attachment
end Conj1.LetterA
end
