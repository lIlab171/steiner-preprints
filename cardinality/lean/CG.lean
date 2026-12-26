import CG.Bottleneck
import CG.Checks
import CG.Maximum
import CG.PathGram
import CG.Strict
import CG.StrictDelete

/-! The sharp Euclidean Steiner ratio over all finite dimensions. -/
namespace CG

/-- The greatest lower bound of the Steiner ratios in all dimensions. -/
theorem exact : Exact := exact_of_bounds lower sharp

end CG
