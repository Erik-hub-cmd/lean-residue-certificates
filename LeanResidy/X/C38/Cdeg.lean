import LeanResidy.X.C38.Base

set_option Elab.async false

namespace LeanResidy.X
namespace C38pqK
open LeanResidy.Comp

theorem curveDeg_ok : data.curveDeg = true := by decide +kernel
theorem idx_ok : data.idxCheck = true := by decide +kernel
theorem deg_0 : data.degRow 0 = true := by decide +kernel
theorem deg_1 : data.degRow 1 = true := by decide +kernel
theorem deg_2 : data.degRow 2 = true := by decide +kernel
theorem deg_3 : data.degRow 3 = true := by decide +kernel
theorem deg_4 : data.degRow 4 = true := by decide +kernel
theorem deg_5 : data.degRow 5 = true := by decide +kernel
theorem deg_6 : data.degRow 6 = true := by decide +kernel

end C38pqK
end LeanResidy.X
