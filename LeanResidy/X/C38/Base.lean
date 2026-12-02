import LeanResidy.X.Data38pqK
import LeanResidy.X.KronSanity

namespace LeanResidy.X
namespace C38pqK
open LeanResidy.Comp

/-! Förkortningar för kontrollerna (samma som i kron/mkcase.py). -/
def CP (j : ℕ) : Bool := data.curveAt ((j : ℚ) + 2)
def OK (j : ℕ) : Bool := data.okAt ((j : ℚ) + 2)
def EA (j k l : ℕ) : Bool := data.entryAt ((j : ℚ) + 2) k l

end C38pqK
end LeanResidy.X
