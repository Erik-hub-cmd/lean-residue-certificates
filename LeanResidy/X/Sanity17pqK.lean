import LeanResidy.X.Case17pqK
import Mathlib.Analysis.Complex.Basic

/-!
# Rimlighet för post 17 på hela lokus (`C17pqK`), 2026-11-29

Skrivet av samma session som genererade data (ej oberoende granskat).

1. **`hD` gäller på hela det fysikaliska området.** Nämnarlistan `Dl` består av tolv äkta faktorer
   (`p`, `p² + 1`, `q`, `q ∓ 1`, `q² + 1`, `p ∓ q`, `pq ∓ 1`, `p ∓ 1`) och kontrollpunktsfaktorer
   `k + e·m` med heltal `k, e`, `|k| ≠ |e|`, `k, e ≠ 0` och `m ∈ {p, q}` (från `z − ζ` i
   `z = 2, 3, …`). `hD_unit`: för `|p| = |q| = 1` med `p, q ≠ ±1`, `p², q² ≠ −1`, `p ≠ ±q`,
   `pq ≠ ±1` är ingen faktor noll. För `p = e^{iβ}`, `q = e^{iγ}` med `0 < β < γ < π/2` (triangeln
   `0 < cos γ < cos β < 1` i artikeln) gäller alla dessa villkor.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace LeanResidy.X
namespace C17pqK
open Complex LeanResidy.Comp

deriving instance DecidableEq for I4

/-- `k + e · m` med heltal `k, e ≠ 0`, `|k| ≠ |e|`, och `m = aⁱbʲ`, `(i, j) ∈ mons` (bara heltalskoefficienter) -/
def isArt2 (mons : List (ℕ × ℕ)) : GP → Bool
  | [((0, 0), c), ((i, j), e)] =>
      c.b == 0 && c.c == 0 && c.d == 0 && e.b == 0 && e.c == 0 && e.d == 0 &&
        c.a != 0 && e.a != 0 && c.a.natAbs != e.a.natAbs && decide ((i, j) ∈ mons)
  | _ => false

theorem art2_ne (mons : List (ℕ × ℕ)) (a b r s : ℂ)
    (hm : ∀ p ∈ mons, normSq (a ^ p.1 * b ^ p.2) = 1) (P : GP) (h : isArt2 mons P = true) :
    gval a b r s P ≠ 0 := by
  match P, h with
  | [((0, 0), c), ((i, j), e)], h =>
    simp only [isArt2, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcc⟩, hcd⟩, heb⟩, hec⟩, hed⟩, _⟩, _⟩, hk⟩, hij⟩ := h
    have hmon : normSq (a ^ i * b ^ j) = 1 := hm (i, j) hij
    intro h0
    simp only [gval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero,
      mul_one] at h0
    have hc : I4.val r s c = (c.a : ℂ) := by simp [I4.val, hcb, hcc, hcd]
    have he : I4.val r s e = (e.a : ℂ) := by simp [I4.val, heb, hec, hed]
    rw [hc, he] at h0
    have e1 : (c.a : ℂ) = -((e.a : ℂ) * (a ^ i * b ^ j)) := by linear_combination h0
    have e2 : normSq (c.a : ℂ) = normSq (e.a : ℂ) := by
      rw [e1, Complex.normSq_neg, map_mul, hmon, mul_one]
    rw [normSq_intCast, normSq_intCast] at e2
    have e3 : ((c.a * c.a : ℤ) : ℝ) = ((e.a * e.a : ℤ) : ℝ) := by push_cast; exact e2
    have e4 : c.a * c.a = e.a * e.a := by exact_mod_cast e3
    apply hk
    have := Int.natAbs_mul_self' c.a
    have := Int.natAbs_mul_self' e.a
    have h5 : (c.a.natAbs : ℤ) * c.a.natAbs = (e.a.natAbs : ℤ) * e.a.natAbs := by omega
    have h6 : c.a.natAbs * c.a.natAbs = e.a.natAbs * e.a.natAbs := by exact_mod_cast h5
    exact Nat.mul_self_inj.mp h6

/-- de tolv äkta faktorerna i `Dl` -/
def gen17 : List GP :=
  [[((1, 0), ⟨1, 0, 0, 0⟩)],
   [((0, 0), ⟨1, 0, 0, 0⟩), ((2, 0), ⟨1, 0, 0, 0⟩)],
   [((0, 1), ⟨1, 0, 0, 0⟩)],
   [((0, 0), ⟨-1, 0, 0, 0⟩), ((0, 1), ⟨1, 0, 0, 0⟩)],
   [((0, 0), ⟨1, 0, 0, 0⟩), ((0, 1), ⟨1, 0, 0, 0⟩)],
   [((0, 0), ⟨1, 0, 0, 0⟩), ((0, 2), ⟨1, 0, 0, 0⟩)],
   [((0, 1), ⟨-1, 0, 0, 0⟩), ((1, 0), ⟨1, 0, 0, 0⟩)],
   [((0, 1), ⟨1, 0, 0, 0⟩), ((1, 0), ⟨1, 0, 0, 0⟩)],
   [((0, 0), ⟨-1, 0, 0, 0⟩), ((1, 1), ⟨1, 0, 0, 0⟩)],
   [((0, 0), ⟨1, 0, 0, 0⟩), ((1, 1), ⟨1, 0, 0, 0⟩)],
   [((0, 0), ⟨-1, 0, 0, 0⟩), ((1, 0), ⟨1, 0, 0, 0⟩)],
   [((0, 0), ⟨1, 0, 0, 0⟩), ((1, 0), ⟨1, 0, 0, 0⟩)]]

/-- varje faktor i `Dl` är en kontrollpunktsfaktor eller en av de tolv äkta -/
theorem dl_shape :
    Dl.all (fun d => isArt2 [(1, 0), (0, 1)] d.P || decide (d.P ∈ gen17)) = true := by
  decide +kernel

/-- **`hD` på enhetscirkeln.** -/
theorem hD_unit (a b r s : ℂ) (ha : normSq a = 1) (hb : normSq b = 1)
    (h1 : a ≠ 1) (h2 : a ≠ -1) (h3 : b ≠ 1) (h4 : b ≠ -1) (h5 : a ^ 2 ≠ -1) (h6 : b ^ 2 ≠ -1)
    (h7 : a ≠ b) (h8 : a ≠ -b) (h9 : a * b ≠ 1) (h10 : a * b ≠ -1) :
    ∀ d ∈ Dl, PK.val a b r s d ≠ 0 := by
  have hm : ∀ p ∈ [((1 : ℕ), (0 : ℕ)), (0, 1)], normSq (a ^ p.1 * b ^ p.2) = 1 := by
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> simp [ha, hb]
  intro d hd
  have hc := List.all_eq_true.mp dl_shape d hd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  show gval a b r s d.P / (d.den : ℂ) ≠ 0
  refine div_ne_zero ?_ (PK.den_ne d)
  rcases hc with hc | hc
  · exact art2_ne _ a b r s hm d.P hc
  · simp only [gen17, List.mem_cons, List.mem_nil_iff, or_false] at hc
    intro h0
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> rw [hc] at h0 <;>
      simp only [gval, I4.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0 <;>
      push_cast at h0
    · have : a = 0 := by linear_combination h0
      rw [this] at ha; simp at ha
    · exact h5 (by linear_combination h0)
    · have : b = 0 := by linear_combination h0
      rw [this] at hb; simp at hb
    · exact h3 (by linear_combination h0)
    · exact h4 (by linear_combination h0)
    · exact h6 (by linear_combination h0)
    · exact h7 (by linear_combination h0)
    · exact h8 (by linear_combination h0)
    · exact h9 (by linear_combination h0)
    · exact h10 (by linear_combination h0)
    · exact h1 (by linear_combination h0)
    · exact h2 (by linear_combination h0)

end C17pqK
end LeanResidy.X
