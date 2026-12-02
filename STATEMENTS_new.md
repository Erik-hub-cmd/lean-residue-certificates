# New k-uniform cases: what is proved, verbatim, with a plain reading

Supplement to `STATEMENTS.md` (same conventions, same Lean 4.37.0-rc1 + Mathlib `81cb93d`). Written 2026-11-29 by the
session that generated the data. The fifteen point cases and `X.C17pqK` were internally reviewed by another
session the same day (holds); the post 38 family (§0 item 3, §3.3, `X.C38pqK`) was internally
reviewed the same evening (holds; that review rebuilt the sanity theorems, all 49 adjugate modules and a random sample of the other kernel modules, and the CI of this repository rebuilds everything from scratch). These internal reviews were done by AI sessions, not by people; nothing here has been reviewed by a human. Every Lean block below is copied verbatim from the
sources; `scripts/check_statements_new.py` checks this, and also checks that each quoted statement *ends* where
the source declaration's statement ends (so nothing can be appended to a quoted theorem unnoticed).

Reference: **[E4]** Erik Ersson, *Exact resistances on a three-uniform tiling along a two-parameter family of rational
spectral curves* (preprint in preparation, 2026; labels below refer to its LaTeX source): Lemma `lem:param`, Lemma
`lem:poles`, Section `sec:tables` and Theorem `thm:four`.

Questions for a reviewer are marked **[check]**.

## 0. What is covered

[E4] treats the three-uniform tiling `[3².6²; 3.6.3.6; 6³]` (post 17 of `uniform3.json`) on its genus-zero locus,
and one point of the four-uniform tiling of `thm:four` (post 38). Exactly as in `STATEMENTS.md`, Lean re-proves
the three exact algebraic facts of the residue method: (A) `M·adj = D·I`, (B) `D(x(z)) ≡ 0`, (C) for every entry
`(k, l)` the integrand `ρ_kl` equals an explicit sum of principal parts at the punctures. New here:

1. **Fifteen rational points** (`LeanResidy/Case<case>.lean`, the framework of `STATEMENTS.md` unchanged):
   post 17 at all fourteen points of Table `tab:points` of [E4] (`k_b`, `k_c`, `g_0 … g_8`, `g_11 … g_13`) and
   post 38 at `(a₀, …, a₄) = (8, 2, 2, 1, 12)`. These are the points where [E4] states exact tables.
2. **The whole family for post 17** (`LeanResidy/X/Case17pqK.lean`, Kronecker-packed model of `kron/`): (A), (B)
   and (C) with the conductances `eq:scaled` of [E4] as rational functions of two indeterminates `p, q`
   (`u = (p + 1/p)/2 = cos β`, `v = (q + 1/q)/2 = cos γ`), for **every** `p, q` in a field of characteristic 0
   containing `√−1` and `√−6` (e.g. `ℂ`; the roots `r, s` do not occur in the data) avoiding finitely many explicit factors, in particular for every `p = e^{iβ}`, `q = e^{iγ}` with
   `0 < β < γ < π/2` (Lemma `hD_unit`). This is the identity of Lemma `lem:param` (`P(x(z)) ≡ 0` in
   `ℚ(p, q, z)`) and the first sentence of the proof of Lemma `lem:poles` (no finite poles of any entry besides
   the ten punctures and `0`, with explicit principal parts), on the whole locus.
3. **The whole family for post 38** (`LeanResidy/X/Case38pqK.lean`, added 2026-11-29 afternoon): the same (A), (B),
   (C) for the four-uniform tiling of Theorem `thm:four`, on its whole genus-zero locus, with
   `(a₁, a₃, a₄, a₂) = eq:scaled` and `a₀ = a₁a₄(a₁T + a₃a₄)/(2a₃(a₁T + a₄S))`, `S = a₂ + a₃`, `T = 2S + a₄`,
   all 49 entries; plus `D_ne_zero` (`D(1, −1) ≠ 0` for every admissible `p, q`). This is the symbolic verification
   of Lemmas `lem:param` and `lem:poles` for post 38 that an earlier draft of [E4] named as the missing step for Conjecture `conj:four` (now Theorem `thm:four-edges`, see §6).

Not formalised (as before): birationality, the cycle `Γ` and the datum `Λ_ζ` (interval arithmetic), Lemmas
`lem:torus`, `lem:hess`, `lem:const`, `lem:anal`, `lem:galoisdata`, the integrability argument for the poles at
`0` and `∞`, the integration and the independence arguments.

## 1. The cases

| namespace | tiling | conductances | `K = ℚ(r, s)` | `V` | entries |
|---|---|---|---|---|---|
| `Ck17b` | post 17 | `(a, b, c, d) = (2, 1, 12, 2)` (`k_b`) | `r² = −1, s² = −6` | 5 | 25 |
| `Ck17c` | post 17 | `(3, 1, 9, 8)` (`k_c`) | `r² = −10, s² = −5` | 5 | 25 |
| `Cg17_0 … Cg17_8, Cg17_11 … Cg17_13` | post 17 | the points `g_j` of Table `tab:points` | `KA`, `KB` in each data file | 5 | 25 |
| `Cu38` | post 38 | `(a₀, …, a₄) = (8, 2, 2, 1, 12)` | `r² = −1, s² = −6` | 7 | 49 |
| `X.C17pqK` | post 17 | `eq:scaled`, symbolic in `a = p`, `b = q` | `ℚ(p, q)` (`r² = −1, s² = −6` unused) | 5 | 25 |
| `X.C38pqK` | post 38 | `thm:four` locus (above), symbolic in `a = p`, `b = q` | `ℚ(p, q)` (`r² = −1, s² = −6` unused) | 7 | 49 |

The edge list `E` is the cell of Table `tab:cell` (post 17) resp. `tab:cell4` (post 38) of [E4]. In the fifteen
point cases the punctures are `±1, ±e^{±iβ}, ±e^{±iγ}` with `cos β, cos γ` from Table `tab:points`, written in
`K = ℚ(√(u² − 1), √(v² − 1))` up to rational square factors (`KA`, `KB` in each data file).

## 2. Definitions

The fifteen point cases use exactly the definitions quoted in `STATEMENTS.md` §2 (`leval`, `lapMat`, `edgeC`,
`lmat`, `xpar`, `dlogv`, `trL`, `eul`, `pfval`, `Z4`, and per case `DT`, `pfin`, `pinf`, `iz`, `qv`). They are
not repeated here; the files are unchanged.

For `X.C17pqK` the generic versions are used, with an interpretation `vK : K → F` of the coefficient model:
```lean
abbrev LPK (K : Type) := List ((ℤ × ℤ) × K)
abbrev EdgeK (K : Type) := ℕ × ℕ × ℤ × ℤ × K
def levalK (vK : K → F) (L : LPK K) (x1 x2 : F) : F :=
  (L.map fun t => vK t.2 * x1 ^ t.1.1 * x2 ^ t.1.2).sum
def edgeCK (vK : K → F) (x1 x2 : F) (i j : ℕ) (e : EdgeK K) : F :=
  let a := e.1; let b := e.2.1; let n1 := e.2.2.1; let n2 := e.2.2.2.1; let w : F := vK e.2.2.2.2
  (if i = a ∧ j = a then w else 0) + (if i = b ∧ j = b then w else 0)
    - (if i = a ∧ j = b then w * (x1 ^ n1 * x2 ^ n2) else 0)
    - (if i = b ∧ j = a then w * (x1 ^ n1 * x2 ^ n2)⁻¹ else 0)
def lapMatK (vK : K → F) (V : ℕ) (E : List (EdgeK K)) (x1 x2 : F) : Matrix (Fin V) (Fin V) F :=
  fun i j => (E.map (edgeCK vK x1 x2 i j)).sum
def lmatK (vK : K → F) (V : ℕ) (A : ℕ → ℕ → LPK K) (x1 x2 : F) : Matrix (Fin V) (Fin V) F :=
  fun i j => levalK vK (A i j) x1 x2
def eulK (L : LPK K) : LPK K := L.map fun t => (t.1, Comp.mul (Comp.ofQ (t.1.2 : ℚ)) t.2)
def qv (vK : K → F) (c : Case K) : List F := c.pts.map vK
```
These are `leval`, `edgeC`, `lapMat`, `lmat`, `eul`, `qv` of `STATEMENTS.md` with the coefficients interpreted by
`vK`. **[check]** `eulK` multiplies the coefficient of `v₁^a v₂^b` by `b` (the operator `v₂ ∂/∂v₂`); `Comp.mul` and
`Comp.ofQ` are the model's multiplication and embedding of `ℚ`, which the soundness theorem `sound` below
interprets as multiplication in `F`.

The interpretation of a coefficient:
```lean
def gval (a b r s : F) (P : GP) : F := (P.map fun t => I4.val r s t.2 * a ^ t.1.1 * b ^ t.1.2).sum
def val (a b r s : F) (x : PK A B Kb S) : F := gval a b r s x.P / x.den
def val (v : C → F) (x : FrG C dl) : F := v x.num / dvalG v dl x.k
def vK : K → F := FrG.val (PK.val a b r s)
```
A coefficient is `P(a, b)/den / ∏ⱼ Dlⱼ(a, b)^{kⱼ}`, where `P` is a polynomial with integer coefficients (`I4.val`
reads them in `ℤ[r, s]`; here all of them have the form `⟨c, 0, 0, 0⟩`, so `r, s` do not enter), `den` a positive
integer and `Dl` the fixed list of denominator factors in `Data17pqK.lean`. `a` plays the role of `p` and `b` of
`q`. The ghost polynomial `x.P` is never computed by the kernel; the Kronecker lemma (`kron/README_kron.md`,
independently reviewed 2026-11-25) makes the kernel's integer computations sound for it.

## 3. The main theorems

### 3.1 Fifteen points (identical statements in all fifteen namespaces)

```lean
theorem adjugate (x1 x2 : F) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) :
    lapMat V E x1 x2 * lmat V A x1 x2 = leval D x1 x2 • (1 : Matrix (Fin V) (Fin V) F)
theorem curve (z : F) (hz : ∀ q ∈ qv r s, z ≠ q) :
    leval D (xpar (qv r s) ex1 z) (xpar (qv r s) ex2 z) = 0
theorem partial_fractions (k l : Fin V) (z : F) (hz : ∀ q ∈ qv r s, z ≠ q) :
    leval (A k l) (xpar (qv r s) ex1 z) (xpar (qv r s) ex2 z) * dlogv (qv r s) ev1 z =
      leval (eul DT) (xpar (qv r s) ev1 z) (xpar (qv r s) ev2 z) *
        pfval (qv r s) ((pfin k l).map fun t => (t.1, t.2.1, Z4.val r s t.2.2))
          ((pinf k l).map fun t => (t.1, Z4.val r s t.2)) z
```
Readings as in `STATEMENTS.md` §3. `hr : r ^ 2 = KA`, `hs : s ^ 2 = KB` are section variables; `r, s` are
arbitrary roots, so the theorems hold for all four embeddings of `K` simultaneously — for the parametrisation and
for its conjugates under `σ_p` (`r ↦ −r`), `σ_q` (`s ↦ −s`) and complex conjugation, as used in Section `sec:all`
of [E4] and in the Galois step of Section `sec:tables`.

### 3.2 The whole family of post 17 (`LeanResidy.X.C17pqK`)

Section variables: `(a b r s : F)`, `hr : r ^ 2 = ((-1 : ℤ) : F)`, `hs : s ^ 2 = ((-6 : ℤ) : F)` and
```lean
  (hD : ∀ d ∈ Dl, PK.val a b r s d ≠ 0)
```
```lean
theorem adjugate (x1 x2 : F) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) :
    lapMatK (vK a b r s) data.V data.E x1 x2 * lmatK (vK a b r s) data.V data.A x1 x2 =
      levalK (vK a b r s) data.D x1 x2 • (1 : Matrix (Fin data.V) (Fin data.V) F)
theorem curve (z : F) (hz : ∀ q ∈ qv (vK a b r s) data, z ≠ q) :
    levalK (vK a b r s) data.D (xpar (qv (vK a b r s) data) data.ex1 z)
      (xpar (qv (vK a b r s) data) data.ex2 z) = 0
theorem partial_fractions (k l : Fin data.V) (z : F) (hz : ∀ q ∈ qv (vK a b r s) data, z ≠ q) :
    levalK (vK a b r s) (data.A k l) (xpar (qv (vK a b r s) data) data.ex1 z)
        (xpar (qv (vK a b r s) data) data.ex2 z) * dlogv (qv (vK a b r s) data) data.ev1 z =
      levalK (vK a b r s) (eulK data.DT) (xpar (qv (vK a b r s) data) data.ev1 z)
          (xpar (qv (vK a b r s) data) data.ev2 z) *
        pfval (qv (vK a b r s) data) ((data.pfin k l).map fun t' => (t'.1, t'.2.1, vK a b r s t'.2.2))
          ((data.pinf k l).map fun t' => (t'.1, vK a b r s t'.2)) z
```
**Reading.** For every field `F` of characteristic 0 containing `r, s` with `r² = −1`, `s² = −6` (e.g. `F = ℂ`; `r, s` do not occur in the data) and every `p = a`, `q = b ∈ F` at which no factor of `Dl` vanishes:
(A) the Laplacian of post 17 with the conductances `eq:scaled` (as elements of `ℚ(p, q)`) satisfies `M·A = D·I`;
(B) `D(x(z)) = 0` for the parametrisation `eq:param` of [E4] with punctures `−1, 1, −p, p, −1/p, 1/p, −1/q, 1/q, q,
−q` (and `0` last, which is not a puncture of `x`); (C) for all 25 entries, `A_kl(x(z))·v₁'/v₁ =
(v₂∂_{v₂}D^T)(v(z))·PF_kl(z)` with explicit principal parts `PF_kl ∈ ℚ(p, q)[(z − ζ)⁻¹]`. In the data all
principal parts are simple poles and there is no polynomial part (`PFinfL` is a list of empty lists).

```lean
theorem hD_satisfiable (hr : r ^ 2 = ((-1 : ℤ) : F)) (hs : s ^ 2 = ((-6 : ℤ) : F)) :
    ∀ d ∈ Dl, PK.val (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s d ≠ 0
theorem hD_unit (a b r s : ℂ) (ha : normSq a = 1) (hb : normSq b = 1)
    (h1 : a ≠ 1) (h2 : a ≠ -1) (h3 : b ≠ 1) (h4 : b ≠ -1) (h5 : a ^ 2 ≠ -1) (h6 : b ^ 2 ≠ -1)
    (h7 : a ≠ b) (h8 : a ≠ -b) (h9 : a * b ≠ 1) (h10 : a * b ≠ -1) :
    ∀ d ∈ Dl, PK.val a b r s d ≠ 0
```
The hypothesis `hD` can be met, and it holds on the whole physical domain: for `p = e^{iβ}`, `q = e^{iγ}` with
`0 < β < γ < π/2` we have `|p| = |q| = 1`, `p, q ≠ ±1`, `p², q² ≠ −1`, `p ≠ ±q` and `pq = e^{i(β+γ)} ≠ ±1`.
**[check]** This last step (from the triangle to the hypotheses of `hD_unit`) is elementary and not in Lean.
`Dl` consists of twelve genuine factors (`p`, `p² + 1`, `q`, `q ∓ 1`, `q² + 1`, `p ∓ q`, `pq ∓ 1`, `p ∓ 1`;
`dl_shape`) and of factors `k + e·m`, `m ∈ {p, q}`, `|k| ≠ |e|`, which come only from the check points
`z = 2, …, 23` of the point method.

### 3.3 The whole family of post 38 (`LeanResidy.X.C38pqK`)

Same section variables and the same hypothesis `hD` (with the list `Dl` of `Data38pqK.lean`). The three main
theorems `adjugate`, `curve`, `partial_fractions` have **word for word the statements of §3.2**, now in namespace
`LeanResidy.X.C38pqK` (file `LeanResidy/X/Case38pqK.lean`), with `data.V = 7`. Reading as in §3.2, for the
conductances of the locus of `thm:four` (`a₀` from the locus formula, `(a₁, a₃, a₄, a₂) = eq:scaled`), the cell
of Table `tab:cell4`, the punctures `−1, 1, −p, p, −1/p, 1/p, −1/q, 1/q, q, −q` (and `0` last), tracks `(1,0)`
twice at `1` and at `p^{±1}`, `(1,−1)` at `q`, `(1,1)` at `q⁻¹`, and `T = [[0,1],[−1,0]]` (`v₁ = x₂`, `v₂ = 1/x₁`).
Principal parts have order ≤ 2; `PFinfL` is empty. The kernel computations are split over 273 modules
`LeanResidy/X/C38/*.lean` (one adjugate entry, one curve point or one row of one check point per module) because a
single file needs more than 15 GB; `Case38pqK.lean` only assembles them.

```lean
theorem hD_satisfiable (hr : r ^ 2 = ((-1 : ℤ) : F)) (hs : s ^ 2 = ((-6 : ℤ) : F)) :
    ∀ d ∈ Dl, PK.val (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s d ≠ 0
```
`hD_unit` has the statement of §3.2 (namespace `C38pqK`). `Dl` consists of eleven genuine factors (`p`, `p² + 1`,
`q`, `q ∓ 1`, `q² + 1`, `p ∓ q`, `pq ∓ 1`, `p − 1`; `dl_shape` checks them against the same twelve-element list as
for post 17) and check-point factors `k + e·m`.

```lean
def cD : K := ⟨Comp.mul (Comp.ofQ (-1 / 64)) (FrG.facC Dl [0, 0, 0, 0, 0, 4, 6, 4, 6, 4]),
  [10, 6, 2, 7, 3, 0, 0, 0, 0, 0]⟩
theorem D_ne_zero {F : Type} [Field F] [CharZero F] (a b r s : F)
    (hr : r ^ 2 = ((-1 : ℤ) : F)) (hs : s ^ 2 = ((-6 : ℤ) : F))
    (hD : ∀ d ∈ Dl, PK.val a b r s d ≠ 0) :
    levalK (vK a b r s) data.D 1 (-1) ≠ 0
```
**Reading.** Whenever `hD` holds (in particular on the whole triangle, by `hD_unit`), the Laurent polynomial `D` of
Theorems A–C is not zero: `D(1, −1) = −(q² + 1)⁴(p + q)⁴(pq + 1)⁴(p − q)⁶(pq − 1)⁶ / (64 q¹⁰(q − 1)⁶(q + 1)² p⁷(p² + 1)³)`
(the kernel checks `D(1, −1) = cD` in `K`, theorem `cD_ok`). So (B) and (C) are not vacuous. **[check]** That `D`
equals `det M` is again only checked numerically (Python check 2); Theorem A gives `M·A = D·I`.

## 4. Sanity theorems

The fifteen point cases have the sanity theorems of `STATEMENTS.md` §4 (`D_ne_zero`, `green`, `T_det`, `x_eq_vT`,
`curve_v`, `eul_ne_zero_at_2`, `integrand`, `pinf_nil`, `pfin_zero_simple`), generated from the reviewed template
(`Sanity488.lean`) with only the namespace changed. All 240 theorems of the fifteen cases (3 main + 13 sanity
each) depend only on `propext`, `Classical.choice`, `Quot.sound` (`AxiomsNya.lean`, log `axioms_nya.log`).

For `X.C17pqK`: `hD_satisfiable`, `hD_unit`, `dl_shape` (above). Its six theorems also depend only on the three
standard axioms (`AxiomsNyaK.lean`, log `axioms_nyaK.log`). The internal review of 2026-11-29 added
`LeanResidy/X/SanityD17pqK.lean`:
```lean
theorem D_ne_zero (r s : F) :
    levalK (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) data.D (2 : F) 3 ≠ 0
theorem eul_ne_zero_at_2 (r s : F) (hr : r ^ 2 = ((-1 : ℤ) : F)) (hs : s ^ 2 = ((-6 : ℤ) : F)) :
    levalK (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) (eulK data.DT)
      (xpar (qv (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) data) data.ev1 ((2 : ℚ) : F))
      (xpar (qv (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) data) data.ev2 ((2 : ℚ) : F)) ≠ 0
```
So `D` is not the zero element and the denominator `v₂∂D^T(v(z))` of Theorem C is not identically zero
(both shown at the parameter point `a = 2/7`, `b = 3/11`; for post 38, `D_ne_zero` below holds for every
admissible `(a, b)`).

For `X.C38pqK`: `hD_satisfiable`, `hD_unit`, `dl_shape`, `cD_ok`, `D_ne_zero`, and from
`LeanResidy/X/SanityD38pqK.lean` (a copy of `SanityD17pqK.lean` with only names changed) `D_ne_zero_23` (`D(2, 3) ≠ 0`
at `a = 2/7`, `b = 3/11`) and `eul_ne_zero_at_2` (same statement as above, namespace `C38pqK`). All ten theorems
of `AxiomsNya38.lean` depend only on the three standard axioms (log `axioms_nya38.log`).

## 5. What was checked outside Lean (2026-11-29, Python, reading the `.lean` files directly)

`scripts/check_data_nya.py` (point cases) and `scripts/check_data_17pqK.py` (family), written by the same session
but without using the generating code:
1. The edge list is the cell of Table `tab:cell` resp. `tab:cell4` of [E4], with the conductances of Table
   `tab:points` (resp. `(8, 2, 2, 1, 12)`) on the stated orbits; for the family, the conductances equal `eq:scaled`
   at four random `(β, γ)` in the triangle.
2. `D = det M(x)`, `A = adj M(x)` at random points (exactly in `ℚ` for the point cases, numerically for the family).
3. The punctures are `±1, ±e^{±iβ}, ±e^{±iγ}` (with `cos β`, `cos γ` from the table), on the unit circle and
   pairwise distinct; the last point is `0`; the track classes are those of [E4] (`(1,0)` at `1, p, p⁻¹`, `(1,1)`
   at `q⁻¹`, `(0,1)` at `−q`; for post 38 `(1,0)` twice at `1` and at `p^{±1}`, `(1,−1)` at `q`, `(1,1)` at `q⁻¹`).
4. At `k_b` (`p = (3 + 4i)/5`, `q = (1 + 2√−6)/5`) the family's conductances are `(2, 1, 12, 2)/30` and all 107
   principal-part coefficients equal 30 times those of `Ck17b`, which were produced by a different program
   (`run.py` in the number field, versus `gen17pq.py` in `ℚ(p, q)(z)`).
5. For post 38, `scripts/check_data_38pqK.py` does 1–3 for `Data38pqK.lean` (cell `tab:cell4`, the `thm:four`
   conductances at four random `(β, γ)`), and at `k_b` the conductances are `(8, 2, 2, 1, 12)/30` and all 187
   principal-part coefficients equal 30 times those of `Cu38` (after the permutation of the four `q`-punctures
   between the two files). 0 errors.

**[check]** As in `STATEMENTS.md`, that `E` is the quotient graph of the tiling is a check against the paper's
table, not a Lean proof.

## 6. Relation to [E4]

* Lemma `lem:param`, first sentence (`P(x(z)) ≡ 0` in `ℚ(p, q, z)`): `X.C17pqK.curve`.
* Lemma `lem:poles` (the partial-fraction identity for all 25 entries, symbolically): `X.C17pqK.partial_fractions`.
  The statement `Σ_ζ c_{ζ,1} = 0` for a pair is not formalised (it follows from the integrability argument).
* Section `sec:tables` (exact tables at the fourteen points) and Theorem `thm:four`(3): the algebraic input at each
  point is `C<case>.adjugate`, `.curve`, `.partial_fractions`. The certified data `Λ_ζ` and the Galois data are not
  formalised.
* Conjecture `conj:four` of an earlier draft is now proved: it is Theorem `thm:four-edges` of [E4]. Its
  algebraic input, the identities of Lemmas `lem:param` and `lem:poles` for post 38, is `X.C38pqK.curve` and
  `X.C38pqK.partial_fractions` (with `D_ne_zero`); the proof in [E4] also checks them in Python
  with separate code. **[check]** The remaining steps (birationality, Lemma `lem:torus`, local constancy and analytic
  continuation) and the symbolic edge values (12/12 edges) are not in Lean.
