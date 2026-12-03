import LeanResidy.X.Case38pqK

/-!
# `D ≢ 0` i en punkt och nämnaren `≢ 0` för post 38 (`C38pqK`): kopia av `SanityD17pqK.lean` (granskningssessionens fil, 2026-11-29)

Mallen skrevs av granskningssessionen för C17pqK; den här kopian (bara namnbyten) av sessionen som skrev C38pqK. Gäller [check]-punkten i
`STATEMENTS_nya.md` §4: satserna `adjugate`, `curve`, `partial_fractions` vore tomma om `data.D` vore
nollelementet. Här visas att `D(x₁, x₂)` är ≠ 0 i `x = (2, 3)` för parametrarna `a = 2/7`, `b = 3/11`
(samma punkt som `hD_satisfiable`), i varje kropp av karakteristik 0 och för varje val av `r, s`.

Metod: alla koefficienter i `data.D` och i `Dl` har heltalskoefficienter utan `r, s`-delar
(`ratOnly`, kontrollerat av kärnan), så deras värde i rationella `a, b` är ett rationellt tal som
kärnan räknar ut direkt ur spökpolynomets literal (`kv`); ingen produkt i modellen behövs.
-/

set_option maxRecDepth 100000
set_option Elab.async false

namespace LeanResidy.X
namespace C38pqK
open LeanResidy.Comp

/-- polynomet har bara rationella koefficienter (`⟨c, 0, 0, 0⟩`) -/
def ratOnly (P : GP) : Bool := P.all fun t => t.2.b == 0 && t.2.c == 0 && t.2.d == 0

/-- värdet i rationella `a, b` -/
def rv (a b : ℚ) (P : GP) : ℚ := (P.map fun t => (t.2.a : ℚ) * a ^ t.1.1 * b ^ t.1.2).sum

def pkv (a b : ℚ) (x : PKf) : ℚ := rv a b x.P / x.den

def dq (a b : ℚ) : List PKf → List ℕ → ℚ
  | q :: ps, n :: ks => pkv a b q ^ n * dq a b ps ks
  | _, _ => 1

def kv (a b : ℚ) (x : K) : ℚ := pkv a b x.num / dq a b Dl x.k

/-- `D(2, 3)` i `a = 2/7`, `b = 3/11`, räknat i `ℚ` -/
def DQ : ℚ := (data.D.map fun t => kv (2 / 7) (3 / 11) t.2 * (2 : ℚ) ^ t.1.1 * (3 : ℚ) ^ t.1.2).sum

theorem D_ratOnly : data.D.all (fun t => ratOnly t.2.num.P) = true := by decide +kernel
theorem Dl_ratOnly : Dl.all (fun d => ratOnly d.P) = true := by decide +kernel
theorem DQ_ne : DQ ≠ 0 := by decide +kernel

variable {F : Type} [Field F] [CharZero F]

theorem castpow (q : ℚ) (n : ℕ) : (((q ^ n : ℚ)) : F) = (q : F) ^ n := by
  simpa using map_pow (Rat.castHom F) q n

theorem gval_rv (a b : ℚ) (r s : F) (P : GP) (h : ratOnly P = true) :
    gval (a : F) (b : F) r s P = ((rv a b P : ℚ) : F) := by
  induction P with
  | nil => simp [gval, rv]
  | cons t P ih =>
    simp only [ratOnly, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hb, hc⟩, hd⟩, hP⟩ := h
    have ih' := ih (by simpa [ratOnly] using hP)
    simp only [gval, rv, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    simp [I4.val, hb, hc, hd, castpow]

theorem pk_rv (a b : ℚ) (r s : F) (x : PKf) (h : ratOnly x.P = true) :
    PK.val (a : F) (b : F) r s x = ((pkv a b x : ℚ) : F) := by
  simp only [PK.val, pkv, gval_rv a b r s _ h]; push_cast; rfl

theorem dvalG_dq (a b : ℚ) (r s : F) (ps : List PKf) (hps : ∀ d ∈ ps, ratOnly d.P = true)
    (ks : List ℕ) : FrG.dvalG (PK.val (a : F) (b : F) r s) ps ks = ((dq a b ps ks : ℚ) : F) := by
  induction ps generalizing ks with
  | nil => cases ks <;> simp [FrG.dvalG, dq]
  | cons q ps ih =>
    cases ks with
    | nil => simp [FrG.dvalG, dq]
    | cons n ks =>
      simp only [FrG.dvalG, dq]
      rw [pk_rv a b r s q (hps q (by simp)), ih (fun d hd => hps d (by simp [hd]))]
      simp [castpow, Rat.cast_mul]

theorem vK_kv (a b : ℚ) (r s : F) (x : K) (h : ratOnly x.num.P = true) :
    vK (a : F) (b : F) r s x = ((kv a b x : ℚ) : F) := by
  have hDl : ∀ d ∈ Dl, ratOnly d.P = true := fun d hd => List.all_eq_true.mp Dl_ratOnly d hd
  simp only [vK, FrG.val, kv]
  rw [pk_rv a b r s _ h, dvalG_dq a b r s Dl hDl]
  push_cast; rfl

/-- **`D ≢ 0`.** `D(2, 3) ≠ 0` i `a = 2/7`, `b = 3/11`, för alla `r, s`. -/
theorem D_ne_zero_23 (r s : F) :
    levalK (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) data.D (2 : F) 3 ≠ 0 := by
  have hall := List.all_eq_true.mp D_ratOnly
  have key : levalK (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) data.D (2 : F) 3 =
      ((DQ : ℚ) : F) := by
    unfold DQ levalK
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp]
    rw [vK_kv _ _ r s t.2 (hall t ht)]
    push_cast; rfl
  rw [key]; exact_mod_cast DQ_ne

/-! ## Nämnaren `v₂∂_{v₂}D^T(v(z))` är inte identiskt noll (i `z = 2`)

Motsvarar `eul_ne_zero_at_2` i punktfallen. Utan den vore `partial_fractions` sann men säger inget
om integranden `ρ_kl`. -/

def xparQ (qs : List ℚ) (es : List ℤ) (z : ℚ) : ℚ := (List.zipWith (fun q e => (z - q) ^ e) qs es).prod

def EQ : ℚ :=
  let qs := data.pts.map (kv (2 / 7) (3 / 11))
  let y1 := xparQ qs data.ev1 2
  let y2 := xparQ qs data.ev2 2
  (data.DT.map fun t => ((t.1.2 : ℚ) * kv (2 / 7) (3 / 11) t.2) * y1 ^ t.1.1 * y2 ^ t.1.2).sum

theorem pts_ratOnly : data.pts.all (fun x => ratOnly x.num.P) = true := by decide +kernel
theorem DT_ratOnly : data.DT.all (fun t => ratOnly t.2.num.P) = true := by decide +kernel
theorem EQ_ne : EQ ≠ 0 := by decide +kernel

theorem xpar_cast (qs : List ℚ) (es : List ℤ) (z : ℚ) :
    xpar (qs.map fun q => ((q : ℚ) : F)) es ((z : ℚ) : F) = ((xparQ qs es z : ℚ) : F) := by
  induction qs generalizing es with
  | nil => simp [xpar, xparQ]
  | cons q qs ih =>
    cases es with
    | nil => simp [xpar, xparQ]
    | cons e es =>
      have := ih es
      simp only [xpar, xparQ, List.map_cons, List.zipWith_cons_cons, List.prod_cons] at this ⊢
      rw [this]; push_cast; rfl

theorem eul_ne_zero_at_2 (r s : F) (hr : r ^ 2 = ((-1 : ℤ) : F)) (hs : s ^ 2 = ((-6 : ℤ) : F)) :
    levalK (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) (eulK data.DT)
      (xpar (qv (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) data) data.ev1 ((2 : ℚ) : F))
      (xpar (qv (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) data) data.ev2 ((2 : ℚ) : F)) ≠ 0 := by
  have S := sound (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s hr hs (hD_satisfiable r s hr hs)
  have hq : qv (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) data =
      (data.pts.map (kv (2 / 7) (3 / 11))).map fun q => ((q : ℚ) : F) := by
    simp only [qv, List.map_map]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp]
    exact vK_kv _ _ r s x (List.all_eq_true.mp pts_ratOnly x hx)
  rw [hq, xpar_cast, xpar_cast]
  have hall := List.all_eq_true.mp DT_ratOnly
  have key : levalK (vK (((2 / 7 : ℚ)) : F) (((3 / 11 : ℚ)) : F) r s) (eulK data.DT)
      ((xparQ (data.pts.map (kv (2 / 7) (3 / 11))) data.ev1 2 : ℚ) : F)
      ((xparQ (data.pts.map (kv (2 / 7) (3 / 11))) data.ev2 2 : ℚ) : F) = ((EQ : ℚ) : F) := by
    unfold EQ levalK eulK
    simp only [List.map_map]
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp]
    rw [S.mul, S.ofQ, vK_kv _ _ r s t.2 (hall t ht)]
    push_cast; rfl
  rw [key]; exact_mod_cast EQ_ne

end C38pqK
end LeanResidy.X
