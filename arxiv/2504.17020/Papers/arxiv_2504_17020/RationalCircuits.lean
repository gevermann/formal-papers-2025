module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17020.CircuitBuilder
public import Mathlib.RingTheory.Localization.FractionRing
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Arithmetic Circuits and Strassen Division Elimination

This module formalizes arithmetic circuits over `ℚ(x₁, …, xₘ)` (`main.tex:206–224`), Strassen's
division-pushing reduction (`thm_push_divisions`), and Theorem 2 (`thm:no-div`, Strassen 1973,
`thm_no_div`) of `arXiv:2504.17020`, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `RatOp`, `ratSignature`, `ratInterpretation`, `RatFun`, `ratCircuitVal`: arithmetic circuits
  with addition, multiplication, division, and constants over
  `FractionRing (MvPolynomial (Fin m) ℚ)`.
* `RatProgWellDefined` / `RatCircuitWellDefined`: every division gate has nonzero denominator in
  `ℚ(x₁, …, xₘ)`.
* `thm_push_divisions`: pushing all division gates to a single top-level division `N / D` with
  at most `4 * c.size + 1` division-free gates (`main.tex:209–215`).
* `thm_no_div`: Theorem 2 (`thm:no-div`, Strassen 1973) — any well-defined rational circuit `c`
  computing a polynomial `f` of total degree `d` has an equivalent division-free polynomial circuit
  over `ℚ[x₁, …, xₘ]` of size `O((c.size + d + 1) * (d + 1)²)` (independent of `m`).
* `signCirc_cannot_compute_half`: observation explaining why Theorem 2 (`1 / (1 + 1) = 1/2`)
  requires rational constants beyond `{-1, 0, 1}`.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Cslib.Circuits

/-! ### Rational Arithmetic Circuits over `ℚ(x₁, …, xₘ)` -/

/-- Operations of an arithmetic circuit with division gates and constants in `C`. -/
inductive RatOp (C : Type*) : Type _
  /-- Addition gate `+`. -/
  | add
  /-- Multiplication gate `*`. -/
  | mul
  /-- Division gate `/`. -/
  | div
  /-- Constant gate `c ∈ C`. -/
  | const (c : C)
  deriving DecidableEq

/-- Arity of each rational circuit operation. -/
@[expose, reducible] def RatOp.arity {C : Type*} : RatOp C → ℕ
  | .add => 2
  | .mul => 2
  | .div => 2
  | .const _ => 0

theorem RatOp.arity_add {C : Type*} : RatOp.arity (C := C) .add = 2 := rfl

theorem RatOp.arity_mul {C : Type*} : RatOp.arity (C := C) .mul = 2 := rfl

theorem RatOp.arity_div {C : Type*} : RatOp.arity (C := C) .div = 2 := rfl

theorem RatOp.arity_const {C : Type*} (c : C) : RatOp.arity (.const c) = 0 := rfl

/-- Circuit signature for arithmetic circuits over `ℚ(x₁, …, xₘ)` (`main.tex:206–208`). -/
@[expose, reducible] def ratSignature (C : Type*) : Signature where
  Op := RatOp C
  Arity := RatOp.arity

/-- Field interpretation of `ratSignature C`. -/
@[expose] def ratInterpretation (C : Type*) {K : Type*} [Field K] (constant : C → K) :
    Interpretation (ratSignature C) K
  | .add, args => args (0 : Fin 2) + args (1 : Fin 2)
  | .mul, args => args (0 : Fin 2) * args (1 : Fin 2)
  | .div, args => args (0 : Fin 2) / args (1 : Fin 2)
  | .const c, _ => constant c

/-- Rational function field `ℚ(x₁, …, xₘ)` realized as the fraction field of
`MvPolynomial (Fin m) ℚ`. -/
abbrev RatFun (m : ℕ) := FractionRing (MvPolynomial (Fin m) ℚ)

/-- Canonical ring embedding `ℚ[x₁, …, xₘ] ↪ ℚ(x₁, …, xₘ)`. -/
noncomputable abbrev polyToRatFun (m : ℕ) : MvPolynomial (Fin m) ℚ →+* RatFun m :=
  algebraMap (MvPolynomial (Fin m) ℚ) (RatFun m)

theorem polyToRatFun_eq_algebraMap {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    polyToRatFun m f = algebraMap (MvPolynomial (Fin m) ℚ) (RatFun m) f := rfl

/-- Standard interpretation of `ratSignature ℚ` in `ℚ(x₁, …, xₘ)`. -/
@[expose] noncomputable def ratFunInterp (m : ℕ) : Interpretation (ratSignature ℚ) (RatFun m) :=
  ratInterpretation ℚ (fun q => polyToRatFun m (C q))

/-- Coordinate inputs `x₁, …, xₘ ∈ ℚ(x₁, …, xₘ)`. -/
@[expose] noncomputable def ratFunInputs (m : ℕ) : Fin m → RatFun m :=
  fun i => polyToRatFun m (X i)

theorem ratFunInputs_apply {m : ℕ} (i : Fin m) : ratFunInputs m i = polyToRatFun m (X i) := rfl

/-- Rational function computed at output `j` of a rational circuit `c`. -/
@[expose] noncomputable def ratCircuitVal {m o : ℕ} (c : Circuit (ratSignature ℚ) m o) (j : Fin o) :
    RatFun m :=
  c.eval (ratFunInterp m) (ratFunInputs m) j

/-- A rational straight-line program is well-defined if every division gate has a nonzero
denominator in `ℚ(x₁, …, xₘ)`. -/
@[expose] def RatProgWellDefined {m : ℕ} : {g : ℕ} → Program (ratSignature ℚ) m g → Prop
  | 0, .empty => True
  | _ + 1, .gate p line =>
      RatProgWellDefined p ∧
      ∀ h : line.op = .div,
        p.trace (ratFunInterp m) (ratFunInputs m) (line.wires (h ▸ (1 : Fin 2))) ≠ 0

/-- A rational circuit is well-defined if its underlying program has no division by `0`. -/
@[expose] def RatCircuitWellDefined {m o : ℕ} (c : Circuit (ratSignature ℚ) m o) : Prop :=
  RatProgWellDefined c.program

/-! ### Pushing Divisions to the Top (`main.tex:209–215`) -/

/-- Convenience predicate: `P` computes polynomial `f` at some depth. -/
private def HasAnyWire {m : ℕ} (P : DepthProg m) (f : MvPolynomial (Fin m) ℚ) : Prop :=
  ∃ d : ℕ, P.HasWire f d

private theorem HasAnyWire.of_extends {m : ℕ} {P₁ P₂ : DepthProg m} {f : MvPolynomial (Fin m) ℚ}
    (he : P₁.Extends P₂) (h : HasAnyWire P₁ f) : HasAnyWire P₂ f :=
  let ⟨d, hd⟩ := h; ⟨d, he f d hd⟩

private theorem exists_push_const_any {m : ℕ} (P : DepthProg m) (q : ℚ) :
    ∃ P' : DepthProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧ HasAnyWire P' (C q) := by
  obtain ⟨P', hs, he, -, hw⟩ :=
    DepthProg.exists_push_const P q (S := Set.univ) (fun _ _ _ => trivial) trivial
  exact ⟨P', hs, he, 1, hw⟩

private theorem exists_push_add_any {m : ℕ} (P : DepthProg m) {f₁ f₂ : MvPolynomial (Fin m) ℚ}
    (h₁ : HasAnyWire P f₁) (h₂ : HasAnyWire P f₂) :
    ∃ P' : DepthProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧ HasAnyWire P' (f₁ + f₂) := by
  obtain ⟨d₁, hw₁⟩ := h₁
  obtain ⟨d₂, hw₂⟩ := h₂
  obtain ⟨P', hs, he, -, hw⟩ :=
    DepthProg.exists_push_add P (S := Set.univ) (fun _ _ _ => trivial) hw₁ hw₂
  exact ⟨P', hs, he, _, hw⟩

private theorem exists_push_mul_any {m : ℕ} (P : DepthProg m) {f₁ f₂ : MvPolynomial (Fin m) ℚ}
    (h₁ : HasAnyWire P f₁) (h₂ : HasAnyWire P f₂) :
    ∃ P' : DepthProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧ HasAnyWire P' (f₁ * f₂) := by
  obtain ⟨d₁, hw₁⟩ := h₁
  obtain ⟨d₂, hw₂⟩ := h₂
  obtain ⟨P', hs, he, -, hw⟩ :=
    DepthProg.exists_push_mul P (S := Set.univ) (fun _ _ _ => trivial) hw₁ hw₂
  exact ⟨P', hs, he, _, hw⟩

private theorem polyToRatFun_ne_zero {m : ℕ} {p : MvPolynomial (Fin m) ℚ} (hp : p ≠ 0) :
    polyToRatFun m p ≠ 0 :=
  (map_ne_zero_iff (polyToRatFun m)
    (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (RatFun m))).mpr hp

/-- Division-pushing induction on any well-defined rational program. -/
private theorem push_divisions_program {m : ℕ} :
    ∀ {g : ℕ} (p : Program (ratSignature ℚ) m g), RatProgWellDefined p →
      ∃ P : DepthProg m, P.size ≤ 4 * g + 1 ∧ HasAnyWire P 1 ∧
        ∀ w : Wire m g, ∃ N D : MvPolynomial (Fin m) ℚ,
          D ≠ 0 ∧ HasAnyWire P N ∧ HasAnyWire P D ∧
          p.trace (ratFunInterp m) (ratFunInputs m) w = polyToRatFun m N / polyToRatFun m D := by
  intro g p
  induction p with
  | empty =>
    intro _
    obtain ⟨P, hs, -, h1⟩ := exists_push_const_any (DepthProg.empty m) 1
    have h1' : HasAnyWire P 1 := by simpa using h1
    refine ⟨P, by rw [hs, DepthProg.size_empty], h1', fun w => ?_⟩
    cases w with
    | input i =>
      refine ⟨X i, 1, one_ne_zero, ⟨0, DepthProg.hasWire_input P i⟩, h1', ?_⟩
      simp [Program.trace_input, ratFunInputs]
    | gate j => exact j.elim0
  | @gate g p line ih =>
    rintro ⟨hwdp, hdiv⟩
    obtain ⟨P, hPsize, hP1, hPwire⟩ := ih hwdp
    suffices hstep : ∃ P' : DepthProg m, P'.size ≤ P.size + 4 ∧ P.Extends P' ∧
        ∃ N D : MvPolynomial (Fin m) ℚ, D ≠ 0 ∧ HasAnyWire P' N ∧ HasAnyWire P' D ∧
          line.eval (ratFunInterp m) (ratFunInputs m) (p.eval (ratFunInterp m) (ratFunInputs m)) =
            polyToRatFun m N / polyToRatFun m D by
      obtain ⟨P', hP'size, hP'ext, N, D, hDne, hN, hD, hval⟩ := hstep
      refine ⟨P', by omega, hP1.of_extends hP'ext, fun w => ?_⟩
      cases w with
      | input i =>
        obtain ⟨N', D', hD'ne, hN', hD', hEq⟩ := hPwire (.input i)
        exact ⟨N', D', hD'ne, hN'.of_extends hP'ext, hD'.of_extends hP'ext, by simpa using hEq⟩
      | gate j =>
        induction j using Fin.lastCases with
        | last =>
          refine ⟨N, D, hDne, hN, hD, ?_⟩
          rw [DepthProg.program_trace_gate_last]
          exact hval
        | cast j' =>
          obtain ⟨N', D', hD'ne, hN', hD', hEq⟩ := hPwire (.gate j')
          refine ⟨N', D', hD'ne, hN'.of_extends hP'ext, hD'.of_extends hP'ext, ?_⟩
          simpa [Program.trace_gate_castSucc] using hEq
    cases hop : line.op with
    | const q =>
      obtain ⟨P', hs', he', hq⟩ := exists_push_const_any P q
      refine ⟨P', by omega, he', C q, 1, one_ne_zero, hq, hP1.of_extends he', ?_⟩
      cases line with
      | mk op' wires' =>
        dsimp only at hop; subst hop
        simp [Line.eval, ratFunInterp, ratInterpretation]
    | add =>
      let w₁ := line.wires (hop ▸ (0 : Fin 2))
      let w₂ := line.wires (hop ▸ (1 : Fin 2))
      obtain ⟨N₁, D₁, hD₁, hN₁, hD₁w, hv₁⟩ := hPwire w₁
      obtain ⟨N₂, D₂, hD₂, hN₂, hD₂w, hv₂⟩ := hPwire w₂
      obtain ⟨P₁, hs₁, he₁, hND₁⟩ := exists_push_mul_any P hN₁ hD₂w
      obtain ⟨P₂, hs₂, he₂, hND₂⟩ :=
        exists_push_mul_any P₁ (hN₂.of_extends he₁) (hD₁w.of_extends he₁)
      obtain ⟨P₃, hs₃, he₃, hNum⟩ := exists_push_add_any P₂ (hND₁.of_extends he₂) hND₂
      obtain ⟨P₄, hs₄, he₄, hDen⟩ := exists_push_mul_any P₃
        (hD₁w.of_extends (he₁.trans (he₂.trans he₃))) (hD₂w.of_extends (he₁.trans (he₂.trans he₃)))
      have heAll : P.Extends P₄ := he₁.trans (he₂.trans (he₃.trans he₄))
      refine ⟨P₄, by omega, heAll, N₁ * D₂ + N₂ * D₁, D₁ * D₂, mul_ne_zero hD₁ hD₂,
        hNum.of_extends he₄, hDen, ?_⟩
      have hev : line.eval (ratFunInterp m) (ratFunInputs m)
          (p.eval (ratFunInterp m) (ratFunInputs m)) =
          p.trace (ratFunInterp m) (ratFunInputs m) w₁ +
            p.trace (ratFunInterp m) (ratFunInputs m) w₂ := by
        cases line with
        | mk op' wires' =>
          dsimp only at hop w₁ w₂; subst hop
          simp [Line.eval, ratFunInterp, ratInterpretation, Program.trace, w₁, w₂]
      rw [hev, hv₁, hv₂]
      have h1 := polyToRatFun_ne_zero hD₁
      have h2 := polyToRatFun_ne_zero hD₂
      simp only [map_add, map_mul]
      field_simp [h1, h2]
    | mul =>
      let w₁ := line.wires (hop ▸ (0 : Fin 2))
      let w₂ := line.wires (hop ▸ (1 : Fin 2))
      obtain ⟨N₁, D₁, hD₁, hN₁, hD₁w, hv₁⟩ := hPwire w₁
      obtain ⟨N₂, D₂, hD₂, hN₂, hD₂w, hv₂⟩ := hPwire w₂
      obtain ⟨P₁, hs₁, he₁, hNum⟩ := exists_push_mul_any P hN₁ hN₂
      obtain ⟨P₂, hs₂, he₂, hDen⟩ :=
        exists_push_mul_any P₁ (hD₁w.of_extends he₁) (hD₂w.of_extends he₁)
      refine ⟨P₂, by omega, he₁.trans he₂, N₁ * N₂, D₁ * D₂, mul_ne_zero hD₁ hD₂,
        hNum.of_extends he₂, hDen, ?_⟩
      have hev : line.eval (ratFunInterp m) (ratFunInputs m)
          (p.eval (ratFunInterp m) (ratFunInputs m)) =
          p.trace (ratFunInterp m) (ratFunInputs m) w₁ *
            p.trace (ratFunInterp m) (ratFunInputs m) w₂ := by
        cases line with
        | mk op' wires' =>
          dsimp only at hop w₁ w₂; subst hop
          simp [Line.eval, ratFunInterp, ratInterpretation, Program.trace, w₁, w₂]
      rw [hev, hv₁, hv₂]
      simp only [map_mul, mul_div_mul_comm]
    | div =>
      let w₁ := line.wires (hop ▸ (0 : Fin 2))
      let w₂ := line.wires (hop ▸ (1 : Fin 2))
      obtain ⟨N₁, D₁, hD₁, hN₁, hD₁w, hv₁⟩ := hPwire w₁
      obtain ⟨N₂, D₂, hD₂, hN₂, hD₂w, hv₂⟩ := hPwire w₂
      have hw₂ne : p.trace (ratFunInterp m) (ratFunInputs m) w₂ ≠ 0 := hdiv hop
      have hN₂ne : N₂ ≠ 0 := by
        intro h0
        rw [h0, map_zero, zero_div] at hv₂
        exact hw₂ne hv₂
      obtain ⟨P₁, hs₁, he₁, hNum⟩ := exists_push_mul_any P hN₁ hD₂w
      obtain ⟨P₂, hs₂, he₂, hDen⟩ :=
        exists_push_mul_any P₁ (hD₁w.of_extends he₁) (hN₂.of_extends he₁)
      refine ⟨P₂, by omega, he₁.trans he₂, N₁ * D₂, D₁ * N₂, mul_ne_zero hD₁ hN₂ne,
        hNum.of_extends he₂, hDen, ?_⟩
      have hev : line.eval (ratFunInterp m) (ratFunInputs m)
          (p.eval (ratFunInterp m) (ratFunInputs m)) =
          p.trace (ratFunInterp m) (ratFunInputs m) w₁ /
            p.trace (ratFunInterp m) (ratFunInputs m) w₂ := by
        cases line with
        | mk op' wires' =>
          dsimp only at hop w₁ w₂; subst hop
          simp [Line.eval, ratFunInterp, ratInterpretation, Program.trace, w₁, w₂]
      rw [hev, hv₁, hv₂]
      have h1 := polyToRatFun_ne_zero hD₁
      have h2 := polyToRatFun_ne_zero hD₂
      have h3 := polyToRatFun_ne_zero hN₂ne
      simp only [map_mul]
      field_simp [h1, h2, h3]

/-- **Pushing divisions to the top** (`main.tex:209–215`, Strassen 1973): any well-defined rational
circuit `c` of size `s` can be replaced by a single division-free arithmetic program of size at
most `4 * s + 1` computing a numerator `N` and nonzero denominator `D` with `⟦c⟧ = N / D`. -/
theorem thm_push_divisions {m : ℕ} (c : Circuit (ratSignature ℚ) m 1)
    (hwd : RatCircuitWellDefined c) :
    ∃ (N D : MvPolynomial (Fin m) ℚ) (c' : Circuit (arithSignature ℚ) m 2),
      D ≠ 0 ∧ c'.size ≤ 4 * c.size + 1 ∧
      c'.polynomial 0 = N ∧ c'.polynomial 1 = D ∧
      ratCircuitVal c 0 = polyToRatFun m N / polyToRatFun m D := by
  obtain ⟨P, hPsize, -, hPwire⟩ := push_divisions_program c.program hwd
  obtain ⟨N, D, hDne, ⟨_, wN, hwN, _⟩, ⟨_, wD, hwD, _⟩, hval⟩ := hPwire (c.outputs 0)
  refine ⟨N, D, ⟨P.prog, ![wN, wD]⟩, hDne, hPsize, hwN, hwD, ?_⟩
  simpa [ratCircuitVal, Circuit.eval] using hval

/-! ### Affine Translation and Truncated Power Series -/

/-- Affine variable translation `x_i ↦ x_i + a_i` on `ℚ[x₁, …, xₘ]`. -/
private noncomputable def translatePoly {m : ℕ} (a : Fin m → ℚ) :
    MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  MvPolynomial.aeval fun i => X i + C (a i)

private theorem translatePoly_neg_comp {m : ℕ} (a : Fin m → ℚ) (f : MvPolynomial (Fin m) ℚ) :
    translatePoly (-a) (translatePoly a f) = f := by
  have hcomp : (translatePoly (-a)).comp (translatePoly a) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translatePoly]
  exact AlgHom.congr_fun hcomp f

private theorem eval_zero_translatePoly {m : ℕ} (a : Fin m → ℚ) (f : MvPolynomial (Fin m) ℚ) :
    MvPolynomial.eval 0 (translatePoly a f) = MvPolynomial.eval a f := by
  induction f using MvPolynomial.induction_on with
  | C q => simp [translatePoly]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [translatePoly]

private theorem totalDegree_sum_le {m : ℕ} {α : Type*} (s : Finset α)
    (g : α → MvPolynomial (Fin m) ℚ) :
    (∑ x ∈ s, g x).totalDegree ≤ s.sup fun x => (g x).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ ih)

private theorem totalDegree_prod_le {m : ℕ} {α : Type*} (s : Finset α)
    (g : α → MvPolynomial (Fin m) ℚ) :
    (∏ x ∈ s, g x).totalDegree ≤ ∑ x ∈ s, (g x).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_translatePoly_le {m : ℕ} (a : Fin m → ℚ)
    (f : MvPolynomial (Fin m) ℚ) : (translatePoly a f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun α hα => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  have hC : (translatePoly a (C (f.coeff α))).totalDegree = 0 := by simp [translatePoly]
  have hprod : (α.prod fun i e => translatePoly a (X i ^ e)).totalDegree ≤ α.degree := by
    rw [Finsupp.prod, Finsupp.degree]
    refine (totalDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_pow]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hlin : (translatePoly a (X i)).totalDegree ≤ 1 := by
      simp only [translatePoly, aeval_X]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    exact (Nat.mul_le_mul_left (α i) hlin).trans (by simp)
  calc (translatePoly a (C (f.coeff α)) * α.prod fun i e => translatePoly a (X i ^ e)).totalDegree
      ≤ (translatePoly a (C (f.coeff α))).totalDegree +
        (α.prod fun i e => translatePoly a (X i ^ e)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + α.degree := Nat.add_le_add (le_of_eq hC) hprod
    _ = α.degree := Nat.zero_add _
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hα

/-- Translate a `DepthProg` by `x_i ↦ x_i + a_i` on demand, using at most `5 * P.size` gates
(independent of `m`), covering all gate wires of `P`. -/
private theorem translate_depthProg_gates {m : ℕ} (a : Fin m → ℚ) :
    ∀ {g : ℕ} (p : Program (arithSignature ℚ) m g),
      ∃ Q : DepthProg m, Q.size ≤ 5 * g ∧
        ∀ j : Fin g, HasAnyWire Q (translatePoly a (p.eval (arithInterpretationWith ℚ C) X j)) := by
  intro g p
  induction p with
  | empty => exact ⟨DepthProg.empty m, by simp [DepthProg.size_empty], fun j => j.elim0⟩
  | @gate g p line ih =>
    obtain ⟨Q, hQsize, hQgate⟩ := ih
    have ensure_wire : ∀ (Q₁ : DepthProg m) (w : Wire m g), Q.Extends Q₁ →
        ∃ Q₂ : DepthProg m, Q₂.size ≤ Q₁.size + 2 ∧ Q₁.Extends Q₂ ∧
          HasAnyWire Q₂ (translatePoly a (p.trace (arithInterpretationWith ℚ C) X w)) := by
      intro Q₁ w hQQ₁
      cases w with
      | gate j =>
        exact ⟨Q₁, by omega, DepthProg.Extends.refl Q₁, (hQgate j).of_extends hQQ₁⟩
      | input i =>
        obtain ⟨Q₂, hs₂, he₂, hc⟩ := exists_push_const_any Q₁ (a i)
        obtain ⟨Q₃, hs₃, he₃, hadd⟩ :=
          exists_push_add_any Q₂ ⟨0, DepthProg.hasWire_input Q₂ i⟩ hc
        refine ⟨Q₃, by omega, he₂.trans he₃, ?_⟩
        simpa [Program.trace_input, translatePoly] using hadd
    suffices hstep : ∃ Q' : DepthProg m, Q'.size ≤ Q.size + 5 ∧ Q.Extends Q' ∧
        HasAnyWire Q' (translatePoly a
          (line.eval (arithInterpretationWith ℚ C) X
            (p.eval (arithInterpretationWith ℚ C) X))) by
      obtain ⟨Q', hs', he', hlast⟩ := hstep
      refine ⟨Q', by omega, fun j => ?_⟩
      induction j using Fin.lastCases with
      | last =>
        rw [Program.eval_gate_last]
        exact hlast
      | cast j' =>
        rw [Program.eval_gate_castSucc]
        exact (hQgate j').of_extends he'
    cases hop : line.op with
    | const q =>
      obtain ⟨Q', hs', he', hq⟩ := exists_push_const_any Q q
      refine ⟨Q', by omega, he', ?_⟩
      cases line with
      | mk op' wires' =>
        dsimp only at hop; subst hop
        simpa [Line.eval, arithInterpretationWith, translatePoly] using hq
    | add =>
      let w₁ := line.wires (hop ▸ (0 : Fin 2))
      let w₂ := line.wires (hop ▸ (1 : Fin 2))
      obtain ⟨Q₁, hs₁, he₁, hw₁⟩ := ensure_wire Q w₁ (DepthProg.Extends.refl Q)
      obtain ⟨Q₂, hs₂, he₂, hw₂⟩ := ensure_wire Q₁ w₂ he₁
      obtain ⟨Q₃, hs₃, he₃, hadd⟩ := exists_push_add_any Q₂ (hw₁.of_extends he₂) hw₂
      refine ⟨Q₃, by omega, (he₁.trans he₂).trans he₃, ?_⟩
      have hev : line.eval (arithInterpretationWith ℚ C) X
          (p.eval (arithInterpretationWith ℚ C) X) =
          p.trace (arithInterpretationWith ℚ C) X w₁ +
            p.trace (arithInterpretationWith ℚ C) X w₂ := by
        cases line with
        | mk op' wires' => dsimp only at hop w₁ w₂; subst hop; rfl
      rw [hev, map_add]
      exact hadd
    | mul =>
      let w₁ := line.wires (hop ▸ (0 : Fin 2))
      let w₂ := line.wires (hop ▸ (1 : Fin 2))
      obtain ⟨Q₁, hs₁, he₁, hw₁⟩ := ensure_wire Q w₁ (DepthProg.Extends.refl Q)
      obtain ⟨Q₂, hs₂, he₂, hw₂⟩ := ensure_wire Q₁ w₂ he₁
      obtain ⟨Q₃, hs₃, he₃, hmul⟩ := exists_push_mul_any Q₂ (hw₁.of_extends he₂) hw₂
      refine ⟨Q₃, by omega, (he₁.trans he₂).trans he₃, ?_⟩
      have hev : line.eval (arithInterpretationWith ℚ C) X
          (p.eval (arithInterpretationWith ℚ C) X) =
          p.trace (arithInterpretationWith ℚ C) X w₁ *
            p.trace (arithInterpretationWith ℚ C) X w₂ := by
        cases line with
        | mk op' wires' => dsimp only at hop w₁ w₂; subst hop; rfl
      rw [hev, map_mul]
      exact hmul

/-- Translate a `DepthProg` together with two distinguished polynomials `f₁, f₂` it computes. -/
private theorem translate_depthProg_pair {m : ℕ} (a : Fin m → ℚ) (P : DepthProg m)
    {f₁ f₂ : MvPolynomial (Fin m) ℚ} (h₁ : HasAnyWire P f₁) (h₂ : HasAnyWire P f₂) :
    ∃ Q : DepthProg m, Q.size ≤ 5 * P.size + 4 ∧
      HasAnyWire Q (translatePoly a f₁) ∧ HasAnyWire Q (translatePoly a f₂) := by
  obtain ⟨Q₀, hQ₀size, hQ₀gate⟩ := translate_depthProg_gates a P.prog
  have lift : ∀ (Q : DepthProg m) (f : MvPolynomial (Fin m) ℚ), Q₀.Extends Q → HasAnyWire P f →
      ∃ Q' : DepthProg m, Q'.size ≤ Q.size + 2 ∧ Q.Extends Q' ∧
        HasAnyWire Q' (translatePoly a f) := by
    intro Q f hQ₀Q ⟨_, w, hw, _⟩
    cases w with
    | gate j =>
      refine ⟨Q, by omega, DepthProg.Extends.refl Q, ?_⟩
      have : P.wirePoly (.gate j) = P.prog.eval (arithInterpretationWith ℚ C) X j := rfl
      rw [← hw, this]
      exact (hQ₀gate j).of_extends hQ₀Q
    | input i =>
      obtain ⟨Q₁, hs₁, he₁, hc⟩ := exists_push_const_any Q (a i)
      obtain ⟨Q₂, hs₂, he₂, hadd⟩ :=
        exists_push_add_any Q₁ ⟨0, DepthProg.hasWire_input Q₁ i⟩ hc
      refine ⟨Q₂, by omega, he₁.trans he₂, ?_⟩
      have : P.wirePoly (.input i) = X i := rfl
      rw [← hw, this]
      simpa [translatePoly] using hadd
  obtain ⟨Q₁, hs₁, he₁, hf₁⟩ := lift Q₀ f₁ (DepthProg.Extends.refl Q₀) h₁
  obtain ⟨Q₂, hs₂, he₂, hf₂⟩ := lift Q₁ f₂ he₁ h₂
  exact ⟨Q₂, by omega, hf₁.of_extends he₂, hf₂⟩

/-- If `eval 0 H = 0`, then every monomial in the support of `H ^ k` has degree at least `k`. -/
private theorem degree_ge_of_mem_support_pow {m : ℕ} {H : MvPolynomial (Fin m) ℚ}
    (hH0 : MvPolynomial.eval 0 H = 0) :
    ∀ k : ℕ, ∀ α ∈ (H ^ k).support, k ≤ α.degree := by
  intro k
  induction k with
  | zero => intro α _; exact Nat.zero_le _
  | succ k ih =>
    intro α hα
    rw [pow_succ, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hα
    have hex : ∃ ab ∈ Finset.antidiagonal α, (H ^ k).coeff ab.1 * H.coeff ab.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (Finset.sum_eq_zero hall)
    obtain ⟨⟨a, b⟩, hab, hne⟩ := hex
    have ha_mem : a ∈ (H ^ k).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hb_ne : H.coeff b ≠ 0 := right_ne_zero_of_mul hne
    have hb_pos : 1 ≤ b.degree := by
      by_contra h0
      have hb0 : b = 0 := by
        ext i
        by_cases hi : i ∈ b.support
        · have hle : b i ≤ ∑ j ∈ b.support, b j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          change ¬ 1 ≤ ∑ j ∈ b.support, b j at h0
          have : b i = 0 := by omega
          exact absurd this (Finsupp.mem_support_iff.mp hi)
        · exact Finsupp.notMem_support_iff.mp hi
      subst hb0
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at hH0
      exact hb_ne hH0
    have hab_eq : a + b = α := Finset.mem_antidiagonal.mp hab
    have ha_deg : k ≤ a.degree := ih a ha_mem
    rw [← hab_eq, map_add]
    omega

/-- Convert a `HomogDAG` directly into a `DepthProg` of size at most `2 * H.size + 1`. -/
private theorem homogDAG_to_depthProg {m : ℕ} (H : HomogDAG m) :
    ∃ P : DepthProg m, P.size ≤ 2 * H.size + 1 ∧
      ∀ u : Fin H.size, HasAnyWire P (H.val u) := by
  suffices hgen : ∀ k : ℕ, k ≤ H.size →
      ∃ P : DepthProg m, P.size ≤ 2 * k + 1 ∧ HasAnyWire P 0 ∧
        ∀ u : Fin H.size, u.val < k → HasAnyWire P (H.val u) by
    obtain ⟨P, hsz, -, hw⟩ := hgen H.size le_rfl
    exact ⟨P, hsz, fun u => hw u u.isLt⟩
  intro k hk
  induction k with
  | zero =>
    obtain ⟨P, hs, -, h0⟩ := exists_push_const_any (DepthProg.empty m) 0
    exact ⟨P, by rw [hs, DepthProg.size_empty], by simpa using h0, fun u hu => by omega⟩
  | succ k ih =>
    obtain ⟨P, hPsize, hP0, hPval⟩ := ih (by omega)
    let u : Fin H.size := ⟨k, hk⟩
    suffices hstep : ∃ P' : DepthProg m, P'.size ≤ P.size + 2 ∧ P.Extends P' ∧
        HasAnyWire P' (H.val u) by
      obtain ⟨P', hs', he', hu⟩ := hstep
      refine ⟨P', by omega, hP0.of_extends he', fun v hv => ?_⟩
      by_cases hvk : v.val < k
      · exact (hPval v hvk).of_extends he'
      · have hveq : v = u := Fin.ext (by dsimp only [u]; omega)
        subst hveq; exact hu
    rw [HomogDAG.val_eq]
    cases hop : H.op u with
    | zero => exact ⟨P, by omega, DepthProg.Extends.refl P, hP0⟩
    | var i => exact ⟨P, by omega, DepthProg.Extends.refl P, ⟨0, DepthProg.hasWire_input P i⟩⟩
    | scale q a =>
      have ha : HasAnyWire P (H.val (HomogDAG.liftIdx a)) := hPval _ a.isLt
      obtain ⟨P₁, hs₁, he₁, hq⟩ := exists_push_const_any P q
      obtain ⟨P₂, hs₂, he₂, hmul⟩ := exists_push_mul_any P₁ hq (ha.of_extends he₁)
      exact ⟨P₂, by omega, he₁.trans he₂, hmul⟩
    | add a b =>
      have ha : HasAnyWire P (H.val (HomogDAG.liftIdx a)) := hPval _ a.isLt
      have hb : HasAnyWire P (H.val (HomogDAG.liftIdx b)) := hPval _ b.isLt
      obtain ⟨P₁, hs₁, he₁, hadd⟩ := exists_push_add_any P ha hb
      exact ⟨P₁, by omega, he₁, hadd⟩
    | mul a b =>
      have ha : HasAnyWire P (H.val (HomogDAG.liftIdx a)) := hPval _ a.isLt
      have hb : HasAnyWire P (H.val (HomogDAG.liftIdx b)) := hPval _ b.isLt
      obtain ⟨P₁, hs₁, he₁, hmul⟩ := exists_push_mul_any P ha hb
      exact ⟨P₁, by omega, he₁, hmul⟩

/-! ### Main Theorem: Theorem 2 (`thm:no-div`, Strassen 1973) -/

/-- **Theorem 2 (`thm:no-div`, `main.tex:220–224`, Strassen 1973)**: If a well-defined rational
arithmetic circuit `c` over `ℚ(x₁, …, xₘ)` computes a polynomial `f ∈ ℚ[x₁, …, xₘ]` of total
degree `d = deg(f)`, then there exists a division-free polynomial circuit `c'` over `ℚ[x₁, …, xₘ]`
computing `f` of size `O((c.size + d + 1) * (d + 1)²)` (polynomial in `|c|` and `d`, independent
of the number of variables `m`). -/
theorem thm_no_div {m : ℕ} (c : Circuit (ratSignature ℚ) m 1)
    (hwd : RatCircuitWellDefined c) (f : MvPolynomial (Fin m) ℚ)
    (hf : ratCircuitVal c 0 = polyToRatFun m f) :
    let d := f.totalDegree
    ∃ c' : Circuit (arithSignature ℚ) m 1,
      c'.polynomial 0 = f ∧
      c'.size ≤ 900 * (c.size + d + 2) * (d + 1) ^ 2 := by
  intro d
  -- Step 1: Handle degree `0` (constant polynomial) directly in 1 gate.
  by_cases hd0 : d = 0
  · let q0 := MvPolynomial.eval 0 f
    have hfC : f = C q0 := by
      have hsum := f.sum_homogeneousComponent
      change f.totalDegree = 0 at hd0
      rw [hd0, Finset.sum_range_one, homogeneousComponent_zero_eq_eval_zero] at hsum
      exact hsum.symm
    obtain ⟨P, hs, -, hq⟩ := exists_push_const_any (DepthProg.empty m) q0
    obtain ⟨_, hw⟩ := hq
    obtain ⟨c', hc'sz, -, hc'poly, -⟩ := hw.toCircuit
    refine ⟨c', by rw [hc'poly, hfC], ?_⟩
    have hsz : c'.size = 1 := by rw [hc'sz, hs, DepthProg.size_empty]
    have h1 : 1 ≤ (c.size + d + 2) * (d + 1) ^ 2 :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    calc c'.size = 1 := hsz
      _ ≤ 900 * ((c.size + d + 2) * (d + 1) ^ 2) := by omega
      _ = 900 * (c.size + d + 2) * (d + 1) ^ 2 := by ring
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  -- Step 2: Push all divisions to the top (`N / D = f`, size `≤ 4 * c.size + 1`).
  obtain ⟨P₀, hP₀size, -, hP₀wire⟩ := push_divisions_program c.program hwd
  obtain ⟨N, D, hDne, hN₀, hD₀, hNDval⟩ := hP₀wire (c.outputs 0)
  have hNfD : N = f * D := by
    have hEq : polyToRatFun m N / polyToRatFun m D = polyToRatFun m f := by
      rw [← hNDval]
      simpa [ratCircuitVal, Circuit.eval] using hf
    have hDne' := polyToRatFun_ne_zero hDne
    have hmul : polyToRatFun m N = polyToRatFun m (f * D) := by
      rw [map_mul, ← div_eq_iff hDne']
      exact hEq
    exact IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (RatFun m) hmul
  -- Step 3: Pick `a : Fin m → ℚ` with `c0 := eval a D ≠ 0` via Schwartz–Zippel.
  let Sgrid : Finset ℚ := (Finset.range (D.totalDegree + 1)).image (fun k : ℕ => (k : ℚ))
  have hSgrid : D.totalDegree < Sgrid.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨a, -, haD⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hDne hSgrid
  let c0 : ℚ := MvPolynomial.eval a D
  have hc0 : c0 ≠ 0 := haD
  -- Step 4: Translate `N, D` by `x ↦ x + a` (`size ≤ 5 * P₀.size + 4 ≤ 20 * c.size + 9`).
  obtain ⟨Q₀, hQ₀size, hNtilde, hDtilde⟩ := translate_depthProg_pair a P₀ hN₀ hD₀
  let Ntilde := translatePoly a N
  let Dtilde := translatePoly a D
  let ftilde := translatePoly a f
  have hNtilde_eq : Ntilde = ftilde * Dtilde := by
    dsimp only [Ntilde, ftilde, Dtilde]; rw [hNfD, map_mul]
  have hftilde_deg : ftilde.totalDegree ≤ d := totalDegree_translatePoly_le a f
  -- Step 5: Compute `H = 1 - C c0⁻¹ * Dtilde` and `P_trunc = Ntilde * C c0⁻¹ * ∑_{k=0}^d H^k`.
  let H : MvPolynomial (Fin m) ℚ := 1 - C c0⁻¹ * Dtilde
  have hH0 : MvPolynomial.eval 0 H = 0 := by
    simp only [H, map_sub, map_one, map_mul, eval_C, Dtilde, eval_zero_translatePoly]
    change 1 - c0⁻¹ * c0 = 0
    rw [inv_mul_cancel₀ hc0, sub_self]
  obtain ⟨Q₁, hs₁, he₁, h1⟩ := exists_push_const_any Q₀ 1
  obtain ⟨Q₂, hs₂, he₂, hcinv⟩ := exists_push_const_any Q₁ c0⁻¹
  obtain ⟨Q₃, hs₃, he₃, hmcinv⟩ := exists_push_const_any Q₂ (-c0⁻¹)
  obtain ⟨Q₄, hs₄, he₄, hmH⟩ :=
    exists_push_mul_any Q₃ hmcinv (hDtilde.of_extends (he₁.trans (he₂.trans he₃)))
  obtain ⟨Q₅, hs₅, he₅, hH⟩ :=
    exists_push_add_any Q₄ (h1.of_extends (he₂.trans (he₃.trans he₄))) hmH
  have hH' : HasAnyWire Q₅ H := by
    have heq : C (1 : ℚ) + C (-c0⁻¹) * Dtilde = H := by
      simp only [H, map_one, map_neg]; ring
    rwa [heq] at hH
  have hseries : ∀ r : ℕ, ∃ Q : DepthProg m, Q.size ≤ Q₅.size + 2 * r ∧ Q₅.Extends Q ∧
      HasAnyWire Q (H ^ r) ∧ HasAnyWire Q (∑ k ∈ Finset.range (r + 1), H ^ k) := by
    intro r
    induction r with
    | zero =>
      have h1Q : HasAnyWire Q₅ 1 := by
        simpa using h1.of_extends (he₂.trans (he₃.trans (he₄.trans he₅)))
      exact ⟨Q₅, by simp, DepthProg.Extends.refl Q₅, by simpa using h1Q, by simpa using h1Q⟩
    | succ r ihr =>
      obtain ⟨Q, hQsz, hQe, hHr, hSr⟩ := ihr
      obtain ⟨Qa, hsa, hea, hHr1⟩ := exists_push_mul_any Q hHr (hH'.of_extends hQe)
      obtain ⟨Qb, hsb, heb, hSr1⟩ := exists_push_add_any Qa (hSr.of_extends hea) hHr1
      refine ⟨Qb, by omega, (hQe.trans hea).trans heb, ?_, ?_⟩
      · simpa [pow_succ] using hHr1.of_extends heb
      · simpa [Finset.sum_range_succ, pow_succ] using hSr1
  obtain ⟨Q₆, hs₆, he₆, -, hSum⟩ := hseries d
  have heQ₀Q₆ : Q₀.Extends Q₆ :=
    he₁.trans (he₂.trans (he₃.trans (he₄.trans (he₅.trans he₆))))
  obtain ⟨Q₇, hs₇, he₇, hNc⟩ := exists_push_mul_any Q₆ (hNtilde.of_extends heQ₀Q₆)
    (hcinv.of_extends (he₃.trans (he₄.trans (he₅.trans he₆))))
  obtain ⟨Q₈, hs₈, he₈, hPtrunc⟩ := exists_push_mul_any Q₇ hNc (hSum.of_extends he₇)
  let Ptrunc : MvPolynomial (Fin m) ℚ :=
    Ntilde * C c0⁻¹ * ∑ k ∈ Finset.range (d + 1), H ^ k
  have hPtrunc_eq : Ptrunc = ftilde - ftilde * H ^ (d + 1) := by
    have hgeom : (1 - H) * ∑ k ∈ Finset.range (d + 1), H ^ k = 1 - H ^ (d + 1) := by
      have := geom_sum_mul H (d + 1)
      have hneg : (1 - H) * ∑ k ∈ Finset.range (d + 1), H ^ k =
          -((∑ k ∈ Finset.range (d + 1), H ^ k) * (H - 1)) := by ring
      rw [hneg, this]; ring
    have h1mH : C c0⁻¹ * Dtilde = 1 - H := by simp only [H]; ring
    calc Ptrunc = ftilde * (C c0⁻¹ * Dtilde) * ∑ k ∈ Finset.range (d + 1), H ^ k := by
            dsimp only [Ptrunc]; rw [hNtilde_eq]; ring
      _ = ftilde * ((1 - H) * ∑ k ∈ Finset.range (d + 1), H ^ k) := by rw [h1mH]; ring
      _ = ftilde * (1 - H ^ (d + 1)) := by rw [hgeom]
      _ = ftilde - ftilde * H ^ (d + 1) := by ring
  have hcomp_eq : ∀ k : ℕ, k ≤ d →
      homogeneousComponent k Ptrunc = homogeneousComponent k ftilde := by
    intro k hk
    rw [hPtrunc_eq, map_sub]
    have hzero : homogeneousComponent k (ftilde * H ^ (d + 1)) = 0 := by
      refine MvPolynomial.homogeneousComponent_eq_zero' k _ fun α hα => ?_
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hα
      have hex : ∃ ab ∈ Finset.antidiagonal α,
          ftilde.coeff ab.1 * (H ^ (d + 1)).coeff ab.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact hα (Finset.sum_eq_zero hall)
      obtain ⟨⟨α₁, α₂⟩, hab, hne⟩ := hex
      have hα₂ : α₂ ∈ (H ^ (d + 1)).support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hdeg2 : d + 1 ≤ α₂.degree := degree_ge_of_mem_support_pow hH0 (d + 1) α₂ hα₂
      have hab_eq : α₁ + α₂ = α := Finset.mem_antidiagonal.mp hab
      rw [← hab_eq, map_add]; omega
    rw [hzero, sub_zero]
  -- Step 6: Homogenize `Q₈` up to degree `d`, convert `HomogDAG` back to `DepthProg`, sum `0..d`.
  obtain ⟨B, hBsize, -, hBhas⟩ := homogenize_program hd1 Q₈.prog
  obtain ⟨R₀, hR₀size, hR₀val⟩ := homogDAG_to_depthProg B.dag
  obtain ⟨R₁a, hsR₁a, heR₁a, hR0z⟩ := exists_push_const_any R₀ 0
  have hR0z' : HasAnyWire R₁a 0 := by simpa using hR0z
  obtain ⟨R₁, hsR₁, heR₁, hft0⟩ := exists_push_const_any R₁a (MvPolynomial.eval 0 ftilde)
  obtain ⟨_, wP, hwP, _⟩ := hPtrunc
  have hR₁comp : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      HasAnyWire R₁ (homogeneousComponent k ftilde) := by
    intro k hk1 hkd
    cases wP with
    | gate j =>
      obtain ⟨u, -, huval⟩ := hBhas (.gate j) k hk1 hkd (fun _ h => by cases h)
      have hPu : HasAnyWire R₁ (B.dag.val u) := (hR₀val u).of_extends (heR₁a.trans heR₁)
      rw [huval] at hPu
      have hwp' : Q₈.prog.trace (arithInterpretationWith ℚ C) X (.gate j) = Ptrunc := hwP
      rwa [hwp', hcomp_eq k hkd] at hPu
    | input i =>
      have hwp' : X i = Ptrunc := hwP
      rw [← hcomp_eq k hkd, ← hwp', homogeneousComponent_X]
      by_cases hk : k = 1
      · simp only [hk, ite_true]
        exact ⟨0, DepthProg.hasWire_input R₁ i⟩
      · simp only [hk, ite_false]
        exact hR0z'.of_extends heR₁
  have hsum_ftilde : ∀ r : ℕ, r ≤ d →
      ∃ R : DepthProg m, R.size ≤ R₁.size + r ∧ R₁.Extends R ∧
        HasAnyWire R (∑ k ∈ Finset.range (r + 1), homogeneousComponent k ftilde) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨R₁, by simp, DepthProg.Extends.refl R₁, ?_⟩
      rw [Finset.sum_range_one, homogeneousComponent_zero_eq_eval_zero]
      exact hft0
    | succ r ihr =>
      obtain ⟨R, hRsz, hRe, hRsum⟩ := ihr (by omega)
      obtain ⟨R', hs', he', hadd⟩ := exists_push_add_any R hRsum
        ((hR₁comp (r + 1) (by omega) hr).of_extends hRe)
      refine ⟨R', by omega, hRe.trans he', ?_⟩
      simpa [Finset.sum_range_succ] using hadd
  obtain ⟨R₂, hR₂size, -, hftilde_wire⟩ := hsum_ftilde d le_rfl
  have hftilde_eq : ∑ k ∈ Finset.range (d + 1), homogeneousComponent k ftilde = ftilde := by
    conv_rhs => rw [← ftilde.sum_homogeneousComponent]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hftilde_deg)) fun k hk hnot => ?_
    rw [Finset.mem_range] at hk hnot
    exact MvPolynomial.homogeneousComponent_eq_zero k ftilde (by omega)
  rw [hftilde_eq] at hftilde_wire
  -- Step 7: Translate back by `-a` (`translatePoly (-a) ftilde = f`).
  obtain ⟨Final, hFinalSize, hFinalWire, -⟩ :=
    translate_depthProg_pair (-a) R₂ hftilde_wire hftilde_wire
  rw [translatePoly_neg_comp] at hFinalWire
  obtain ⟨_, hfw⟩ := hFinalWire
  obtain ⟨c', hc'sz, -, hc'poly, -⟩ := hfw.toCircuit
  refine ⟨c', hc'poly, ?_⟩
  have hQ8 : Q₈.size ≤ 20 * c.size + 2 * d + 16 := by omega
  have hquad : 2 * d ^ 2 + 4 * d + 2 ≤ 4 * (d + 1) ^ 2 := by
    have : 4 * (d + 1) ^ 2 = 4 * d ^ 2 + 8 * d + 4 := by ring
    omega
  have hB : B.dag.size ≤ (20 * c.size + 2 * d + 17) * (4 * (d + 1) ^ 2) :=
    hBsize.trans (Nat.mul_le_mul (by omega) hquad)
  have hB' : B.dag.size ≤ 80 * (c.size + d + 1) * (d + 1) ^ 2 := by
    have h1 : 20 * c.size + 2 * d + 17 ≤ 20 * (c.size + d + 1) := by omega
    calc B.dag.size ≤ (20 * c.size + 2 * d + 17) * (4 * (d + 1) ^ 2) := hB
      _ ≤ 20 * (c.size + d + 1) * (4 * (d + 1) ^ 2) := Nat.mul_le_mul_right _ h1
      _ = 80 * (c.size + d + 1) * (d + 1) ^ 2 := by ring
  have hFinal' : c'.size ≤ 10 * B.dag.size + 5 * d + 24 := by omega
  have h10B : 10 * B.dag.size ≤ 800 * (c.size + d + 1) * (d + 1) ^ 2 := by
    calc 10 * B.dag.size ≤ 10 * (80 * (c.size + d + 1) * (d + 1) ^ 2) :=
            Nat.mul_le_mul_left 10 hB'
      _ = 800 * (c.size + d + 1) * (d + 1) ^ 2 := by ring
  have hM : 1 ≤ (c.size + d + 2) * (d + 1) ^ 2 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hd_le : d ≤ (c.size + d + 2) * (d + 1) ^ 2 := by
    calc d ≤ c.size + d + 2 := by omega
      _ = (c.size + d + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ (c.size + d + 2) * (d + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have hbase : (c.size + d + 1) * (d + 1) ^ 2 ≤ (c.size + d + 2) * (d + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  calc c'.size ≤ 10 * B.dag.size + 5 * d + 24 := hFinal'
    _ ≤ 800 * ((c.size + d + 1) * (d + 1) ^ 2) + 5 * d + 24 := by
        rw [← Nat.mul_assoc]; omega
    _ ≤ 800 * ((c.size + d + 2) * (d + 1) ^ 2) +
        5 * ((c.size + d + 2) * (d + 1) ^ 2) +
        24 * ((c.size + d + 2) * (d + 1) ^ 2) := by omega
    _ ≤ 900 * ((c.size + d + 2) * (d + 1) ^ 2) := by omega
    _ = 900 * (c.size + d + 2) * (d + 1) ^ 2 := by ring

/-- Observation (`main.tex:180, 220`): no division-free circuit restricted to constants in
`SignConst = {-1, 0, 1}` can compute the constant polynomial `1/2 = 1 / (1 + 1)`. This is why
Theorem 2 (`thm:no-div`, Strassen 1973) and Theorem 1 (`thm:depth-redux`, VSBR 1983) are stated
over `ℚ`-constant arithmetic circuits (while Theorems 5, 7, and 9 recover `SignConst` circuits via
balanced binary constant expansion). -/
theorem signCirc_cannot_compute_half {m : ℕ} (c : Circuit (arithSignature SignConst) m 1) :
    signCircPoly c 0 ≠ C (1 / 2 : ℚ) := by
  intro heq
  have hp := signCircPoly_eq_map_int c 0
  set p : MvPolynomial (Fin m) ℤ :=
    c.eval (arithInterpretationWith SignConst (C ∘ SignConst.toRing)) X 0
  have h0 : MvPolynomial.eval 0 (signCircPoly c 0) = (MvPolynomial.eval (0 : Fin m → ℤ) p : ℚ) := by
    rw [hp]
    induction p using MvPolynomial.induction_on with
    | C z => simp
    | add a b ha hb => rw [map_add, map_add, map_add, Int.cast_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, map_mul, Int.cast_mul, ha]; simp
  rw [heq, MvPolynomial.eval_C] at h0
  set z : ℤ := MvPolynomial.eval (0 : Fin m → ℤ) p
  have h2z : (1 : ℚ) = 2 * (z : ℚ) := by linarith
  have h2z' : (1 : ℤ) = 2 * z := by exact_mod_cast h2z
  omega

end Papers.arxiv_2504_17020
