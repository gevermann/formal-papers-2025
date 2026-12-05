module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Joaquim Fernandes, "Equivalence of
   Halting Problem to Convergence of Power Series", arXiv:2509.16270 (v1),
   https://arxiv.org/abs/2509.16270. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.PowerSeries
public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Analysis.Analytic.RadiusLiminf
import TauCeti.Computability.RE

/-!
# Section 2: Preliminaries — Computability Theory, Power Series, and Effective Convergence

This module formalizes Section 2 of Antonio Joaquim Fernandes, *Equivalence of Halting Problem to
Convergence of Power Series* (`arXiv:2509.16270v1`):

- **Section 2.2 (Computability Theory)**:
  - **Definition 1** (Programs, Gödel numbering, universal interpreter $U(P, x) = f_P(x)$,
    recursive enumerability of the set of all programs, halting $P(x)\downarrow$ and divergence
    $P(x)\uparrow$): formalized on the canonical program carrier `Nat.Partrec.Code` via
    `programEncode`, `programDecode`, `exists_universal_program`, `rePred_programSet`,
    `ProgramHalts`, and `ProgramDiverges`.
  - **Definition 2** (The Halting Problem): `HaltingProblem`.
  - **Theorem 1** (Turing, 1936: undecidability of the Halting Problem):
    `turing_halting_problem_undecidable`.
- **Section 2.3 (Power Series and Effective Convergence)**:
  - **Definitions 3 & 4** (Complex power series $S(z) = \sum_{n=0}^{\infty} a_n z^n$, partial sums
    $S_N(z) = \sum_{n=0}^{N} a_n z^n$, convergence at $z_0$, Cauchy--Hadamard radius of convergence
    $R = 1 / \limsup_{n \to \infty} |a_n|^{1/n}$, absolute convergence for $|z| < R$ and divergence
    for $|z| > R$): `powerSeriesSum`, `powerSeriesRadius`, `powerSeriesRadius_inv_eq_limsup`,
    `powerSeriesRadius_eq_inv_limsup`, `powerSeriesConvergesAt_of_lt_powerSeriesRadius`,
    `not_powerSeriesConvergesAt_of_powerSeriesRadius_lt`.
  - **Definition 5** (Computable functions $f : \mathbb{N} \to \mathbb{N}$):
    `computable_iff_exists_halting_program`.
  - **Definition 6** (Computable real numbers via $|f(n) - x| < 2^{-n}$): `IsComputableReal` and
    its equivalence `isComputableReal_iff_isComputablePoint_cauchyRepReal` with
    `cauchyRepReal.IsComputablePoint`.
  - **Definitions 7, 8 & 9** (Effective convergence, effective uniform convergence, and effectively
    computable power series on a domain $D$): `effectivelyConvergesTo_real_iff`,
    `effectivelyUniformlyConvergesOn_complex_iff`, `IsEffectivelyComputablePowerSeriesOn`,
    `HasDiskConvergenceRate`, `HasComputableRatDiskConvergenceRate`.
  - **Theorem 2** (Effective Convergence Criterion) and **Algorithm 1** (`effectivePartialSum`):
    `theorem2_effective_convergence_criterion`, `theorem2_hasDiskConvergenceRate`,
    `theorem2_exists_computable_rat_convergence_rate`, `effectivePartialSum`,
    `norm_effectivePartialSum_sub_powerSeriesSum_lt`.
-/

public section

open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2509_16270

open Computability Weihrauch PaperLib.Computability

private lemma powerSeriesPartialSum_def (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    powerSeriesPartialSum a N z = ∑ n ∈ Finset.range (N + 1), a n * z ^ n := by
  induction N with
  | zero => simp [powerSeriesPartialSum_zero_index]
  | succ k ih => rw [powerSeriesPartialSum_succ, ih, ← Finset.sum_range_succ]

/-! ### Section 2.2: Computability Theory (Definitions 1–2 and Theorem 1) -/

/-- Canonical Gödel encoding of a program `P : Nat.Partrec.Code` as a natural number
(Definition 1, bullet 1). -/
def programEncode (P : Nat.Partrec.Code) : ℕ :=
  Encodable.encode P

/-- Canonical Gödel decoding of a natural number into a program `Nat.Partrec.Code`
(Definition 1, bullet 1). -/
def programDecode (n : ℕ) : Nat.Partrec.Code :=
  Denumerable.ofNat Nat.Partrec.Code n

/-- `programDecode` is a left inverse to `programEncode`. -/
@[simp, grind =]
theorem programDecode_programEncode (P : Nat.Partrec.Code) :
    programDecode (programEncode P) = P :=
  Denumerable.ofNat_encode P

/-- `programEncode` is a left inverse to `programDecode`. -/
@[simp, grind =]
theorem programEncode_programDecode (n : ℕ) :
    programEncode (programDecode n) = n :=
  Denumerable.encode_ofNat n

/-- The Gödel numbering `programEncode` is injective. -/
theorem programEncode_injective : Function.Injective programEncode :=
  Encodable.encode_injective

/-- The Gödel numbering `programEncode` is primitive recursive. -/
theorem primrec_programEncode : Primrec programEncode :=
  Primrec.encode

/-- The Gödel decoding `programDecode` is primitive recursive. -/
theorem primrec_programDecode : Primrec programDecode :=
  Primrec.ofNat Nat.Partrec.Code

/-- Universal partial recursive evaluation of a program `P` on input `x` (Definition 1, bullet 2).
-/
theorem partrec_universalEval :
    Partrec (fun px : Nat.Partrec.Code × ℕ ↦ px.1.eval px.2) :=
  Nat.Partrec.Code.eval_part

/-- **Definition 1 (Universal Program / Interpreter)**: there exists a universal program
`U : Nat.Partrec.Code` such that for every program `P` and input `x : ℕ`,
`U.eval (Nat.pair (programEncode P) x) = P.eval x`. -/
theorem exists_universal_program :
    ∃ U : Nat.Partrec.Code, ∀ P : Nat.Partrec.Code, ∀ x : ℕ,
      U.eval (Nat.pair (programEncode P) x) = P.eval x := by
  have huniv : Partrec (fun n : ℕ ↦ (programDecode n.unpair.1).eval n.unpair.2) :=
    Nat.Partrec.Code.eval_part.comp
      (primrec_programDecode.to_comp.comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  obtain ⟨U, hU⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp huniv)
  refine ⟨U, fun P x ↦ ?_⟩
  have h := congrFun hU (Nat.pair (programEncode P) x)
  simpa [programDecode_programEncode] using h

/-- **Definition 1 (Recursive Enumerability of the Program Set $\mathcal{P}$)**: the set of all
programs `Set.univ : Set Nat.Partrec.Code` is recursively enumerable (`REPred`). -/
theorem rePred_programSet :
    REPred (fun P : Nat.Partrec.Code ↦ P ∈ (Set.univ : Set Nat.Partrec.Code)) :=
  ((Nat.Partrec.Code.const 0).rePred_mem_domSet (α := Nat.Partrec.Code)).of_eq fun _ ↦ by
    simp [Nat.Partrec.Code.eval_const]

/-- **Definition 1 (Halting Notation $P(x)\downarrow$)**: program `P` halts on input `x`. -/
def ProgramHalts (P : Nat.Partrec.Code) (x : ℕ) : Prop :=
  (P.eval x).Dom

/-- Definitional unfolding of `ProgramHalts`. -/
@[simp, grind =]
theorem programHalts_iff {P : Nat.Partrec.Code} {x : ℕ} :
    ProgramHalts P x ↔ (P.eval x).Dom :=
  Iff.rfl

/-- **Definition 1 (Non-Halting Notation $P(x)\uparrow$)**: program `P` does not halt on input `x`.
-/
def ProgramDiverges (P : Nat.Partrec.Code) (x : ℕ) : Prop :=
  ¬ (P.eval x).Dom

/-- Definitional unfolding of `ProgramDiverges`. -/
@[simp, grind =]
theorem programDiverges_iff_not_programHalts {P : Nat.Partrec.Code} {x : ℕ} :
    ProgramDiverges P x ↔ ¬ ProgramHalts P x :=
  Iff.rfl

/-- Double-negation bridge between `ProgramDiverges` and `ProgramHalts`. -/
@[grind =]
theorem not_programDiverges_iff_programHalts {P : Nat.Partrec.Code} {x : ℕ} :
    ¬ ProgramDiverges P x ↔ ProgramHalts P x :=
  Classical.not_not

/-- Positive non-vacuity witness: the constant program `Nat.Partrec.Code.const c` halts on every
input `x`. -/
theorem programHalts_const (c x : ℕ) : ProgramHalts (Nat.Partrec.Code.const c) x := by
  simp [ProgramHalts, Nat.Partrec.Code.eval_const]

/-- Negative non-vacuity witness: there exists a program that diverges on every input `x : ℕ`. -/
theorem exists_programDiverges_all : ∃ P : Nat.Partrec.Code, ∀ x : ℕ, ProgramDiverges P x := by
  obtain ⟨P, hP⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp Partrec.none)
  refine ⟨P, fun x ↦ ?_⟩
  simp [ProgramDiverges, hP]

/-- **Definition 2 (Halting Problem)**: the decision problem `{ (P, x) | P(x)↓ }` of determining,
given a program `P` and input `x`, whether `P` halts on `x`. -/
def HaltingProblem : Set (Nat.Partrec.Code × ℕ) :=
  {px : Nat.Partrec.Code × ℕ | ProgramHalts px.1 px.2}

/-- Membership characterization for `HaltingProblem`. -/
@[simp, grind =]
theorem mem_haltingProblem_iff {px : Nat.Partrec.Code × ℕ} :
    px ∈ HaltingProblem ↔ ProgramHalts px.1 px.2 :=
  Iff.rfl

/-- `HaltingProblem` coincides with `Nat.Partrec.Code.pairedHaltingSet`. -/
theorem haltingProblem_eq_pairedHaltingSet :
    HaltingProblem = Nat.Partrec.Code.pairedHaltingSet := by
  ext px
  simp

/-- `HaltingProblem` is recursively enumerable and one-one complete for `REPred`. -/
theorem isOneOneComplete_haltingProblem :
    REPred.IsOneOneComplete (fun px : Nat.Partrec.Code × ℕ ↦ px ∈ HaltingProblem) := by
  rw [haltingProblem_eq_pairedHaltingSet]
  exact Nat.Partrec.Code.isOneOneComplete_pairedHaltingSet

/-- **Theorem 1 (Turing, 1936)**: the Halting Problem is undecidable. -/
theorem turing_halting_problem_undecidable :
    ¬ ComputablePred (fun px : Nat.Partrec.Code × ℕ ↦ px ∈ HaltingProblem) :=
  isOneOneComplete_haltingProblem.isManyOneComplete.not_computablePred

/-- The complement of the Halting Problem (`ProgramDiverges`) is likewise undecidable. -/
theorem not_computablePred_programDiverges :
    ¬ ComputablePred (fun px : Nat.Partrec.Code × ℕ ↦ ProgramDiverges px.1 px.2) :=
  fun h ↦ turing_halting_problem_undecidable (by simpa using h.not)

/-! ### Section 2.3: Power Series and Effective Convergence
(Definitions 3–9, Theorem 2, Algorithm 1) -/

/-- **Definition 3**: the analytic sum $S(z) = \sum_{n=0}^{\infty} a_n z^n$ of a complex power
series with center $c = 0$ and coefficients `a : ℕ → ℂ`. -/
noncomputable def powerSeriesSum (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a n * z ^ n

/-- Definitional formula for `powerSeriesSum`. -/
theorem powerSeriesSum_def (a : ℕ → ℂ) (z : ℂ) :
    powerSeriesSum a z = ∑' n : ℕ, a n * z ^ n := by
  rfl

/-- At `z = 0`, `powerSeriesSum a 0 = a 0`. -/
@[simp, grind =]
theorem powerSeriesSum_zero (a : ℕ → ℂ) : powerSeriesSum a 0 = a 0 := by
  rw [powerSeriesSum_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- The Cauchy--Hadamard radius of convergence $R \in [0, \infty]$ of the complex power series
$\sum_{n=0}^{\infty} a_n z^n$. -/
noncomputable def powerSeriesRadius (a : ℕ → ℂ) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℂ a).radius

/-- Definitional formula for `powerSeriesRadius`. -/
theorem powerSeriesRadius_def (a : ℕ → ℂ) :
    powerSeriesRadius a = (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  rfl

/-- **Cauchy--Hadamard Radius Formula** (Section 2.3, equation (111)):
$R^{-1} = \limsup_{n \to \infty} |a_n|^{1/n}$. -/
theorem powerSeriesRadius_inv_eq_limsup (a : ℕ → ℂ) :
    (powerSeriesRadius a)⁻¹ =
      Filter.limsup (fun n : ℕ ↦ ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) Filter.atTop := by
  have h := (FormalMultilinearSeries.ofScalars ℂ a).radius_inv_eq_limsup
  have heq : (fun n : ℕ ↦ ((‖FormalMultilinearSeries.ofScalars ℂ a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) :
      ℝ≥0∞)) = fun n : ℕ ↦ ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞) := by
    ext n
    have hnorm : ‖FormalMultilinearSeries.ofScalars ℂ a n‖₊ = ‖a n‖₊ :=
      Subtype.ext (FormalMultilinearSeries.ofScalars_norm ℂ a n)
    rw [hnorm]
  rwa [heq] at h

/-- **Cauchy--Hadamard Radius Formula** (Section 2.3, equation (111)):
$R = (\limsup_{n \to \infty} |a_n|^{1/n})^{-1}$. -/
theorem powerSeriesRadius_eq_inv_limsup (a : ℕ → ℂ) :
    powerSeriesRadius a =
      (Filter.limsup (fun n : ℕ ↦ ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) Filter.atTop)⁻¹ := by
  rw [← powerSeriesRadius_inv_eq_limsup, inv_inv]

/-- **Absolute Convergence Inside the Radius of Convergence** (Section 2.3, line 114):
for $|z| < R$, the power series converges absolutely (`Summable fun n ↦ ‖a n * z ^ n‖`) and
converges in the sense of Definition 4 (`PowerSeriesConvergesAt a z`). -/
theorem summable_norm_of_lt_powerSeriesRadius {a : ℕ → ℂ} {z : ℂ}
    (hz : (‖z‖₊ : ℝ≥0∞) < powerSeriesRadius a) :
    Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  have h0 := (FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow hz
  refine h0.congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, coe_nnNorm]

/-- Convergence of the power series for $|z| < R$ (Section 2.3, line 114). -/
theorem powerSeriesConvergesAt_of_lt_powerSeriesRadius {a : ℕ → ℂ} {z : ℂ}
    (hz : (‖z‖₊ : ℝ≥0∞) < powerSeriesRadius a) :
    PowerSeriesConvergesAt a z :=
  powerSeriesConvergesAt_of_lt_radius hz

/-- **Divergence Outside the Radius of Convergence** (Section 2.3, line 114):
for $|z| > R$, the power series diverges (`¬ PowerSeriesConvergesAt a z`). -/
theorem not_powerSeriesConvergesAt_of_powerSeriesRadius_lt {a : ℕ → ℂ} {z : ℂ}
    (hz : powerSeriesRadius a < (‖z‖₊ : ℝ≥0∞)) :
    ¬ PowerSeriesConvergesAt a z :=
  not_powerSeriesConvergesAt_of_radius_lt hz

/-- **Definition 5**: a function `f : ℕ → ℕ` is computable if and only if there exists a program
`P : Nat.Partrec.Code` that halts on every input `n : ℕ` and outputs `f n`. -/
theorem computable_iff_exists_halting_program {f : ℕ → ℕ} :
    Computable f ↔
      ∃ P : Nat.Partrec.Code, ∀ n : ℕ, ProgramHalts P n ∧ P.eval n = Part.some (f n) := by
  have h1 : Computable f ↔ Partrec (f : ℕ →. ℕ) := Iff.rfl
  rw [h1, Partrec.nat_iff, Nat.Partrec.Code.exists_code]
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun n ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, funext fun n ↦ (hP n).2⟩⟩
  have hn := congrFun hP n
  exact ⟨by simp [ProgramHalts, hn], hn⟩

/-- **Definition 6**: a real number `x : ℝ` is computable if there exists a computable function
`f : ℕ → ℚ` such that `|(f n : ℝ) - x| < 2^{-n}` for all `n : ℕ`. -/
def IsComputableReal (x : ℝ) : Prop :=
  ∃ f : ℕ → ℚ, Computable f ∧ ∀ n : ℕ, |(f n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ))

/-- Definitional characterization of `IsComputableReal`. -/
@[simp, grind =]
theorem isComputableReal_iff {x : ℝ} :
    IsComputableReal x ↔
      ∃ f : ℕ → ℚ, Computable f ∧ ∀ n : ℕ, |(f n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ)) :=
  Iff.rfl

/-- **Equivalence of Definition 6 with `cauchyRepReal.IsComputablePoint`**: a real number `x : ℝ`
satisfies `IsComputableReal x` if and only if `x` is a computable point under the standard Cauchy
representation `cauchyRepReal`. -/
theorem isComputableReal_iff_isComputablePoint_cauchyRepReal {x : ℝ} :
    IsComputableReal x ↔ cauchyRepReal.IsComputablePoint x := by
  refine ⟨fun ⟨f, hf, hbnd⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hseq : IsComputableMap Representation.natRep cauchyRepReal
        (((fun n : ℕ ↦ (f n : ℝ)) : ℕ → ℝ) : ℕ →. ℝ) := by
      refine isComputableMap_nat_cauchyRepReal_iff.mpr ⟨fun n _ ↦ f n,
        (hf.comp Computable.fst).to₂, fun n m ↦ ?_⟩
      rw [sub_self, abs_zero]
      positivity
    exact isComputablePoint_cauchyRepReal_of_effective_limit_lt hseq Computable.id fun M n hMn ↦ by
      have hMn' : M ≤ n := hMn
      rw [abs_sub_comm]
      refine (hbnd n).trans_le ?_
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · have hconst : IsComputableMap Representation.natRep cauchyRepReal
        (((fun _ : ℕ ↦ x) : ℕ → ℝ) : ℕ →. ℝ) :=
      IsComputableMap.const Representation.natRep hx
    obtain ⟨μ, hμ, hbnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hconst
    let f : ℕ → ℚ := fun n ↦ μ 0 (n + 1)
    have hf : Computable f := hμ.comp (Computable.const 0) Computable.succ
    refine ⟨f, hf, fun n ↦ ?_⟩
    rw [abs_sub_comm]
    refine (hbnd 0 (n + 1)).trans_lt ?_
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

/-- **Definition 7** specialized to real sequences: `s : ℕ → ℝ` converges effectively to `L : ℝ`
iff there exists a computable modulus `e : ℕ → ℕ` such that `|s k - L| < 2^{-n}` for all
`k ≥ e n`. -/
theorem effectivelyConvergesTo_real_iff {s : ℕ → ℝ} {L : ℝ} :
    EffectivelyConvergesTo s L ↔
      ∃ e : ℕ → ℕ, Computable e ∧ ∀ n k : ℕ, e n ≤ k → |s k - L| < (2 : ℝ) ^ (-(n : ℤ)) := by
  simp [effectivelyConvergesTo_iff, Real.dist_eq]

/-- **Definition 8** specialized to complex functions: `f : ℕ → ℂ → ℂ` converges effectively
uniformly to `g : ℂ → ℂ` on `D : Set ℂ` iff there exists a computable modulus `e : ℕ → ℕ` such that
`‖f k z - g z‖ < 2^{-n}` for all `n : ℕ`, `k ≥ e n`, and `z ∈ D`. -/
theorem effectivelyUniformlyConvergesOn_complex_iff {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {D : Set ℂ} :
    EffectivelyUniformlyConvergesOn f g D ↔
      ∃ e : ℕ → ℕ, Computable e ∧
        ∀ n k : ℕ, e n ≤ k → ∀ z ∈ D, ‖f k z - g z‖ < (2 : ℝ) ^ (-(n : ℤ)) := by
  simp [effectivelyUniformlyConvergesOn_iff, dist_eq_norm]

/-- **Definition 9 (Effectively Computable Power Series on a Domain $D$)**: a complex power series
with coefficients `a : ℕ → ℂ` is effectively computable on `D : Set ℂ` if its coefficients form a
`(Representation.natRep, cauchyRepComplex)`-computable sequence and its partial sums converge
effectively uniformly to `powerSeriesSum a` on every compact subset `K ⊆ D`. -/
def IsEffectivelyComputablePowerSeriesOn (a : ℕ → ℂ) (D : Set ℂ) : Prop :=
  IsComputableMap Representation.natRep cauchyRepComplex (a : ℕ →. ℂ) ∧
    ∀ K : Set ℂ, K ⊆ D → IsCompact K →
      EffectivelyUniformlyConvergesOn (powerSeriesPartialSum a) (powerSeriesSum a) K

/-- Pointwise convergence-rate bound matching Algorithm 1 (`EffectivePartialSum`): `N : ℕ → ℝ → ℕ`
bounds the truncation index required for accuracy `2^{-m}` on any compact subset `K ⊆ D` in terms of
`m` and `sSup ((fun z : ℂ ↦ ‖z‖) '' K)`. -/
def HasDiskConvergenceRate (a : ℕ → ℂ) (D : Set ℂ) (N : ℕ → ℝ → ℕ) : Prop :=
  ∀ m : ℕ, ∀ K : Set ℂ, K ⊆ D → IsCompact K →
    ∀ k : ℕ, N m (sSup ((fun z : ℂ ↦ ‖z‖) '' K)) ≤ k →
      ∀ z ∈ K, ‖powerSeriesPartialSum a k z - powerSeriesSum a z‖ < (2 : ℝ) ^ (-(m : ℤ))

/-- Uniformly computable convergence rate on rational closed subdisks (Definition 9(3)):
`N : ℕ × ℚ →. ℕ` is partial recursive (`Partrec N`) and halts on every `(m, q)` with `0 ≤ q` and
`Metric.closedBall 0 q ⊆ D`, outputting a truncation index `k₀` ensuring accuracy `2^{-m}`
throughout `Metric.closedBall 0 q` (and hence on every compact `K ⊆ D` with
`∀ z ∈ K, ‖z‖ ≤ q`). -/
def HasComputableRatDiskConvergenceRate (a : ℕ → ℂ) (D : Set ℂ) (N : ℕ × ℚ →. ℕ) : Prop :=
  Partrec N ∧
    ∀ m : ℕ, ∀ q : ℚ, 0 ≤ q → Metric.closedBall (0 : ℂ) (q : ℝ) ⊆ D →
      ∃ k₀ : ℕ, k₀ ∈ N (m, q) ∧
        ∀ k : ℕ, k₀ ≤ k → ∀ z : ℂ, ‖z‖ ≤ (q : ℝ) →
          ‖powerSeriesPartialSum a k z - powerSeriesSum a z‖ < (2 : ℝ) ^ (-(m : ℤ))

/-- **Theorem 2 (Effective Convergence Criterion)**: a power series
$S(z) = \sum_{n=0}^{\infty} a_n z^n$ with computable coefficients converges effectively on the disk
$|z| < R$ (in the sense of `IsEffectivelyComputablePowerSeriesOn a (Metric.ball 0 R)` and effective
uniform convergence on every closed subdisk `Metric.closedBall 0 r` with `0 ≤ r < R`) whenever
there exists a function `M : ℕ → ℕ` such that `‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + 2^{-k}` for all
`n ≥ M k` (`1 ≤ n`). -/
theorem theorem2_effective_convergence_criterion {a : ℕ → ℂ} {R : ℝ} {M : ℕ → ℕ}
    (ha : IsComputableMap Representation.natRep cauchyRepComplex (a : ℕ →. ℂ))
    (hR : 0 < R)
    (hM : ∀ k n : ℕ, M k ≤ n → 1 ≤ n →
      ‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + (2 : ℝ) ^ (-(k : ℤ))) :
    IsEffectivelyComputablePowerSeriesOn a (Metric.ball (0 : ℂ) R) ∧
      ∀ r : ℝ, 0 ≤ r → r < R →
        EffectivelyUniformlyConvergesOn (powerSeriesPartialSum a) (powerSeriesSum a)
          (Metric.closedBall (0 : ℂ) r) :=
  ⟨⟨ha, fun _ hKD hK ↦ effective_powerSeries_uniformConvergence_of_isCompact hR hK hKD hM⟩,
    fun _ hr0 hrR ↦ effective_powerSeries_uniformConvergence_closedBall hr0 hrR hM⟩

/-- Non-vacuity and existence of a disk convergence rate `HasDiskConvergenceRate` under
Theorem 2. -/
theorem theorem2_hasDiskConvergenceRate {a : ℕ → ℂ} {R : ℝ} {M : ℕ → ℕ}
    (hM : ∀ k n : ℕ, M k ≤ n → 1 ≤ n →
      ‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + (2 : ℝ) ^ (-(k : ℤ))) :
    ∃ N : ℕ → ℝ → ℕ, HasDiskConvergenceRate a (Metric.ball (0 : ℂ) R) N := by
  classical
  let N : ℕ → ℝ → ℕ := fun m r ↦
    if h : 0 ≤ r ∧ r < R then
      (effectivelyUniformlyConvergesOn_iff.mp
        (effective_powerSeries_uniformConvergence_closedBall h.1 h.2 hM)).choose m
    else 0
  refine ⟨N, fun m K hKD hK k hk z hz ↦ ?_⟩
  have hKne : K.Nonempty := ⟨z, hz⟩
  obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hsup_eq : sSup ((fun w : ℂ ↦ ‖w‖) '' K) = ‖z₀‖ :=
    IsGreatest.csSup_eq ⟨⟨z₀, hz₀K, rfl⟩, by rintro _ ⟨w, hwK, rfl⟩; exact hz₀max hwK⟩
  have hr0 : 0 ≤ ‖z₀‖ := norm_nonneg z₀
  have hrR : ‖z₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hKD hz₀K
  have hspec := (effectivelyUniformlyConvergesOn_iff.mp
    (effective_powerSeries_uniformConvergence_closedBall hr0 hrR hM)).choose_spec.2
  have hk' : (effectivelyUniformlyConvergesOn_iff.mp
      (effective_powerSeries_uniformConvergence_closedBall hr0 hrR hM)).choose m ≤ k := by
    simpa [N, hsup_eq, hr0, hrR] using hk
  have hzball : z ∈ Metric.closedBall (0 : ℂ) ‖z₀‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz₀max hz
  simpa [dist_eq_norm, powerSeriesSum_def] using hspec m k hk' z hzball

private lemma bernoulli_one_add_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 + (n : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * (δ * δ) := by positivity
    linarith

private def RatGoodTuple (p : (ℚ × ℚ) × (ℕ × ℕ)) : Prop :=
  (0 : ℚ) < p.1.2 ∧
    p.1.1 < 1 ∧
    1 ≤ p.2.1 ∧
    (1 + (p.2.1 : ℚ)⁻¹) * p.1.1 ≤ 1 ∧
    (1 : ℚ) < (1 - p.1.1) * (2 : ℚ) ^ p.2.2

private lemma computablePred_ratGoodTuple : ComputablePred RatGoodTuple := by
  have hρ : Computable (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦ p.1.1) :=
    Computable.fst.comp Computable.fst
  have hrl : Computable (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦ p.1.2) :=
    Computable.snd.comp Computable.fst
  have hd : Computable (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦ p.2.1) :=
    Computable.fst.comp Computable.snd
  have hm₀ : Computable (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦ p.2.2) :=
    Computable.snd.comp Computable.snd
  have hc1 : ComputablePred (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦ (0 : ℚ) < p.1.2) :=
    (computablePred_rat_lt.decide.comp ((Computable.const (0 : ℚ)).pair hrl)).computablePred
  have hc2 : ComputablePred (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦ p.1.1 < 1) :=
    (computablePred_rat_lt.decide.comp (hρ.pair (Computable.const (1 : ℚ)))).computablePred
  have hc3 : ComputablePred (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦ 1 ≤ p.2.1) :=
    ((PrimrecRel.comp Primrec.nat_le (Primrec.const 1) Primrec.id).computablePred.decide.comp
      hd).computablePred
  have hc4 : ComputablePred (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦ (1 + (p.2.1 : ℚ)⁻¹) * p.1.1 ≤ 1) :=
    (computablePred_rat_le.decide.comp
      ((computable_rat_mul.comp
        (computable_rat_add.comp (Computable.const (1 : ℚ))
          (computable_rat_inv.comp (computable_rat_ofNat.comp hd))) hρ).pair
        (Computable.const (1 : ℚ)))).computablePred
  have hc5 : ComputablePred (fun p : (ℚ × ℚ) × (ℕ × ℕ) ↦
      (1 : ℚ) < (1 - p.1.1) * (2 : ℚ) ^ p.2.2) :=
    (computablePred_rat_lt.decide.comp
      ((Computable.const (1 : ℚ)).pair
        (computable_rat_mul.comp
          (computable_rat_sub.comp (Computable.const (1 : ℚ)) hρ)
          (computable_rat_pow.comp (Computable.const (2 : ℚ)) hm₀)))).computablePred
  exact hc1.and (hc2.and (hc3.and (hc4.and hc5)))

private def unpack4 (w : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((w.unpair.1, w.unpair.2.unpair.1), (w.unpair.2.unpair.2.unpair.1, w.unpair.2.unpair.2.unpair.2))

private lemma computable_unpack4 : Computable unpack4 := by
  have h1 : Computable (fun w : ℕ ↦ w.unpair.1) := Computable.fst.comp Computable.unpair
  have hrest1 : Computable (fun w : ℕ ↦ w.unpair.2) := Computable.snd.comp Computable.unpair
  have h2 : Computable (fun w : ℕ ↦ w.unpair.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp hrest1)
  have hrest2 : Computable (fun w : ℕ ↦ w.unpair.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp hrest1)
  have h3 : Computable (fun w : ℕ ↦ w.unpair.2.unpair.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp hrest2)
  have h4 : Computable (fun w : ℕ ↦ w.unpair.2.unpair.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp hrest2)
  exact (h1.pair h2).pair (h3.pair h4)

/-- **Theorem 2 (Uniformly Computable Rational-Radius Convergence Rate, Definition 9(3))**:
when `R > 0` is a computable real number and `M : ℕ → ℕ` is computable, there exists a partial
recursive function `N : ℕ × ℚ →. ℕ` satisfying `HasComputableRatDiskConvergenceRate` on
`Metric.ball (0 : ℂ) R`. -/
theorem theorem2_exists_computable_rat_convergence_rate {a : ℕ → ℂ} {R : ℝ} {M : ℕ → ℕ}
    (hR : 0 < R) (hR_comp : cauchyRepReal.IsComputablePoint R)
    (hM_comp : Computable M)
    (hM : ∀ k n : ℕ, M k ≤ n → 1 ≤ n →
      ‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + (2 : ℝ) ^ (-(k : ℤ))) :
    ∃ N : ℕ × ℚ →. ℕ, HasComputableRatDiskConvergenceRate a (Metric.ball (0 : ℂ) R) N := by
  classical
  obtain ⟨rApprox, hrApprox_comp, hrApprox⟩ :=
    isComputableReal_iff_isComputablePoint_cauchyRepReal.mpr hR_comp
  let rLower : ℕ → ℚ := fun ℓ ↦ rApprox ℓ - ((2 : ℚ)⁻¹) ^ ℓ
  have hrLower_comp : Computable rLower :=
    computable_rat_sub.comp hrApprox_comp
      (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.id)
  have hrLower_lt : ∀ ℓ : ℕ, (rLower ℓ : ℝ) < R := by
    intro ℓ
    have h := (abs_sub_lt_iff.mp (hrApprox ℓ)).1
    have hz : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2⁻¹ : ℝ)) ^ ℓ := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    dsimp [rLower]
    push_cast
    linarith
  let mkTuple : ℚ × ℕ → (ℚ × ℚ) × (ℕ × ℕ) := fun qw ↦
    let u := unpack4 qw.2
    let rl := rLower u.1.1
    ((qw.1 * (rl⁻¹ + ((2 : ℚ)⁻¹) ^ u.1.2), rl), u.2)
  have hmkTuple : Computable mkTuple := by
    have hu : Computable (fun qw : ℚ × ℕ ↦ unpack4 qw.2) := computable_unpack4.comp Computable.snd
    have hrl : Computable (fun qw : ℚ × ℕ ↦ rLower (unpack4 qw.2).1.1) :=
      hrLower_comp.comp (Computable.fst.comp (Computable.fst.comp hu))
    have hk₀ : Computable (fun qw : ℚ × ℕ ↦ (unpack4 qw.2).1.2) :=
      Computable.snd.comp (Computable.fst.comp hu)
    have hρ : Computable (fun qw : ℚ × ℕ ↦
        qw.1 * ((rLower (unpack4 qw.2).1.1)⁻¹ + ((2 : ℚ)⁻¹) ^ (unpack4 qw.2).1.2)) :=
      computable_rat_mul.comp Computable.fst
        (computable_rat_add.comp (computable_rat_inv.comp hrl)
          (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hk₀))
    exact (hρ.pair hrl).pair (Computable.snd.comp hu)
  let good : ℚ → ℕ → Bool := fun q w ↦ decide (RatGoodTuple (mkTuple (q, w)))
  have hgood_comp : Computable₂ good :=
    (computablePred_ratGoodTuple.decide.comp hmkTuple).to₂
  let findW : ℚ →. ℕ := fun q ↦ Nat.rfind (fun w ↦ Part.some (good q w))
  have hfindW : Partrec findW := Partrec.rfind hgood_comp
  let outFun : ℕ × ℕ → ℕ := fun mw ↦
    let u := unpack4 mw.2
    max (M u.1.2) 1 + u.2.1 * (mw.1 + (u.2.2 + 1))
  have hout_comp : Computable outFun := by
    have hu : Computable (fun mw : ℕ × ℕ ↦ unpack4 mw.2) := computable_unpack4.comp Computable.snd
    have hk₀ : Computable (fun mw : ℕ × ℕ ↦ (unpack4 mw.2).1.2) :=
      Computable.snd.comp (Computable.fst.comp hu)
    have hd : Computable (fun mw : ℕ × ℕ ↦ (unpack4 mw.2).2.1) :=
      Computable.fst.comp (Computable.snd.comp hu)
    have hm₀ : Computable (fun mw : ℕ × ℕ ↦ (unpack4 mw.2).2.2) :=
      Computable.snd.comp (Computable.snd.comp hu)
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_max.to_comp.comp (hM_comp.comp hk₀) (Computable.const 1))
      (Primrec.nat_mul.to_comp.comp hd
        (Primrec.nat_add.to_comp.comp Computable.fst
          (Primrec.nat_add.to_comp.comp hm₀ (Computable.const 1))))
  let N : ℕ × ℚ →. ℕ := fun mq ↦ (findW mq.2).bind (fun w ↦ Part.some (outFun (mq.1, w)))
  have hN_partrec : Partrec N := by
    have hstep : Computable₂ (fun mq : ℕ × ℚ ↦ fun w : ℕ ↦ outFun (mq.1, w)) :=
      (hout_comp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
    exact Partrec.bind (hfindW.comp Computable.snd) hstep
  refine ⟨N, hN_partrec, fun m q hq0 hqsub ↦ ?_⟩
  have hq0R : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
  have hqR : (q : ℝ) < R := by
    have hmem : ((q : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (q : ℝ) := by
      simp [Metric.mem_closedBall, dist_zero_right, abs_of_nonneg hq0R]
    have hball := hqsub hmem
    simpa [Metric.mem_ball, dist_zero_right, abs_of_nonneg hq0R] using hball
  have hex_good : ∃ w : ℕ, good q w = true := by
    have htend2 : Filter.Tendsto (fun ℓ : ℕ ↦ ((2⁻¹ : ℝ)) ^ ℓ) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hgapR : 0 < (R - (q : ℝ)) / 2 := by linarith
    obtain ⟨ℓ, hℓ⟩ := (htend2.eventually (gt_mem_nhds hgapR)).exists
    have hrl_gt : (q : ℝ) < (rLower ℓ : ℝ) := by
      have h := (abs_sub_lt_iff.mp (hrApprox ℓ)).2
      have hz : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2⁻¹ : ℝ)) ^ ℓ := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      dsimp [rLower]
      push_cast
      linarith
    have hrl_pos : (0 : ℚ) < rLower ℓ := by exact_mod_cast hq0R.trans_lt hrl_gt
    have hex_k₀ : ∃ k₀ : ℕ, ((q * ((rLower ℓ)⁻¹ + ((2 : ℚ)⁻¹) ^ k₀) : ℚ) : ℝ) < 1 := by
      rcases eq_or_lt_of_le hq0 with rfl | hqpos
      · exact ⟨0, by simp⟩
      · have hqpos' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
        have hrl_pos' : (0 : ℝ) < (rLower ℓ : ℝ) := by exact_mod_cast hrl_pos
        have hq_div_lt : (q : ℝ) * (rLower ℓ : ℝ)⁻¹ < 1 := by
          rw [mul_inv_lt_iff₀ hrl_pos', one_mul]
          exact hrl_gt
        have hgap : 0 < (1 - (q : ℝ) * (rLower ℓ : ℝ)⁻¹) / (q : ℝ) :=
          div_pos (by linarith) hqpos'
        obtain ⟨k₀, hk₀⟩ := (htend2.eventually (gt_mem_nhds hgap)).exists
        refine ⟨k₀, ?_⟩
        push_cast
        have hmul : (q : ℝ) * ((2⁻¹ : ℝ)) ^ k₀ < 1 - (q : ℝ) * (rLower ℓ : ℝ)⁻¹ :=
          (lt_div_iff₀' hqpos').mp hk₀
        linarith
    obtain ⟨k₀, hk₀⟩ := hex_k₀
    set ρq : ℚ := q * ((rLower ℓ)⁻¹ + ((2 : ℚ)⁻¹) ^ k₀)
    have hρ_nonneg : 0 ≤ (ρq : ℝ) := by
      dsimp [ρq]
      have h2 : (0 : ℝ) < (rLower ℓ : ℝ) := by exact_mod_cast hrl_pos
      push_cast
      positivity
    obtain ⟨d, hd1, hd_le⟩ : ∃ d : ℕ, 1 ≤ d ∧ (1 + ((d : ℚ) : ℝ)⁻¹) * (ρq : ℝ) ≤ 1 := by
      rcases eq_or_lt_of_le hρ_nonneg with hρ0 | hρpos
      · refine ⟨1, le_rfl, ?_⟩
        rw [← hρ0, mul_zero]
        norm_num
      · have hδ : 0 < 1 / (ρq : ℝ) - 1 := by
          rw [sub_pos, one_lt_div hρpos]
          exact hk₀
        obtain ⟨B, hB⟩ := exists_nat_one_div_lt hδ
        refine ⟨B + 1, Nat.succ_le_succ (Nat.zero_le B), ?_⟩
        have hle : 1 + ((B + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / (ρq : ℝ) := by
          rw [← one_div]
          push_cast
          linarith
        have hmul := mul_le_mul_of_nonneg_right hle hρpos.le
        rwa [one_div_mul_cancel hρpos.ne'] at hmul
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (1 - (ρq : ℝ)))
    have h1ρ : 0 < 1 - (ρq : ℝ) := sub_pos.mpr hk₀
    have hm₀_lt : 1 < (1 - (ρq : ℝ)) * (2 : ℝ) ^ m₀ := by
      have hpow : 1 / (1 - (ρq : ℝ)) < (2 : ℝ) ^ m₀ :=
        hm₀.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)
      have hmul := mul_lt_mul_of_pos_left hpow h1ρ
      rwa [mul_one_div_cancel h1ρ.ne'] at hmul
    refine ⟨Nat.pair ℓ (Nat.pair k₀ (Nat.pair d m₀)), ?_⟩
    simp only [good, decide_eq_true_eq, RatGoodTuple, mkTuple, unpack4, Nat.unpair_pair]
    refine ⟨hrl_pos, ?_, hd1, ?_, ?_⟩
    · exact_mod_cast hk₀
    · exact_mod_cast hd_le
    · exact_mod_cast hm₀_lt
  have hdom : (findW q).Dom := Nat.rfind_dom.mpr
    (by obtain ⟨w, hw⟩ := hex_good; exact ⟨w, Part.mem_some_iff.mpr hw.symm, fun {_} _ ↦ trivial⟩)
  let w : ℕ := (findW q).get hdom
  have hw_mem : w ∈ findW q := Part.get_mem hdom
  have hw_good : RatGoodTuple (mkTuple (q, w)) := by
    have hspec := (Nat.mem_rfind.mp hw_mem).1
    have hg : good q w = true := by simpa using hspec
    exact of_decide_eq_true hg
  refine ⟨outFun (m, w), Part.mem_bind_iff.mpr ⟨w, hw_mem, Part.mem_some _⟩, fun k hk z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · have hz0 : z = 0 := norm_le_zero_iff.mp (by simpa using hz)
    subst hz0
    rw [powerSeriesPartialSum_at_zero, powerSeriesSum_zero, sub_self, norm_zero]
    positivity
  · obtain ⟨hrl_pos, hρ_lt1, hd1, hd_le, hm₀_lt⟩ := hw_good
    set ℓ := w.unpair.1
    set k₀ := w.unpair.2.unpair.1
    set d := w.unpair.2.unpair.2.unpair.1
    set m₀ := w.unpair.2.unpair.2.unpair.2
    set ρq : ℚ := q * ((rLower ℓ)⁻¹ + ((2 : ℚ)⁻¹) ^ k₀)
    set ρ : ℝ := (ρq : ℝ)
    have hrl_pos' : (0 : ℝ) < (rLower ℓ : ℝ) := by exact_mod_cast hrl_pos
    have hqpos' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have hρ0 : 0 < ρ := by
      dsimp [ρ, ρq]
      push_cast
      positivity
    have hρ1 : ρ < 1 := by
      have hcast : (ρq : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr hρ_lt1
      simpa [ρ] using hcast
    have hinv_le : 1 / R ≤ (rLower ℓ : ℝ)⁻¹ := by
      rw [one_div]
      exact (inv_lt_inv₀ hR hrl_pos').mpr (hrLower_lt ℓ) |>.le
    let N₀ : ℕ := max (M k₀) 1
    have hterm_le : ∀ n : ℕ, N₀ ≤ n → ‖a n * z ^ n‖ ≤ ρ ^ n := by
      intro n hn
      have hMn : M k₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hroot := (hM k₀ n hMn hn1).le
      have han_eq : (‖a n‖ ^ (1 / (n : ℝ))) ^ n = ‖a n‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (a n)),
          one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      have han_le : ‖a n‖ ≤ ((rLower ℓ : ℝ)⁻¹ + ((2⁻¹ : ℝ)) ^ k₀) ^ n := by
        rw [← han_eq]
        refine pow_le_pow_left₀ (by positivity) (hroot.trans ?_) n
        rw [zpow_neg, zpow_natCast, inv_pow]
        linarith
      calc
        ‖a n * z ^ n‖ = ‖a n‖ * ‖z‖ ^ n := by rw [norm_mul, norm_pow]
        _ ≤ ((rLower ℓ : ℝ)⁻¹ + ((2⁻¹ : ℝ)) ^ k₀) ^ n * (q : ℝ) ^ n :=
          mul_le_mul han_le (pow_le_pow_left₀ (norm_nonneg z) hz n)
            (pow_nonneg (norm_nonneg z) n) (by positivity)
        _ = ρ ^ n := by
          dsimp [ρ, ρq]
          push_cast
          rw [← mul_pow, mul_comm]
    have hgeom : Summable (fun n : ℕ ↦ ρ ^ n) :=
      summable_geometric_of_lt_one hρ0.le hρ1
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
      rw [← summable_nat_add_iff N₀]
      refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _)
        (fun i ↦ hterm_le (i + N₀) (Nat.le_add_left N₀ i))
        ((summable_nat_add_iff N₀).mpr hgeom)
    have hsum : Summable (fun n : ℕ ↦ a n * z ^ n) := hnorm_sum.of_norm
    have htail_eq : ‖powerSeriesPartialSum a k z - powerSeriesSum a z‖ =
        ‖∑' i : ℕ, a (i + (k + 1)) * z ^ (i + (k + 1))‖ := by
      rw [norm_sub_rev, powerSeriesSum_def, powerSeriesPartialSum_def]
      have hsplit := hsum.sum_add_tsum_nat_add (k + 1)
      have hsub : (∑' n : ℕ, a n * z ^ n) - ∑ n ∈ Finset.range (k + 1), a n * z ^ n =
          ∑' i : ℕ, a (i + (k + 1)) * z ^ (i + (k + 1)) := by
        rw [← hsplit, add_sub_cancel_left]
      rw [hsub]
    have hk_eq : N₀ + d * (m + (m₀ + 1)) ≤ k := by
      simpa only [outFun, unpack4, N₀, k₀, d, m₀] using hk
    have hkN₀ : N₀ ≤ k := le_trans (Nat.le_add_right N₀ _) hk_eq
    have htail_le : ‖∑' i : ℕ, a (i + (k + 1)) * z ^ (i + (k + 1))‖ ≤
        ρ ^ (k + 1) / (1 - ρ) := by
      have hs1 : Summable (fun i : ℕ ↦ ‖a (i + (k + 1)) * z ^ (i + (k + 1))‖) :=
        (summable_nat_add_iff (k + 1)).mpr hnorm_sum
      have hs2 : Summable (fun i : ℕ ↦ ρ ^ (i + (k + 1))) :=
        (summable_nat_add_iff (k + 1)).mpr hgeom
      have h1 := (norm_tsum_le_tsum_norm hs1).trans
        (hs1.tsum_le_tsum (fun i ↦ hterm_le (i + (k + 1)) (by omega)) hs2)
      have h2 : (∑' i : ℕ, ρ ^ (i + (k + 1))) = ρ ^ (k + 1) / (1 - ρ) := by
        have hrewrite : (fun i : ℕ ↦ ρ ^ (i + (k + 1))) = fun i : ℕ ↦ ρ ^ (k + 1) * ρ ^ i := by
          ext i
          rw [add_comm, pow_add]
        rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1, div_eq_mul_inv]
      exact h1.trans_eq h2
    have hd1' : 1 ≤ d := by simpa [mkTuple, unpack4, d] using hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have htwo_le : (2 : ℝ) ≤ (1 + (d : ℝ)⁻¹) ^ d := by
      have hbern := bernoulli_one_add_le_pow (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹) d
      rw [mul_inv_cancel₀ hd_pos.ne'] at hbern
      linarith
    have hρd : ρ ^ d ≤ 2⁻¹ := by
      have h1 : 2 * ρ ^ d ≤ (1 + (d : ℝ)⁻¹) ^ d * ρ ^ d :=
        mul_le_mul_of_nonneg_right htwo_le (pow_nonneg hρ0.le d)
      have h2 : (1 + (d : ℝ)⁻¹) ^ d * ρ ^ d ≤ 1 := by
        rw [← mul_pow]
        have hd_le' : (1 + (d : ℝ)⁻¹) * ρ ≤ 1 := by
          have hcast : (((1 + (d : ℚ)⁻¹) * ρq : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hd_le
          simpa [ρ] using hcast
        exact pow_le_one₀ (by positivity) hd_le'
      linarith
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hm₀_pow : 1 / (1 - ρ) < (2 : ℝ) ^ m₀ := by
      have hm₀' : (1 : ℝ) < (1 - ρ) * (2 : ℝ) ^ m₀ := by
        have hcast : ((1 : ℚ) : ℝ) < (((1 - ρq) * (2 : ℚ) ^ m₀ : ℚ) : ℝ) := Rat.cast_lt.mpr hm₀_lt
        simpa [ρ] using hcast
      exact (div_lt_iff₀' h1ρ).mpr hm₀'
    have hmk : d * (m + (m₀ + 1)) ≤ k + 1 := by omega
    have hpow_le : ρ ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) := by
      calc
        ρ ^ (k + 1) ≤ ρ ^ (d * (m + (m₀ + 1))) := pow_le_pow_of_le_one hρ0.le hρ1.le hmk
        _ = (ρ ^ d) ^ (m + (m₀ + 1)) := by rw [pow_mul]
        _ ≤ (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) :=
          pow_le_pow_left₀ (pow_nonneg hρ0.le d) hρd (m + (m₀ + 1))
    have hdiv : ρ ^ (k + 1) / (1 - ρ) < (2 : ℝ) ^ (-(m : ℤ)) := by
      have h1 : ρ ^ (k + 1) / (1 - ρ) ≤ (1 / (1 - ρ)) * (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) := by
        rw [div_eq_inv_mul, one_div]
        exact mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr h1ρ.le)
      have h2 : (1 / (1 - ρ)) * (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) <
          (2 : ℝ) ^ m₀ * (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) :=
        mul_lt_mul_of_pos_right hm₀_pow (by positivity)
      have h3 : (2 : ℝ) ^ m₀ * (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) = (2⁻¹ : ℝ) ^ (m + 1) := by
        have hsplit : (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) = (2⁻¹ : ℝ) ^ m₀ * (2⁻¹ : ℝ) ^ (m + 1) := by
          rw [show m + (m₀ + 1) = m₀ + (m + 1) by omega, pow_add]
        rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow,
          one_mul]
      have h4 : (2⁻¹ : ℝ) ^ (m + 1) < (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ]
        have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ m := by positivity
        linarith
      exact (h1.trans_lt h2).trans (h3.trans_lt h4)
    rw [htail_eq]
    exact htail_le.trans_lt hdiv

/-- **Algorithm 1 (`EffectivePartialSum`)**: given point `z : ℂ`, precision exponent `m : ℕ`,
coefficient sequence `a : ℕ → ℂ`, and convergence-rate function `N : ℕ → ℝ → ℕ`, computes the
truncated partial sum $\sum_{n=0}^{N(m, |z|)} a_n z^n$. -/
noncomputable def effectivePartialSum (z : ℂ) (m : ℕ) (a : ℕ → ℂ) (N : ℕ → ℝ → ℕ) : ℂ :=
  powerSeriesPartialSum a (N m ‖z‖) z

/-- Definitional formula for `effectivePartialSum`. -/
@[simp, grind =]
theorem effectivePartialSum_def (z : ℂ) (m : ℕ) (a : ℕ → ℂ) (N : ℕ → ℝ → ℕ) :
    effectivePartialSum z m a N = powerSeriesPartialSum a (N m ‖z‖) z := by
  rfl

/-- **Correctness Guarantee of Algorithm 1** (line 178): whenever `N` satisfies the
convergence-rate bound on `D` and `z ∈ D`, the output of `effectivePartialSum z m a N` approximates
`powerSeriesSum a z` to within `2^{-m}`. -/
theorem norm_effectivePartialSum_sub_powerSeriesSum_lt {a : ℕ → ℂ} {D : Set ℂ} {N : ℕ → ℝ → ℕ}
    (hN : HasDiskConvergenceRate a D N) {z : ℂ} (hz : z ∈ D) (m : ℕ) :
    ‖effectivePartialSum z m a N - powerSeriesSum a z‖ < (2 : ℝ) ^ (-(m : ℤ)) := by
  have hKsub : ({z} : Set ℂ) ⊆ D := Set.singleton_subset_iff.mpr hz
  have hKcomp : IsCompact ({z} : Set ℂ) := isCompact_singleton
  have hsup : sSup ((fun w : ℂ ↦ ‖w‖) '' ({z} : Set ℂ)) = ‖z‖ := by
    simp
  have hbound := hN m {z} hKsub hKcomp (N m ‖z‖) (le_of_eq (by rw [hsup])) z (Set.mem_singleton z)
  simpa [effectivePartialSum_def] using hbound

end Papers.arxiv_2509_16270

end
