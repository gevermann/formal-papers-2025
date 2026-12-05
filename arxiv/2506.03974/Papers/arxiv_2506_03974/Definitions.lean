module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.OneDimSubdifferential
public import PaperLib.Optimization.VariationalAnalysis.OriginConjugate
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Core Definitions and Functional Properties for $\ell_0$-Penalized Optimization

Foundational definitions, blanket assumptions, key biconjugate parameters, and elementary
variational properties for the generic branch-and-bound framework of Elvira, Guyard, and Herzet
(`arXiv:2506.03974`, "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with
Supplementary Material").

## Main declarations

- **Core penalty, regularizer, and biconjugate**: `l0Norm`, `l0Norm_def`, `l0Norm_zero`,
  `l0Norm_of_ne_zero`, `l0Norm_neg`, `l0Norm_nonneg`, `l0Norm_ne_bot`, `l0Norm_ne_top`,
  `l0Norm_le_one`, `lowerSemicontinuous_l0Norm`, `regFun`, `regFun_def`, `regFun_apply`,
  `regFun_zero`, `regFun_of_ne_zero`, `le_regFun`, `regFun_le_add_const`, `biconjugate`,
  `biconjugate_def`, `biconjugate_apply`.
- **Blanket assumptions**: `DataFitAssumptions`, `dataFitAssumptions_def`, `dataFitAssumptions_iff`,
  `DataFitAssumptions.ne_bot`, `DataFitAssumptions.lowerSemicontinuous`,
  `DataFitAssumptions.convex_epigraph`, `DataFitAssumptions.bddBelow`,
  `DataFitAssumptions.zero_mem_interior_dom`, `DataFitAssumptions.differentiableOn_interior_dom`,
  `DataFitAssumptions.zero_ne_top`, `DataFitAssumptions.isProperPotential`,
  `DataFitAssumptions.inGamma0`, `IsZeroMinimized`, `isZeroMinimized_def`, `isZeroMinimized_iff`,
  `IsZeroMinimized.apply_zero`, `IsZeroMinimized.nonneg`, `IsZeroMinimized.ne_bot`,
  `IsZeroMinimized.exists_pos_ne_top`, `IsZeroMinimized.isProperPotential`,
  `IsZeroMinimized.inGamma0`.
- **Key biconjugate parameters**: `pertDomBound`, `pertDomBound_def`, `pertSlopeEReal`,
  `pertSlopeEReal_def`, `pertSlope`, `pertSlope_def`, `pertLimit`, `pertLimit_def`,
  `pertLimit_eq_iSup`, `pertLimit_eq_top`, `pertRightSlope`, `pertRightSlope_def`,
  `pertRightSlope_eq_iSup`, `pertRightSlope_eq_top`.
- **Properties of $g$, $g^\star$, $g^{\star\star}$, $h^\star$, and $h^{\star\star}$**:
  `regFun_zero_of_isZeroMinimized`, `regFun_nonneg_of_isZeroMinimized`,
  `lowerSemicontinuous_regFun`, `even_regFun`, `biconjugate_zero_of_isMinZero`,
  `biconjugate_nonneg_of_isMinZero`, `fenchelConjugate_h_zero`, `fenchelConjugate_h_nonneg`,
  `biconjugate_h_zero`, `biconjugate_h_nonneg`, `fenchelConjugate_regFun_zero`,
  `fenchelConjugate_regFun_nonneg`, `biconjugate_regFun_zero`, `biconjugate_regFun_nonneg`,
  `isProperPotential_of_isMinZero`, `isProperPotential_regFun`,
  `isProperPotential_fenchelConjugate_h`, `isProperPotential_biconjugate_h`,
  `isProperPotential_fenchelConjugate_regFun`, `isProperPotential_biconjugate_regFun`,
  `zero_mem_subdifferential_of_isMinZero`, `nonneg_of_mem_subdifferential_pos`,
  `iInf_subdifferential_nonneg_of_isMinZero`, `zero_mem_subdifferential_h`,
  `iInf_subdifferential_nonneg_h`, `zero_mem_subdifferential_regFun`,
  `iInf_subdifferential_nonneg_regFun`, `zero_mem_subdifferential_fenchelConjugate_h`,
  `iInf_subdifferential_nonneg_fenchelConjugate_h`, `zero_mem_subdifferential_biconjugate_h`,
  `iInf_subdifferential_nonneg_biconjugate_h`, `zero_mem_subdifferential_fenchelConjugate_regFun`,
  `iInf_subdifferential_nonneg_fenchelConjugate_regFun`,
  `zero_mem_subdifferential_biconjugate_regFun`, `iInf_subdifferential_nonneg_biconjugate_regFun`,
  `inGamma0_fenchelConjugate_of_isMinZero`, `inGamma0_fenchelConjugate_h`,
  `inGamma0_biconjugate_h`, `inGamma0_fenchelConjugate_regFun`, `inGamma0_biconjugate_regFun`,
  `exists_pos_mem_dom_fenchelConjugate_h`, `exists_pos_Icc_subset_dom_fenchelConjugate_h`,
  `continuousOn_h`, `continuousOn_fenchelConjugate_h`, `continuousOn_biconjugate_h`,
  `continuousOn_fenchelConjugate_regFun`, `continuousOn_biconjugate_regFun`,
  `monotoneOn_nonneg_h`, `strictMonoOn_pos_h`, `monotoneOn_nonneg_fenchelConjugate_h`,
  `strictMonoOn_pos_fenchelConjugate_h`, `monotoneOn_nonneg_biconjugate_h`,
  `strictMonoOn_pos_biconjugate_h`, `monotoneOn_nonneg_fenchelConjugate_regFun`,
  `strictMonoOn_pos_fenchelConjugate_regFun`, `monotoneOn_nonneg_biconjugate_regFun`,
  `strictMonoOn_pos_biconjugate_regFun`, `even_fenchelConjugate_h`, `even_biconjugate_h`,
  `even_fenchelConjugate_regFun`, `even_biconjugate_regFun`.

## Source correspondence

- `sections/introduction.tex`:
  `\label{assumption:f}`,
  `\label{eq:pertrightlope}`.
- `sections/notations.tex`:
  conjugate, biconjugate, effective domain, subdifferential, and continuity conventions.
- `sections/proofs-property-fun.tex`:
  `\label{lemma:g-even-nonneg}`, `\label{cor:even}`.
- `sections/proofs-property-param.tex`:
  `\label{eq:domb}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2506_03974

/-! ### Core definitions: $\ell_0$-norm, regularizer, and biconjugate -/

section CoreDefs

/-- The scalar $\ell_0$-penalty $\|x\|_0$, equal to `0` at `0` and `1` elsewhere. -/
noncomputable def l0Norm (x : ℝ) : EReal :=
  if x = 0 then 0 else 1

/-- Definitional unfolding of `l0Norm`. -/
theorem l0Norm_def (x : ℝ) : l0Norm x = if x = 0 then 0 else 1 := rfl

/-- The scalar $\ell_0$-penalty vanishes at `0`. -/
@[simp, grind =] theorem l0Norm_zero : l0Norm 0 = 0 := by
  simp [l0Norm_def]

/-- The scalar $\ell_0$-penalty equals `1` at any nonzero real number. -/
@[simp] theorem l0Norm_of_ne_zero {x : ℝ} (hx : x ≠ 0) : l0Norm x = 1 := by
  simp [l0Norm_def, hx]

/-- Symmetry of the scalar $\ell_0$-penalty: $\|-x\|_0 = \|x\|_0$. -/
@[simp] theorem l0Norm_neg (x : ℝ) : l0Norm (-x) = l0Norm x := by
  by_cases hx : x = 0 <;> simp [l0Norm_def, hx]

/-- Nonnegativity of the scalar $\ell_0$-penalty. -/
theorem l0Norm_nonneg (x : ℝ) : 0 ≤ l0Norm x := by
  by_cases hx : x = 0 <;> simp [hx]

/-- The scalar $\ell_0$-penalty never takes the value $-\infty$. -/
@[simp] theorem l0Norm_ne_bot (x : ℝ) : l0Norm x ≠ ⊥ := by
  by_cases hx : x = 0 <;> simp [hx, ← EReal.coe_one]

/-- The scalar $\ell_0$-penalty never takes the value $+\infty$. -/
@[simp] theorem l0Norm_ne_top (x : ℝ) : l0Norm x ≠ ⊤ := by
  by_cases hx : x = 0 <;> simp [hx, ← EReal.coe_one]

/-- Upper bound $\|x\|_0 \le 1$ on the scalar $\ell_0$-penalty. -/
theorem l0Norm_le_one (x : ℝ) : l0Norm x ≤ 1 := by
  by_cases hx : x = 0 <;> simp [hx]

/-- The scalar $\ell_0$-penalty $x \mapsto \|x\|_0$ is lower semicontinuous on $\mathbb{R}$. -/
theorem lowerSemicontinuous_l0Norm : LowerSemicontinuous l0Norm := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases le_or_gt (1 : EReal) a with ha1 | ha1
  · have huniv : l0Norm ⁻¹' Set.Iic a = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (l0Norm_le_one x).trans ha1
    rw [huniv]
    exact isClosed_univ
  · rcases le_or_gt (0 : EReal) a with ha0 | ha0
    · have hzero : l0Norm ⁻¹' Set.Iic a = {0} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff]
        constructor
        · intro hx
          by_contra hx0
          rw [l0Norm_of_ne_zero hx0] at hx
          exact not_le_of_gt ha1 hx
        · rintro rfl
          simpa using ha0
      rw [hzero]
      exact isClosed_singleton
    · have hempty : l0Norm ⁻¹' Set.Iic a = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact ha0.trans_le (l0Norm_nonneg x)
      rw [hempty]
      exact isClosed_empty

/-- The sparsity-inducing scalar regularizer $g(x) = \lambda \|x\|_0 + h(x)$. -/
noncomputable def regFun (h : ℝ → EReal) (lam x : ℝ) : EReal :=
  (lam : EReal) * l0Norm x + h x

/-- Definitional unfolding of `regFun`. -/
theorem regFun_def (h : ℝ → EReal) (lam x : ℝ) :
    regFun h lam x = (lam : EReal) * l0Norm x + h x := rfl

/-- Pointwise evaluation of `regFun`. -/
@[simp] theorem regFun_apply (h : ℝ → EReal) (lam x : ℝ) :
    regFun h lam x = (lam : EReal) * l0Norm x + h x := rfl

/-- At `x = 0`, `regFun h lam 0` coincides with `h 0`. -/
theorem regFun_zero (h : ℝ → EReal) (lam : ℝ) :
    regFun h lam 0 = h 0 := by
  simp [regFun_apply]

/-- At any nonzero point `x ≠ 0`, `regFun h lam x = lam + h x`. -/
theorem regFun_of_ne_zero (h : ℝ → EReal) (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    regFun h lam x = (lam : EReal) + h x := by
  simp [regFun_apply, hx]

/-- For $\lambda \ge 0$, the perturbation $h$ minorizes $g(x) = \lambda \|x\|_0 + h(x)$. -/
theorem le_regFun {h : ℝ → EReal} {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    h x ≤ regFun h lam x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [regFun_of_ne_zero h lam hx]
    simpa using add_le_add_left (EReal.coe_nonneg.2 hlam) (h x)

/-- For $\lambda \ge 0$, $g(x) \le h(x) + \lambda$ everywhere on $\mathbb{R}$. -/
theorem regFun_le_add_const {h : ℝ → EReal} {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    regFun h lam x ≤ h x + (lam : EReal) := by
  by_cases hx : x = 0
  · subst hx
    simpa using add_le_add_right (EReal.coe_nonneg.2 hlam) (h 0)
  · rw [regFun_of_ne_zero h lam hx, add_comm]

/-- The Legendre–Fenchel biconjugate $\varphi^{\star\star}$ of a one-dimensional extended-real
function $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$. -/
noncomputable def biconjugate (φ : ℝ → EReal) (x : ℝ) : EReal :=
  TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) φ) x

/-- Definitional unfolding of `biconjugate`. -/
theorem biconjugate_def (φ : ℝ → EReal) :
    biconjugate φ =
      TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) φ) := rfl

/-- Pointwise evaluation of `biconjugate`. -/
@[simp] theorem biconjugate_apply (φ : ℝ → EReal) (x : ℝ) :
    biconjugate φ x =
      TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) φ) x := rfl

end CoreDefs

/-! ### Blanket assumptions on the data-fitting term and perturbation -/

section Assumptions

/-- Blanket assumptions on the data-fitting term $f : \mathbb{R}^m \to \mathbb{R} \cup \{+\infty\}$:
`f` never takes $-\infty$, is lower semicontinuous, has convex epigraph, is bounded below, has `0`
in the interior of its effective domain, and is differentiable on the interior of its effective
domain. -/
def DataFitAssumptions {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) : Prop :=
  (∀ w, f w ≠ ⊥) ∧
  LowerSemicontinuous f ∧
  Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
  (∃ C : ℝ, ∀ w, (C : EReal) ≤ f w) ∧
  (0 : EuclideanSpace ℝ (Fin m)) ∈ interior {w | f w ≠ ⊤} ∧
  DifferentiableOn ℝ (fun w ↦ (f w).toReal) (interior {w | f w ≠ ⊤})

/-- Definitional unfolding of `DataFitAssumptions`. -/
theorem dataFitAssumptions_def {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EReal) :
    DataFitAssumptions f =
      ((∀ w, f w ≠ ⊥) ∧
      LowerSemicontinuous f ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      (∃ C : ℝ, ∀ w, (C : EReal) ≤ f w) ∧
      (0 : EuclideanSpace ℝ (Fin m)) ∈ interior {w | f w ≠ ⊤} ∧
      DifferentiableOn ℝ (fun w ↦ (f w).toReal) (interior {w | f w ≠ ⊤})) := rfl

/-- Logical equivalence characterizing `DataFitAssumptions`. -/
@[simp, grind =] theorem dataFitAssumptions_iff {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EReal) :
    DataFitAssumptions f ↔
      (∀ w, f w ≠ ⊥) ∧
      LowerSemicontinuous f ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      (∃ C : ℝ, ∀ w, (C : EReal) ≤ f w) ∧
      (0 : EuclideanSpace ℝ (Fin m)) ∈ interior {w | f w ≠ ⊤} ∧
      DifferentiableOn ℝ (fun w ↦ (f w).toReal) (interior {w | f w ≠ ⊤}) := Iff.rfl

/-- Under `DataFitAssumptions`, `f` never takes the value $-\infty$. -/
theorem DataFitAssumptions.ne_bot {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : DataFitAssumptions f) (w : EuclideanSpace ℝ (Fin m)) : f w ≠ ⊥ :=
  hf.1 w

/-- Under `DataFitAssumptions`, `f` is lower semicontinuous. -/
theorem DataFitAssumptions.lowerSemicontinuous {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : DataFitAssumptions f) : LowerSemicontinuous f :=
  hf.2.1

/-- Under `DataFitAssumptions`, `f` has convex real epigraph. -/
theorem DataFitAssumptions.convex_epigraph {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : DataFitAssumptions f) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  hf.2.2.1

/-- Under `DataFitAssumptions`, `f` is bounded below by a real constant. -/
theorem DataFitAssumptions.bddBelow {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : DataFitAssumptions f) : ∃ C : ℝ, ∀ w, (C : EReal) ≤ f w :=
  hf.2.2.2.1

/-- Under `DataFitAssumptions`, `0` belongs to the interior of the effective domain of `f`. -/
theorem DataFitAssumptions.zero_mem_interior_dom {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : DataFitAssumptions f) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ interior {w | f w ≠ ⊤} :=
  hf.2.2.2.2.1

/-- Under `DataFitAssumptions`, the real restriction of `f` is differentiable on the interior of
the effective domain of `f`. -/
theorem DataFitAssumptions.differentiableOn_interior_dom {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EReal} (hf : DataFitAssumptions f) :
    DifferentiableOn ℝ (fun w ↦ (f w).toReal) (interior {w | f w ≠ ⊤}) :=
  hf.2.2.2.2.2

/-- Under `DataFitAssumptions`, `f 0 ≠ ⊤`. -/
theorem DataFitAssumptions.zero_ne_top {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : DataFitAssumptions f) : f 0 ≠ ⊤ :=
  interior_subset hf.zero_mem_interior_dom

/-- Under `DataFitAssumptions`, `f` is a proper potential. -/
theorem DataFitAssumptions.isProperPotential {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : DataFitAssumptions f) : VariationalAnalysis.IsProperPotential f :=
  ⟨hf.ne_bot, 0, hf.zero_ne_top⟩

/-- Under `DataFitAssumptions`, `f` belongs to $\Gamma_0(\mathbb{R}^m)$. -/
theorem DataFitAssumptions.inGamma0 {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EReal}
    (hf : DataFitAssumptions f) : VariationalAnalysis.InGamma0 f :=
  ⟨hf.isProperPotential, hf.lowerSemicontinuous, hf.convex_epigraph⟩

/-- Origin-minimization and positive-domain non-degeneracy hypothesis on the perturbation
$h : \mathbb{R} \to \overline{\mathbb{R}}$: $h(x) \ge h(0) = 0$ for all $x \in \mathbb{R}$, and
$\mathrm{dom}\,h \cap (0, +\infty) \ne \emptyset$. -/
def IsZeroMinimized (h : ℝ → EReal) : Prop :=
  h 0 = 0 ∧ (∀ x, 0 ≤ h x) ∧ (∃ x : ℝ, 0 < x ∧ h x ≠ ⊤)

/-- Definitional unfolding of `IsZeroMinimized`. -/
theorem isZeroMinimized_def (h : ℝ → EReal) :
    IsZeroMinimized h = (h 0 = 0 ∧ (∀ x, 0 ≤ h x) ∧ (∃ x : ℝ, 0 < x ∧ h x ≠ ⊤)) := rfl

/-- Logical equivalence characterizing `IsZeroMinimized`. -/
@[simp, grind =] theorem isZeroMinimized_iff (h : ℝ → EReal) :
    IsZeroMinimized h ↔ h 0 = 0 ∧ (∀ x, 0 ≤ h x) ∧ (∃ x : ℝ, 0 < x ∧ h x ≠ ⊤) := Iff.rfl

/-- Under `IsZeroMinimized`, `h 0 = 0`. -/
theorem IsZeroMinimized.apply_zero {h : ℝ → EReal} (hh : IsZeroMinimized h) : h 0 = 0 :=
  hh.1

/-- Under `IsZeroMinimized`, `h x ≥ 0` for all `x : ℝ`. -/
theorem IsZeroMinimized.nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h) (x : ℝ) : 0 ≤ h x :=
  hh.2.1 x

/-- Under `IsZeroMinimized`, `h` never takes the value $-\infty$. -/
theorem IsZeroMinimized.ne_bot {h : ℝ → EReal} (hh : IsZeroMinimized h) (x : ℝ) : h x ≠ ⊥ :=
  fun hb ↦ absurd (hb ▸ hh.nonneg x) (not_le_of_gt (EReal.bot_lt_coe 0))

/-- Under `IsZeroMinimized`, there exists a strictly positive point in `dom h`. -/
theorem IsZeroMinimized.exists_pos_ne_top {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    ∃ x : ℝ, 0 < x ∧ h x ≠ ⊤ :=
  hh.2.2

/-- Under `IsZeroMinimized`, `h` is a proper potential. -/
theorem IsZeroMinimized.isProperPotential {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    VariationalAnalysis.IsProperPotential h :=
  ⟨hh.ne_bot, 0, by simp [hh.apply_zero]⟩

/-- Under `IsZeroMinimized` together with lower semicontinuity and epigraph convexity, `h` belongs
to $\Gamma_0(\mathbb{R})$. -/
theorem IsZeroMinimized.inGamma0 {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    VariationalAnalysis.InGamma0 h :=
  ⟨hh.isProperPotential, hlsc, hconv⟩

end Assumptions

/-! ### Key biconjugate parameters $\beta$, $\tau$, $\mu$, and $\kappa$ -/

section Parameters

/-- Upper bound $\beta = \sup \{z \in \mathbb{R}_+ \mid z \in \mathrm{dom}\, h^\star\}$ of the
nonnegative effective domain of $h^\star$. -/
noncomputable def pertDomBound (h : ℝ → EReal) : EReal :=
  ⨆ (v : ℝ) (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤), (v : EReal)

/-- Definitional unfolding of `pertDomBound`. -/
theorem pertDomBound_def (h : ℝ → EReal) :
    pertDomBound h =
      ⨆ (v : ℝ) (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤), (v : EReal) := rfl

/-- Extended-real slope parameter
$\tau_{\overline{\mathbb{R}}} = \sup \{z \in \mathbb{R}_+ \mid h^\star(z) \le \lambda\}$. -/
noncomputable def pertSlopeEReal (h : ℝ → EReal) (lam : ℝ) : EReal :=
  ⨆ (v : ℝ) (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h v ≤ (lam : EReal)), (v : EReal)

/-- Definitional unfolding of `pertSlopeEReal`. -/
theorem pertSlopeEReal_def (h : ℝ → EReal) (lam : ℝ) :
    pertSlopeEReal h lam =
      ⨆ (v : ℝ) (_ : 0 ≤ v ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h v ≤ (lam : EReal)),
        (v : EReal) := rfl

/-- Real slope parameter $\tau = \mathrm{re}(\sup \{z \in \mathbb{R}_+ \mid h^\star(z) \le
\lambda\})$. -/
noncomputable def pertSlope (h : ℝ → EReal) (lam : ℝ) : ℝ := (pertSlopeEReal h lam).toReal

/-- Definitional unfolding of `pertSlope`. -/
theorem pertSlope_def (h : ℝ → EReal) (lam : ℝ) :
    pertSlope h lam = (pertSlopeEReal h lam).toReal := rfl

/-- Breakpoint parameter
$\mu = \sup \{z \in \mathbb{R}_+ \mid z \in \partial h^\star(\tau)\}$ if
$\partial h^\star(\tau) \ne \emptyset$, and $+\infty$ otherwise. -/
noncomputable def pertLimit (h : ℝ → EReal) (lam : ℝ) : EReal := by
  classical
  exact if
      (TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h)
        (pertSlope h lam)).Nonempty
    then ⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ v ∈ TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertSlope h lam)), (v : EReal)
    else ⊤

/-- Definitional unfolding of `pertLimit`. -/
theorem pertLimit_def (h : ℝ → EReal) (lam : ℝ) :
    pertLimit h lam =
      (by
        classical
        exact if
            (TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h)
              (pertSlope h lam)).Nonempty
          then ⨆ (v : ℝ)
            (_ : 0 ≤ v ∧ v ∈ TauCeti.subdifferential (innerₗ ℝ)
              (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertSlope h lam)), (v : EReal)
          else ⊤) := rfl

/-- Evaluation of `pertLimit` when $\partial h^\star(\tau)$ is nonempty. -/
theorem pertLimit_eq_iSup {h : ℝ → EReal} {lam : ℝ}
    (hne : (TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertSlope h lam)).Nonempty) :
    pertLimit h lam = ⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ v ∈ TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertSlope h lam)), (v : EReal) := by
  rw [pertLimit_def]
  classical
  split_ifs
  rfl

/-- Evaluation of `pertLimit` when $\partial h^\star(\tau)$ is empty. -/
theorem pertLimit_eq_top {h : ℝ → EReal} {lam : ℝ}
    (hempty : ¬ (TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) h) (pertSlope h lam)).Nonempty) :
    pertLimit h lam = ⊤ := by
  rw [pertLimit_def]
  classical
  split_ifs
  rfl

/-- Right-slope parameter
$\kappa = \sup \{z \in \mathbb{R}_+ \mid z \in \partial h(\mu)\}$ if $\mu < +\infty$, and
$+\infty$ otherwise. -/
noncomputable def pertRightSlope (h : ℝ → EReal) (lam : ℝ) : EReal :=
  if pertLimit h lam < ⊤
    then ⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ v ∈ TauCeti.subdifferential (innerₗ ℝ) h (pertLimit h lam).toReal),
      (v : EReal)
    else ⊤

/-- Definitional unfolding of `pertRightSlope`. -/
theorem pertRightSlope_def (h : ℝ → EReal) (lam : ℝ) :
    pertRightSlope h lam =
      (if pertLimit h lam < ⊤
        then ⨆ (v : ℝ)
          (_ : 0 ≤ v ∧ v ∈ TauCeti.subdifferential (innerₗ ℝ) h (pertLimit h lam).toReal),
          (v : EReal)
        else ⊤) := rfl

/-- Evaluation of `pertRightSlope` when $\mu < +\infty$. -/
theorem pertRightSlope_eq_iSup {h : ℝ → EReal} {lam : ℝ} (hmu : pertLimit h lam < ⊤) :
    pertRightSlope h lam = ⨆ (v : ℝ)
      (_ : 0 ≤ v ∧ v ∈ TauCeti.subdifferential (innerₗ ℝ) h (pertLimit h lam).toReal),
      (v : EReal) := by
  rw [pertRightSlope_def]
  split_ifs
  rfl

/-- Evaluation of `pertRightSlope` when $\mu = +\infty$. -/
theorem pertRightSlope_eq_top {h : ℝ → EReal} {lam : ℝ} (hmu : pertLimit h lam = ⊤) :
    pertRightSlope h lam = ⊤ := by
  rw [pertRightSlope_def, hmu]
  simp

end Parameters

/-! ### Properties of $g$, $g^\star$, $g^{\star\star}$, $h^\star$, and $h^{\star\star}$ -/

section FunctionProperties

/-- Under `IsZeroMinimized`, the regularizer $g(x) = \lambda \|x\|_0 + h(x)$ vanishes at `0`. -/
theorem regFun_zero_of_isZeroMinimized {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam : ℝ) :
    regFun h lam 0 = 0 := by
  simp [hh.apply_zero]

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, the regularizer $g$ is nonnegative everywhere. -/
theorem regFun_nonneg_of_isZeroMinimized {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : ℝ) : 0 ≤ regFun h lam x :=
  (hh.nonneg x).trans (le_regFun hlam x)

private lemma lowerSemicontinuous_const_mul_l0Norm {lam : ℝ} (hlam : 0 ≤ lam) :
    LowerSemicontinuous (fun x : ℝ ↦ (lam : EReal) * l0Norm x) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · convert (continuous_const (y := (0 : EReal))).lowerSemicontinuous using 1
    ext x
    simp
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    rcases le_or_gt (lam : EReal) a with hla | hla
    · have huniv : (fun x : ℝ ↦ (lam : EReal) * l0Norm x) ⁻¹' Set.Iic a = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        by_cases hx : x = 0
        · simp only [hx, l0Norm_zero, mul_zero]
          exact (EReal.coe_nonneg.2 hlam).trans hla
        · simpa [hx] using hla
      rw [huniv]
      exact isClosed_univ
    · rcases le_or_gt (0 : EReal) a with ha0 | ha0
      · have hzero : (fun x : ℝ ↦ (lam : EReal) * l0Norm x) ⁻¹' Set.Iic a = {0} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff]
          constructor
          · intro hx
            by_contra hx0
            simp only [l0Norm_of_ne_zero hx0, mul_one] at hx
            exact not_le_of_gt hla hx
          · rintro rfl
            simpa using ha0
        rw [hzero]
        exact isClosed_singleton
      · have hempty : (fun x : ℝ ↦ (lam : EReal) * l0Norm x) ⁻¹' Set.Iic a = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
          exact ha0.trans_le (mul_nonneg (EReal.coe_nonneg.2 hlam) (l0Norm_nonneg x))
        rw [hempty]
        exact isClosed_empty

/-- For $\lambda \ge 0$ and lower semicontinuous $h$, the regularizer
$g(x) = \lambda \|x\|_0 + h(x)$ is lower semicontinuous on $\mathbb{R}$. -/
theorem lowerSemicontinuous_regFun {h : ℝ → EReal} (hh : LowerSemicontinuous h) {lam : ℝ}
    (hlam : 0 ≤ lam) : LowerSemicontinuous (regFun h lam) := by
  have h1 := lowerSemicontinuous_const_mul_l0Norm hlam
  refine h1.add' hh fun x ↦ ?_
  have hne_top : (lam : EReal) * l0Norm x ≠ ⊤ := by by_cases hx : x = 0 <;> simp [hx]
  have hne_bot : (lam : EReal) * l0Norm x ≠ ⊥ := by by_cases hx : x = 0 <;> simp [hx]
  exact EReal.continuousAt_add (.inl hne_top) (.inl hne_bot)

/-- If $h$ is even, then $g(x) = \lambda \|x\|_0 + h(x)$ is even for every $\lambda$. -/
theorem even_regFun {h : ℝ → EReal} (hh : Function.Even h) (lam : ℝ) :
    Function.Even (regFun h lam) := fun x ↦ by
  simp only [regFun_apply, l0Norm_neg, hh x]

/-- If $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ satisfies $\varphi(0) = 0$ and
$\varphi \ge 0$ everywhere, then its biconjugate vanishes at `0`. -/
theorem biconjugate_zero_of_isMinZero {φ : ℝ → EReal} (h0 : φ 0 = 0) (hnonneg : ∀ x, 0 ≤ φ x) :
    biconjugate φ 0 = 0 := by
  rw [biconjugate_apply]
  exact PaperLib.VariationalAnalysis.fenchelConjugate_zero_of_isMinZero (innerₗ ℝ)
    (PaperLib.VariationalAnalysis.fenchelConjugate_zero_of_isMinZero (innerₗ ℝ) h0 hnonneg)
    (PaperLib.VariationalAnalysis.fenchelConjugate_nonneg_of_isMinZero (innerₗ ℝ) h0)

/-- If $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ satisfies $\varphi(0) = 0$ and
$\varphi \ge 0$ everywhere, then its biconjugate is nonnegative everywhere. -/
theorem biconjugate_nonneg_of_isMinZero {φ : ℝ → EReal} (h0 : φ 0 = 0) (hnonneg : ∀ x, 0 ≤ φ x)
    (x : ℝ) : 0 ≤ biconjugate φ x := by
  rw [biconjugate_apply]
  exact PaperLib.VariationalAnalysis.fenchelConjugate_nonneg_of_isMinZero (innerₗ ℝ)
    (PaperLib.VariationalAnalysis.fenchelConjugate_zero_of_isMinZero (innerₗ ℝ) h0 hnonneg) x

/-- Under `IsZeroMinimized`, the conjugate $h^\star$ vanishes at `0`. -/
theorem fenchelConjugate_h_zero {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    TauCeti.fenchelConjugate (innerₗ ℝ) h 0 = 0 :=
  PaperLib.VariationalAnalysis.fenchelConjugate_zero_of_isMinZero (innerₗ ℝ)
    hh.apply_zero hh.nonneg

/-- Under `IsZeroMinimized`, the conjugate $h^\star$ is nonnegative everywhere. -/
theorem fenchelConjugate_h_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h) (z : ℝ) :
    0 ≤ TauCeti.fenchelConjugate (innerₗ ℝ) h z :=
  PaperLib.VariationalAnalysis.fenchelConjugate_nonneg_of_isMinZero (innerₗ ℝ)
    hh.apply_zero z

/-- Under `IsZeroMinimized`, the biconjugate $h^{\star\star}$ vanishes at `0`. -/
theorem biconjugate_h_zero {h : ℝ → EReal} (hh : IsZeroMinimized h) : biconjugate h 0 = 0 :=
  biconjugate_zero_of_isMinZero hh.apply_zero hh.nonneg

/-- Under `IsZeroMinimized`, the biconjugate $h^{\star\star}$ is nonnegative everywhere. -/
theorem biconjugate_h_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h) (x : ℝ) :
    0 ≤ biconjugate h x :=
  biconjugate_nonneg_of_isMinZero hh.apply_zero hh.nonneg x

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, the conjugate $g^\star$ vanishes at `0`. -/
theorem fenchelConjugate_regFun_zero {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ}
    (hlam : 0 ≤ lam) : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) 0 = 0 :=
  PaperLib.VariationalAnalysis.fenchelConjugate_zero_of_isMinZero (innerₗ ℝ)
    (regFun_zero_of_isZeroMinimized hh lam) (regFun_nonneg_of_isZeroMinimized hh hlam)

/-- Under `IsZeroMinimized`, the conjugate $g^\star$ is nonnegative everywhere. -/
theorem fenchelConjugate_regFun_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h) (lam z : ℝ) :
    0 ≤ TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) z :=
  PaperLib.VariationalAnalysis.fenchelConjugate_nonneg_of_isMinZero (innerₗ ℝ)
    (regFun_zero_of_isZeroMinimized hh lam) z

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $g^{\star\star}(0) = 0$. -/
theorem biconjugate_regFun_zero {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ}
    (hlam : 0 ≤ lam) : biconjugate (regFun h lam) 0 = 0 :=
  biconjugate_zero_of_isMinZero (regFun_zero_of_isZeroMinimized hh lam)
    (regFun_nonneg_of_isZeroMinimized hh hlam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, the biconjugate $g^{\star\star}$ is nonnegative
everywhere. -/
theorem biconjugate_regFun_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : ℝ) : 0 ≤ biconjugate (regFun h lam) x :=
  biconjugate_nonneg_of_isMinZero (regFun_zero_of_isZeroMinimized hh lam)
    (regFun_nonneg_of_isZeroMinimized hh hlam) x

/-- Any extended-real function $\omega : \mathbb{R} \to \overline{\mathbb{R}}$ with $\omega(0) = 0$
and $\omega \ge 0$ everywhere is a proper potential. -/
theorem isProperPotential_of_isMinZero {ω : ℝ → EReal} (h0 : ω 0 = 0)
    (hnonneg : ∀ x, 0 ≤ ω x) : VariationalAnalysis.IsProperPotential ω := by
  refine ⟨fun x hb ↦ absurd (hb ▸ hnonneg x) (not_le_of_gt (EReal.bot_lt_coe 0)), 0, ?_⟩
  simp [h0]

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $g$ is a proper potential. -/
theorem isProperPotential_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ}
    (hlam : 0 ≤ lam) : VariationalAnalysis.IsProperPotential (regFun h lam) :=
  isProperPotential_of_isMinZero (regFun_zero_of_isZeroMinimized hh lam)
    (regFun_nonneg_of_isZeroMinimized hh hlam)

/-- Under `IsZeroMinimized`, $h^\star$ is a proper potential. -/
theorem isProperPotential_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    VariationalAnalysis.IsProperPotential (TauCeti.fenchelConjugate (innerₗ ℝ) h) :=
  isProperPotential_of_isMinZero (fenchelConjugate_h_zero hh) (fenchelConjugate_h_nonneg hh)

/-- Under `IsZeroMinimized`, $h^{\star\star}$ is a proper potential. -/
theorem isProperPotential_biconjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    VariationalAnalysis.IsProperPotential (biconjugate h) :=
  isProperPotential_of_isMinZero (biconjugate_h_zero hh) (biconjugate_h_nonneg hh)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $g^\star$ is a proper potential. -/
theorem isProperPotential_fenchelConjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    VariationalAnalysis.IsProperPotential (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) :=
  isProperPotential_of_isMinZero (fenchelConjugate_regFun_zero hh hlam)
    (fenchelConjugate_regFun_nonneg hh lam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $g^{\star\star}$ is a proper potential. -/
theorem isProperPotential_biconjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h) {lam : ℝ}
    (hlam : 0 ≤ lam) : VariationalAnalysis.IsProperPotential (biconjugate (regFun h lam)) :=
  isProperPotential_of_isMinZero (biconjugate_regFun_zero hh hlam)
    (biconjugate_regFun_nonneg hh hlam)

/-- Fermat's rule at the origin: if $\omega : \mathbb{R} \to \overline{\mathbb{R}}$ satisfies
$\omega(0) = 0$ and $\omega \ge 0$ everywhere, then $0 \in \partial \omega(0)$. -/
theorem zero_mem_subdifferential_of_isMinZero {ω : ℝ → EReal} (h0 : ω 0 = 0)
    (hnonneg : ∀ y, 0 ≤ ω y) :
    (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) ω 0 := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨by simp [h0], by simp [h0], fun x' ↦ ?_⟩
  simpa [h0] using hnonneg x'

/-- If $\omega : \mathbb{R} \to \overline{\mathbb{R}}$ satisfies $\omega(0) = 0$ and
$\omega \ge 0$ everywhere, then every subgradient of $\omega$ at any $x > 0$ is nonnegative. -/
theorem nonneg_of_mem_subdifferential_pos {ω : ℝ → EReal} (h0 : ω 0 = 0)
    (hnonneg : ∀ y, 0 ≤ ω y) {x v : ℝ} (hx : 0 < x)
    (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) ω x) :
    0 ≤ v := by
  have hle :=
    TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hv (x' := 0) (by simp [h0])
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, h0, EReal.toReal_zero] at hle
  have hwx : 0 ≤ (ω x).toReal := EReal.toReal_nonneg (hnonneg x)
  have hxv : 0 ≤ x * v := by linarith
  exact nonneg_of_mul_nonneg_right hxv hx

/-- If $\omega : \mathbb{R} \to \overline{\mathbb{R}}$ satisfies $\omega(0) = 0$ and
$\omega \ge 0$ everywhere, then $\inf \partial \omega(x) \ge 0$ in $\overline{\mathbb{R}}$ for all
$x > 0$. -/
theorem iInf_subdifferential_nonneg_of_isMinZero {ω : ℝ → EReal} (h0 : ω 0 = 0)
    (hnonneg : ∀ y, 0 ≤ ω y) {x : ℝ} (hx : 0 < x) :
    (0 : EReal) ≤ ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ) ω x), (v : EReal) :=
  le_iInf₂ fun _ hv ↦
    EReal.coe_nonneg.2 (nonneg_of_mem_subdifferential_pos h0 hnonneg hx hv)

/-- Under `IsZeroMinimized`, $0 \in \partial h(0)$. -/
theorem zero_mem_subdifferential_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) h 0 :=
  zero_mem_subdifferential_of_isMinZero hh.apply_zero hh.nonneg

/-- Under `IsZeroMinimized`, $\inf \partial h(x) \ge 0$ for all $x > 0$. -/
theorem iInf_subdifferential_nonneg_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {x : ℝ} (hx : 0 < x) :
    (0 : EReal) ≤ ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ) h x), (v : EReal) :=
  iInf_subdifferential_nonneg_of_isMinZero hh.apply_zero hh.nonneg hx

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $0 \in \partial g(0)$. -/
theorem zero_mem_subdifferential_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (regFun h lam) 0 :=
  zero_mem_subdifferential_of_isMinZero (regFun_zero_of_isZeroMinimized hh lam)
    (regFun_nonneg_of_isZeroMinimized hh hlam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $\inf \partial g(x) \ge 0$ for all $x > 0$. -/
theorem iInf_subdifferential_nonneg_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    (0 : EReal) ≤
      ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ) (regFun h lam) x), (v : EReal) :=
  iInf_subdifferential_nonneg_of_isMinZero (regFun_zero_of_isZeroMinimized hh lam)
    (regFun_nonneg_of_isZeroMinimized hh hlam) hx

/-- Under `IsZeroMinimized`, $0 \in \partial h^\star(0)$. -/
theorem zero_mem_subdifferential_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) 0 :=
  zero_mem_subdifferential_of_isMinZero (fenchelConjugate_h_zero hh) (fenchelConjugate_h_nonneg hh)

/-- Under `IsZeroMinimized`, $\inf \partial h^\star(z) \ge 0$ for all $z > 0$. -/
theorem iInf_subdifferential_nonneg_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {z : ℝ} (hz : 0 < z) :
    (0 : EReal) ≤
      ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) h) z), (v : EReal) :=
  iInf_subdifferential_nonneg_of_isMinZero (fenchelConjugate_h_zero hh)
    (fenchelConjugate_h_nonneg hh) hz

/-- Under `IsZeroMinimized`, $0 \in \partial h^{\star\star}(0)$. -/
theorem zero_mem_subdifferential_biconjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (biconjugate h) 0 :=
  zero_mem_subdifferential_of_isMinZero (biconjugate_h_zero hh) (biconjugate_h_nonneg hh)

/-- Under `IsZeroMinimized`, $\inf \partial h^{\star\star}(x) \ge 0$ for all $x > 0$. -/
theorem iInf_subdifferential_nonneg_biconjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {x : ℝ} (hx : 0 < x) :
    (0 : EReal) ≤
      ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ) (biconjugate h) x), (v : EReal) :=
  iInf_subdifferential_nonneg_of_isMinZero (biconjugate_h_zero hh) (biconjugate_h_nonneg hh) hx

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $0 \in \partial g^\star(0)$. -/
theorem zero_mem_subdifferential_fenchelConjugate_regFun {h : ℝ → EReal}
    (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam) :
    (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) 0 :=
  zero_mem_subdifferential_of_isMinZero (fenchelConjugate_regFun_zero hh hlam)
    (fenchelConjugate_regFun_nonneg hh lam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $\inf \partial g^\star(z) \ge 0$ for all $z > 0$.
-/
theorem iInf_subdifferential_nonneg_fenchelConjugate_regFun {h : ℝ → EReal}
    (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam) {z : ℝ} (hz : 0 < z) :
    (0 : EReal) ≤
      ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) z), (v : EReal) :=
  iInf_subdifferential_nonneg_of_isMinZero (fenchelConjugate_regFun_zero hh hlam)
    (fenchelConjugate_regFun_nonneg hh lam) hz

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $0 \in \partial g^{\star\star}(0)$. -/
theorem zero_mem_subdifferential_biconjugate_regFun {h : ℝ → EReal}
    (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam) :
    (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (biconjugate (regFun h lam)) 0 :=
  zero_mem_subdifferential_of_isMinZero (biconjugate_regFun_zero hh hlam)
    (biconjugate_regFun_nonneg hh hlam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $\inf \partial g^{\star\star}(x) \ge 0$ for all
$x > 0$. -/
theorem iInf_subdifferential_nonneg_biconjugate_regFun {h : ℝ → EReal}
    (hh : IsZeroMinimized h) {lam : ℝ} (hlam : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    (0 : EReal) ≤
      ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ)
        (biconjugate (regFun h lam)) x), (v : EReal) :=
  iInf_subdifferential_nonneg_of_isMinZero (biconjugate_regFun_zero hh hlam)
    (biconjugate_regFun_nonneg hh hlam) hx

/-- If $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ satisfies $\varphi(0) = 0$ and
$\varphi \ge 0$ everywhere, then $\varphi^\star \in \Gamma_0(\mathbb{R})$. -/
theorem inGamma0_fenchelConjugate_of_isMinZero {φ : ℝ → EReal} (h0 : φ 0 = 0)
    (hnonneg : ∀ x, 0 ≤ φ x) :
    VariationalAnalysis.InGamma0 (TauCeti.fenchelConjugate (innerₗ ℝ) φ) :=
  ⟨isProperPotential_of_isMinZero
    (PaperLib.VariationalAnalysis.fenchelConjugate_zero_of_isMinZero (innerₗ ℝ) h0 hnonneg)
    (PaperLib.VariationalAnalysis.fenchelConjugate_nonneg_of_isMinZero (innerₗ ℝ) h0),
   TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ,
   TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) φ⟩

/-- Under `IsZeroMinimized`, $h^\star \in \Gamma_0(\mathbb{R})$. -/
theorem inGamma0_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    VariationalAnalysis.InGamma0 (TauCeti.fenchelConjugate (innerₗ ℝ) h) :=
  inGamma0_fenchelConjugate_of_isMinZero hh.apply_zero hh.nonneg

/-- Under `IsZeroMinimized`, $h^{\star\star} \in \Gamma_0(\mathbb{R})$. -/
theorem inGamma0_biconjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    VariationalAnalysis.InGamma0 (biconjugate h) :=
  inGamma0_fenchelConjugate_of_isMinZero (fenchelConjugate_h_zero hh) (fenchelConjugate_h_nonneg hh)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $g^\star \in \Gamma_0(\mathbb{R})$. -/
theorem inGamma0_fenchelConjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    VariationalAnalysis.InGamma0 (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) :=
  inGamma0_fenchelConjugate_of_isMinZero (regFun_zero_of_isZeroMinimized hh lam)
    (regFun_nonneg_of_isZeroMinimized hh hlam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $g^{\star\star} \in \Gamma_0(\mathbb{R})$. -/
theorem inGamma0_biconjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    VariationalAnalysis.InGamma0 (biconjugate (regFun h lam)) :=
  inGamma0_fenchelConjugate_of_isMinZero (fenchelConjugate_regFun_zero hh hlam)
    (fenchelConjugate_regFun_nonneg hh lam)

/-- If $h \in \Gamma_0(\mathbb{R})$ satisfies `IsZeroMinimized` and is not identically zero on
$[0, +\infty)$, then $\mathrm{dom}\, h^\star \cap (0, +\infty) \ne \emptyset$. -/
theorem exists_pos_mem_dom_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ TauCeti.fenchelConjugate (innerₗ ℝ) h z ≠ ⊤ :=
  PaperLib.VariationalAnalysis.exists_pos_mem_effectiveDomain_fenchelConjugate
    (hh.inGamma0 hlsc hconv) hh.apply_zero hh.nonneg hne

/-- If $h \in \Gamma_0(\mathbb{R})$ satisfies `IsZeroMinimized` and is not identically zero on
$[0, +\infty)$, then there exists $z_+ > 0$ such that $[0, z_+] \subseteq \mathrm{dom}\, h^\star$.
-/
theorem exists_pos_Icc_subset_dom_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ Set.Icc 0 z ⊆ {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤} :=
  PaperLib.VariationalAnalysis.exists_pos_Icc_subset_effectiveDomain_fenchelConjugate
    (hh.inGamma0 hlsc hconv) hh.apply_zero hh.nonneg hne

/-- Under `IsZeroMinimized`, lower semicontinuity, and epigraph convexity, the real restriction of
$h$ is continuous on $\mathrm{dom}\, h$. -/
theorem continuousOn_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    ContinuousOn (fun x ↦ (h x).toReal) {x | h x ≠ ⊤} :=
  VariationalAnalysis.continuousOn_toReal_effectiveDomain (hh.inGamma0 hlsc hconv)

/-- Under `IsZeroMinimized`, the real restriction of $h^\star$ is continuous on
$\mathrm{dom}\, h^\star$. -/
theorem continuousOn_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    ContinuousOn (fun z ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) h z).toReal)
      {z | TauCeti.fenchelConjugate (innerₗ ℝ) h z ≠ ⊤} :=
  VariationalAnalysis.continuousOn_toReal_effectiveDomain (inGamma0_fenchelConjugate_h hh)

/-- Under `IsZeroMinimized`, the real restriction of $h^{\star\star}$ is continuous on
$\mathrm{dom}\, h^{\star\star}$. -/
theorem continuousOn_biconjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    ContinuousOn (fun x ↦ (biconjugate h x).toReal) {x | biconjugate h x ≠ ⊤} :=
  VariationalAnalysis.continuousOn_toReal_effectiveDomain (inGamma0_biconjugate_h hh)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, the real restriction of $g^\star$ is continuous on
$\mathrm{dom}\, g^\star$. -/
theorem continuousOn_fenchelConjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (fun z ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) z).toReal)
      {z | TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) z ≠ ⊤} :=
  VariationalAnalysis.continuousOn_toReal_effectiveDomain
    (inGamma0_fenchelConjugate_regFun hh hlam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, the real restriction of $g^{\star\star}$ is
continuous on $\mathrm{dom}\, g^{\star\star}$. -/
theorem continuousOn_biconjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (fun x ↦ (biconjugate (regFun h lam) x).toReal)
      {x | biconjugate (regFun h lam) x ≠ ⊤} :=
  VariationalAnalysis.continuousOn_toReal_effectiveDomain
    (inGamma0_biconjugate_regFun hh hlam)

private lemma strictMonoOn_pos_of_convex_isMinZero {ψ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ (p.2 : EReal)}) (hbot : ∀ u, ψ u ≠ ⊥)
    (h0 : ψ 0 = 0) (hnonneg : ∀ u, 0 ≤ ψ u) {z : ℝ} (hz0 : 0 ≤ z)
    (hz_top : ψ z ≠ ⊤) (hz_pos : 0 < ψ z) :
    StrictMonoOn ψ (Set.Ici z ∩ {u | ψ u ≠ ⊤}) := by
  rintro u₁ ⟨hzu₁, hu₁_top⟩ u₂ ⟨_, hu₂_top⟩ h12
  have hu₁0 : 0 ≤ u₁ := hz0.trans hzu₁
  have hmono := PaperLib.VariationalAnalysis.monotoneOn_nonneg_of_convex_isMinZero
    hconv hbot h0 hnonneg ⟨hz0, hz_top⟩ ⟨hu₁0, hu₁_top⟩ hzu₁
  exact PaperLib.VariationalAnalysis.strictMonoOn_of_pos_of_convex_isMinZero
    hconv hbot h0 hnonneg hu₁0 hu₁_top (hz_pos.trans_le hmono) h12 hu₂_top

/-- Under `IsZeroMinimized` and epigraph convexity, $h$ is nondecreasing on
$[0, +\infty) \cap \mathrm{dom}\, h$. -/
theorem monotoneOn_nonneg_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    MonotoneOn h (Set.Ici (0 : ℝ) ∩ {x | h x ≠ ⊤}) :=
  PaperLib.VariationalAnalysis.monotoneOn_nonneg_of_convex_isMinZero
    hconv hh.ne_bot hh.apply_zero hh.nonneg

/-- Under `IsZeroMinimized` and epigraph convexity, if $z \in [0, +\infty) \cap \mathrm{dom}\, h$
satisfies $h(z) > 0$, then $h$ is strictly increasing on $[z, +\infty) \cap \mathrm{dom}\, h$. -/
theorem strictMonoOn_pos_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {z : ℝ} (hz0 : 0 ≤ z) (hz_top : h z ≠ ⊤) (hz_pos : 0 < h z) :
    StrictMonoOn h (Set.Ici z ∩ {x | h x ≠ ⊤}) :=
  strictMonoOn_pos_of_convex_isMinZero hconv hh.ne_bot hh.apply_zero hh.nonneg hz0 hz_top hz_pos

/-- Under `IsZeroMinimized`, $h^\star$ is nondecreasing on
$[0, +\infty) \cap \mathrm{dom}\, h^\star$. -/
theorem monotoneOn_nonneg_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    MonotoneOn (TauCeti.fenchelConjugate (innerₗ ℝ) h)
      (Set.Ici (0 : ℝ) ∩ {z | TauCeti.fenchelConjugate (innerₗ ℝ) h z ≠ ⊤}) :=
  PaperLib.VariationalAnalysis.monotoneOn_nonneg_of_convex_isMinZero
    (inGamma0_fenchelConjugate_h hh).convex_epigraph (inGamma0_fenchelConjugate_h hh).ne_bot
    (fenchelConjugate_h_zero hh) (fenchelConjugate_h_nonneg hh)

/-- Under `IsZeroMinimized`, if $z \in [0, +\infty) \cap \mathrm{dom}\, h^\star$ satisfies
$h^\star(z) > 0$, then $h^\star$ is strictly increasing on
$[z, +\infty) \cap \mathrm{dom}\, h^\star$. -/
theorem strictMonoOn_pos_fenchelConjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {z : ℝ} (hz0 : 0 ≤ z) (hz_top : TauCeti.fenchelConjugate (innerₗ ℝ) h z ≠ ⊤)
    (hz_pos : 0 < TauCeti.fenchelConjugate (innerₗ ℝ) h z) :
    StrictMonoOn (TauCeti.fenchelConjugate (innerₗ ℝ) h)
      (Set.Ici z ∩ {u | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤}) :=
  strictMonoOn_pos_of_convex_isMinZero
    (inGamma0_fenchelConjugate_h hh).convex_epigraph (inGamma0_fenchelConjugate_h hh).ne_bot
    (fenchelConjugate_h_zero hh) (fenchelConjugate_h_nonneg hh) hz0 hz_top hz_pos

/-- Under `IsZeroMinimized`, $h^{\star\star}$ is nondecreasing on
$[0, +\infty) \cap \mathrm{dom}\, h^{\star\star}$. -/
theorem monotoneOn_nonneg_biconjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h) :
    MonotoneOn (biconjugate h) (Set.Ici (0 : ℝ) ∩ {x | biconjugate h x ≠ ⊤}) :=
  PaperLib.VariationalAnalysis.monotoneOn_nonneg_of_convex_isMinZero
    (inGamma0_biconjugate_h hh).convex_epigraph (inGamma0_biconjugate_h hh).ne_bot
    (biconjugate_h_zero hh) (biconjugate_h_nonneg hh)

/-- Under `IsZeroMinimized`, if $z \in [0, +\infty) \cap \mathrm{dom}\, h^{\star\star}$ satisfies
$h^{\star\star}(z) > 0$, then $h^{\star\star}$ is strictly increasing on
$[z, +\infty) \cap \mathrm{dom}\, h^{\star\star}$. -/
theorem strictMonoOn_pos_biconjugate_h {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {z : ℝ} (hz0 : 0 ≤ z) (hz_top : biconjugate h z ≠ ⊤) (hz_pos : 0 < biconjugate h z) :
    StrictMonoOn (biconjugate h) (Set.Ici z ∩ {x | biconjugate h x ≠ ⊤}) :=
  strictMonoOn_pos_of_convex_isMinZero
    (inGamma0_biconjugate_h hh).convex_epigraph (inGamma0_biconjugate_h hh).ne_bot
    (biconjugate_h_zero hh) (biconjugate_h_nonneg hh) hz0 hz_top hz_pos

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $g^\star$ is nondecreasing on
$[0, +\infty) \cap \mathrm{dom}\, g^\star$. -/
theorem monotoneOn_nonneg_fenchelConjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    MonotoneOn (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam))
      (Set.Ici (0 : ℝ) ∩ {z | TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) z ≠ ⊤}) :=
  PaperLib.VariationalAnalysis.monotoneOn_nonneg_of_convex_isMinZero
    (inGamma0_fenchelConjugate_regFun hh hlam).convex_epigraph
    (inGamma0_fenchelConjugate_regFun hh hlam).ne_bot
    (fenchelConjugate_regFun_zero hh hlam) (fenchelConjugate_regFun_nonneg hh lam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, if $z \in [0, +\infty) \cap \mathrm{dom}\, g^\star$
satisfies $g^\star(z) > 0$, then $g^\star$ is strictly increasing on
$[z, +\infty) \cap \mathrm{dom}\, g^\star$. -/
theorem strictMonoOn_pos_fenchelConjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) {z : ℝ} (hz0 : 0 ≤ z)
    (hz_top : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) z ≠ ⊤)
    (hz_pos : 0 < TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) z) :
    StrictMonoOn (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam))
      (Set.Ici z ∩ {u | TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) u ≠ ⊤}) :=
  strictMonoOn_pos_of_convex_isMinZero
    (inGamma0_fenchelConjugate_regFun hh hlam).convex_epigraph
    (inGamma0_fenchelConjugate_regFun hh hlam).ne_bot
    (fenchelConjugate_regFun_zero hh hlam) (fenchelConjugate_regFun_nonneg hh lam) hz0 hz_top hz_pos

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, $g^{\star\star}$ is nondecreasing on
$[0, +\infty) \cap \mathrm{dom}\, g^{\star\star}$. -/
theorem monotoneOn_nonneg_biconjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    MonotoneOn (biconjugate (regFun h lam))
      (Set.Ici (0 : ℝ) ∩ {x | biconjugate (regFun h lam) x ≠ ⊤}) :=
  PaperLib.VariationalAnalysis.monotoneOn_nonneg_of_convex_isMinZero
    (inGamma0_biconjugate_regFun hh hlam).convex_epigraph
    (inGamma0_biconjugate_regFun hh hlam).ne_bot
    (biconjugate_regFun_zero hh hlam) (biconjugate_regFun_nonneg hh hlam)

/-- Under `IsZeroMinimized` and $\lambda \ge 0$, if
$z \in [0, +\infty) \cap \mathrm{dom}\, g^{\star\star}$ satisfies $g^{\star\star}(z) > 0$, then
$g^{\star\star}$ is strictly increasing on $[z, +\infty) \cap \mathrm{dom}\, g^{\star\star}$. -/
theorem strictMonoOn_pos_biconjugate_regFun {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) {z : ℝ} (hz0 : 0 ≤ z)
    (hz_top : biconjugate (regFun h lam) z ≠ ⊤)
    (hz_pos : 0 < biconjugate (regFun h lam) z) :
    StrictMonoOn (biconjugate (regFun h lam))
      (Set.Ici z ∩ {x | biconjugate (regFun h lam) x ≠ ⊤}) :=
  strictMonoOn_pos_of_convex_isMinZero
    (inGamma0_biconjugate_regFun hh hlam).convex_epigraph
    (inGamma0_biconjugate_regFun hh hlam).ne_bot
    (biconjugate_regFun_zero hh hlam) (biconjugate_regFun_nonneg hh hlam) hz0 hz_top hz_pos

/-- If $h$ is even, then $h^\star$ is even. -/
theorem even_fenchelConjugate_h {h : ℝ → EReal} (hh : Function.Even h) :
    Function.Even (TauCeti.fenchelConjugate (innerₗ ℝ) h) :=
  PaperLib.VariationalAnalysis.fenchelConjugate_neg_of_even (innerₗ ℝ) hh

/-- If $h$ is even, then $h^{\star\star}$ is even. -/
theorem even_biconjugate_h {h : ℝ → EReal} (hh : Function.Even h) :
    Function.Even (biconjugate h) :=
  fun x ↦ PaperLib.VariationalAnalysis.fenchelConjugate_neg_of_even (innerₗ ℝ)
    (even_fenchelConjugate_h hh) x

/-- If $h$ is even, then $g^\star$ is even for every $\lambda \in \mathbb{R}$. -/
theorem even_fenchelConjugate_regFun {h : ℝ → EReal} (hh : Function.Even h) (lam : ℝ) :
    Function.Even (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) :=
  PaperLib.VariationalAnalysis.fenchelConjugate_neg_of_even (innerₗ ℝ) (even_regFun hh lam)

/-- If $h$ is even, then $g^{\star\star}$ is even for every $\lambda \in \mathbb{R}$. -/
theorem even_biconjugate_regFun {h : ℝ → EReal} (hh : Function.Even h) (lam : ℝ) :
    Function.Even (biconjugate (regFun h lam)) :=
  fun x ↦ PaperLib.VariationalAnalysis.fenchelConjugate_neg_of_even (innerₗ ℝ)
    (even_fenchelConjugate_regFun hh lam) x

end FunctionProperties

end Papers.arxiv_2506_03974
