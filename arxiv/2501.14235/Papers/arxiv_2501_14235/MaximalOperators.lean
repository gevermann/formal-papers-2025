module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part B", arXiv:2501.14235v1, https://arxiv.org/abs/2501.14235. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRectifiability.DyadicCubes
public import PaperLib.Analysis.Real.MelasRoot
public import PaperLib.MeasureTheory.Integral.TreeMaximal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dyadic Maximal Operators, Bellman Functions, and Parameter Domain Equivalence

Formalization of Section 1 of Eleftherios N. Nikolidakis, "On a constant related to the Bellman
function of three integral variables of the dyadic maximal operator: Part B" (`arXiv:2501.14235v1`):

1. Global and localized dyadic maximal operators (`dyadicMaximalOp`, `dyadicMaximalOpOn`, `eq:0p1`,
   `eq:0p4`) and the $L^p$ Bellman function `bellmanLpCube`.
2. Concrete dyadic tree-like family `dyadicUnitTreeFamily` on `[0, 1)^n` instantiating
   `MeasureTheory.TreeLikeFamily` (`eq:0p5`), with `NullSingletonClass` for `[NeZero n]`.
3. Multi-variable Bellman functions `bellmanFourVar` (`eq:0p6`) and `bellmanThreeVar` (`eq:0p8`),
   Melas's inequality `melas_treeMaximal_ineq_eq0p7` (`eq:0p7`), `bellmanFourVar_at_f_one_le`,
   and the interior witness `bellmanThreeVar_interior_witness` on `MeasureTheory.dyadicIocTree`.
4. Parameter normalization `s1Param`, `s2Param` and domain equivalence `threeVarDomain_iff`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_14235

/-! ### 1. Dyadic Maximal Operators and Bellman Function on Cubes -/

section DyadicMaximal

private lemma volume_dyadicCube_ne_zero (n N : ℕ) (k : Fin n → ℤ) :
    volume (dyadicCube n N k) ≠ 0 := by
  rw [volume_dyadicCube]; exact (ENNReal.ofReal_pos.mpr (pow_pos (dyadicScale_pos N) n)).ne'

private lemma volume_dyadicCube_ne_top (n N : ℕ) (k : Fin n → ℤ) :
    volume (dyadicCube n N k) ≠ ⊤ := by rw [volume_dyadicCube]; exact ENNReal.ofReal_ne_top

private lemma dyadicCube_zero_zero (n : ℕ) : dyadicCube n 0 0 = unitIcoCube n := by
  ext y; rw [mem_dyadicCube_iff, mem_unitIcoCube_iff]; simp [dyadicScale_zero_eq_one]

/-- The dyadic maximal operator on $\mathbb{R}^n$ (`eq:0p1`). -/
def dyadicMaximalOp (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (k : Fin n → ℤ) (_ : x ∈ dyadicCube n N k),
    ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume

/-- Definitional unfolding of `dyadicMaximalOp`. -/
theorem dyadicMaximalOp_def (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dyadicMaximalOp n φ x =
      ⨆ (N : ℕ) (k : Fin n → ℤ) (_ : x ∈ dyadicCube n N k),
        ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume := by rw [dyadicMaximalOp]

/-- Every dyadic cube average at `x` is bounded above by `dyadicMaximalOp n φ x`. -/
theorem setLAverage_le_dyadicMaximalOp (n : ℕ) (φ : (Fin n → ℝ) → ℝ) {N : ℕ}
    {k : Fin n → ℤ} {x : Fin n → ℝ} (hx : x ∈ dyadicCube n N k) :
    ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume ≤ dyadicMaximalOp n φ x := by
  rw [dyadicMaximalOp_def]
  exact le_iSup_of_le N (le_iSup_of_le k (le_iSup
    (fun _ : x ∈ dyadicCube n N k ↦ ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume) hx))

/-- Upper bound elimination rule for `dyadicMaximalOp`. -/
theorem dyadicMaximalOp_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {a : ℝ≥0∞}
    (ha : ∀ (N : ℕ) (k : Fin n → ℤ), x ∈ dyadicCube n N k →
      ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume ≤ a) :
    dyadicMaximalOp n φ x ≤ a := by
  rw [dyadicMaximalOp_def]; exact iSup_le fun N ↦ iSup_le fun k ↦ iSup_le (ha N k)

/-- Strict lower bound characterization for `dyadicMaximalOp`. -/
theorem lt_dyadicMaximalOp_iff {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {a : ℝ≥0∞} :
    a < dyadicMaximalOp n φ x ↔
      ∃ (N : ℕ) (k : Fin n → ℤ), x ∈ dyadicCube n N k ∧
        a < ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume := by
  simp only [dyadicMaximalOp_def, lt_iSup_iff, exists_prop]

/-- `dyadicMaximalOp` of the zero function vanishes everywhere. -/
@[simp, grind =]
theorem dyadicMaximalOp_zero (n : ℕ) (x : Fin n → ℝ) : dyadicMaximalOp n 0 x = 0 := by
  simp [dyadicMaximalOp_def]

/-- `dyadicMaximalOp` depends on `φ` only through `|φ|`. -/
@[simp]
theorem dyadicMaximalOp_abs (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dyadicMaximalOp n (fun u ↦ |φ u|) x = dyadicMaximalOp n φ x := by
  simp only [dyadicMaximalOp_def, abs_abs]

/-- `dyadicMaximalOp` of a constant function equals `ENNReal.ofReal |c|`. -/
@[simp]
theorem dyadicMaximalOp_const (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    dyadicMaximalOp n (fun _ ↦ c) x = ENNReal.ofReal |c| := by
  refine le_antisymm (dyadicMaximalOp_le fun N k _ ↦ ?_) ?_
  · rw [setLAverage_const (volume_dyadicCube_ne_zero n N k) (volume_dyadicCube_ne_top n N k)]
  · refine le_trans ?_
      (setLAverage_le_dyadicMaximalOp n (fun _ ↦ c) (mem_dyadicCube_dyadicIndex n 0 x))
    rw [setLAverage_const (volume_dyadicCube_ne_zero n 0 _) (volume_dyadicCube_ne_top n 0 _)]

/-- Monotonicity of `dyadicMaximalOp` under pointwise absolute domination. -/
theorem dyadicMaximalOp_mono_of_abs_le {n : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    (hle : ∀ u, |φ₁ u| ≤ |φ₂ u|) (x : Fin n → ℝ) :
    dyadicMaximalOp n φ₁ x ≤ dyadicMaximalOp n φ₂ x :=
  dyadicMaximalOp_le fun _ _ hx ↦
    (setLAverage_mono_ae _ (ae_of_all _ fun u ↦ ENNReal.ofReal_le_ofReal (hle u))).trans
      (setLAverage_le_dyadicMaximalOp n φ₂ hx)

/-- Almost-everywhere monotonicity of `dyadicMaximalOp` with respect to `|·|`. -/
theorem dyadicMaximalOp_mono_ae {n : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    (hle : ∀ᵐ u ∂volume, |φ₁ u| ≤ |φ₂ u|) (x : Fin n → ℝ) :
    dyadicMaximalOp n φ₁ x ≤ dyadicMaximalOp n φ₂ x :=
  dyadicMaximalOp_le fun _ _ hx ↦
    (setLAverage_mono_ae _ (hle.mono fun _ hu ↦ ENNReal.ofReal_le_ofReal hu)).trans
      (setLAverage_le_dyadicMaximalOp n φ₂ hx)

/-- `dyadicMaximalOp` depends on `φ` only up to almost-everywhere equality. -/
theorem dyadicMaximalOp_congr_ae {n : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    (heq : φ₁ =ᵐ[volume] φ₂) (x : Fin n → ℝ) :
    dyadicMaximalOp n φ₁ x = dyadicMaximalOp n φ₂ x :=
  le_antisymm (dyadicMaximalOp_mono_ae (heq.mono fun _ h ↦ (congrArg abs h).le) x)
    (dyadicMaximalOp_mono_ae (heq.mono fun _ h ↦ (congrArg abs h).symm.le) x)

/-- Measurability of `dyadicMaximalOp n φ`. -/
theorem measurable_dyadicMaximalOp (n : ℕ) (φ : (Fin n → ℝ) → ℝ) :
    Measurable (dyadicMaximalOp n φ) := by
  have heq : dyadicMaximalOp n φ = fun x ↦ ⨆ p : ℕ × (Fin n → ℤ),
      (dyadicCube n p.1 p.2).indicator
        (fun _ ↦ ⨍⁻ u in dyadicCube n p.1 p.2, ENNReal.ofReal |φ u| ∂volume) x := by
    ext x; rw [dyadicMaximalOp_def, iSup_prod]; refine iSup_congr fun N ↦ iSup_congr fun k ↦ ?_
    by_cases hx : x ∈ dyadicCube n N k <;> simp [hx]
  rw [heq]
  exact Measurable.iSup fun p ↦ measurable_const.indicator (measurableSet_dyadicCube _ _ _)

/-- Positive homogeneity of `dyadicMaximalOp` under scalar multiplication. -/
theorem dyadicMaximalOp_const_smul (n : ℕ) (c : ℝ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dyadicMaximalOp n (fun u ↦ c * φ u) x = ENNReal.ofReal |c| * dyadicMaximalOp n φ x := by
  simp only [dyadicMaximalOp_def, ENNReal.mul_iSup]
  refine iSup_congr fun N ↦ iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  have hmul : (fun u ↦ ENNReal.ofReal |c * φ u|) =
      fun u ↦ ENNReal.ofReal |c| * ENNReal.ofReal |φ u| := by
    ext u; rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
  rw [hmul, setLAverage_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv,
    mul_assoc, ← div_eq_mul_inv, ← setLAverage_eq]

/-- Subadditivity of `dyadicMaximalOp` when the first function is a.e. strongly measurable. -/
theorem dyadicMaximalOp_add_le {n : ℕ} {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    (hφ₁ : AEStronglyMeasurable φ₁ volume) (x : Fin n → ℝ) :
    dyadicMaximalOp n (φ₁ + φ₂) x ≤ dyadicMaximalOp n φ₁ x + dyadicMaximalOp n φ₂ x := by
  refine dyadicMaximalOp_le fun N k hx ↦ ?_
  have hmono : ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |(φ₁ + φ₂) u| ∂volume ≤
      ⨍⁻ u in dyadicCube n N k, (ENNReal.ofReal |φ₁ u| + ENNReal.ofReal |φ₂ u|) ∂volume :=
    setLAverage_mono_ae _ (ae_of_all _ fun u ↦ by
      dsimp only; rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_add_le (φ₁ u) (φ₂ u)))
  have hae : AEMeasurable (fun u ↦ ENNReal.ofReal |φ₁ u|) (volume.restrict (dyadicCube n N k)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable hφ₁.aemeasurable.restrict)
  have hadd : ⨍⁻ u in dyadicCube n N k, (ENNReal.ofReal |φ₁ u| + ENNReal.ofReal |φ₂ u|) ∂volume =
      (⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ₁ u| ∂volume) +
        (⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ₂ u| ∂volume) := by
    rw [setLAverage_eq, lintegral_add_left' hae _, ENNReal.add_div, ← setLAverage_eq,
      ← setLAverage_eq]
  exact hmono.trans (hadd.le.trans (add_le_add (setLAverage_le_dyadicMaximalOp n φ₁ hx)
    (setLAverage_le_dyadicMaximalOp n φ₂ hx)))

/-- The localized dyadic maximal operator restricted to dyadic subcubes `S ⊆ Q` (`eq:0p4`). -/
def dyadicMaximalOpOn (n : ℕ) (Q : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (k : Fin n → ℤ) (_ : x ∈ dyadicCube n N k) (_ : dyadicCube n N k ⊆ Q),
    ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume

/-- Definitional unfolding of `dyadicMaximalOpOn`. -/
theorem dyadicMaximalOpOn_def (n : ℕ) (Q : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    dyadicMaximalOpOn n Q φ x =
      ⨆ (N : ℕ) (k : Fin n → ℤ) (_ : x ∈ dyadicCube n N k) (_ : dyadicCube n N k ⊆ Q),
        ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume := by rw [dyadicMaximalOpOn]

/-- Every average over a dyadic cube `S ⊆ Q` containing `x` bounds `dyadicMaximalOpOn` below. -/
theorem setLAverage_le_dyadicMaximalOpOn (n : ℕ) (Q : Set (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) {N : ℕ} {k : Fin n → ℤ} {x : Fin n → ℝ}
    (hx : x ∈ dyadicCube n N k) (hsub : dyadicCube n N k ⊆ Q) :
    ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume ≤ dyadicMaximalOpOn n Q φ x := by
  rw [dyadicMaximalOpOn_def]
  exact le_iSup_of_le N (le_iSup_of_le k (le_iSup_of_le hx (le_iSup
    (fun _ : dyadicCube n N k ⊆ Q ↦
      ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume) hsub)))

/-- Upper bound elimination rule for `dyadicMaximalOpOn`. -/
theorem dyadicMaximalOpOn_le {n : ℕ} {Q : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {a : ℝ≥0∞}
    (ha : ∀ (N : ℕ) (k : Fin n → ℤ), x ∈ dyadicCube n N k → dyadicCube n N k ⊆ Q →
      ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume ≤ a) :
    dyadicMaximalOpOn n Q φ x ≤ a := by
  rw [dyadicMaximalOpOn_def]
  exact iSup_le fun N ↦ iSup_le fun k ↦ iSup_le fun hx ↦ iSup_le (ha N k hx)

/-- Strict lower bound characterization for `dyadicMaximalOpOn`. -/
theorem lt_dyadicMaximalOpOn_iff {n : ℕ} {Q : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {a : ℝ≥0∞} :
    a < dyadicMaximalOpOn n Q φ x ↔
      ∃ (N : ℕ) (k : Fin n → ℤ), x ∈ dyadicCube n N k ∧ dyadicCube n N k ⊆ Q ∧
        a < ⨍⁻ u in dyadicCube n N k, ENNReal.ofReal |φ u| ∂volume := by
  simp only [dyadicMaximalOpOn_def, lt_iSup_iff, exists_prop]

/-- The localized dyadic maximal operator is bounded pointwise by the global operator. -/
theorem dyadicMaximalOpOn_le_dyadicMaximalOp (n : ℕ) (Q : Set (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    dyadicMaximalOpOn n Q φ x ≤ dyadicMaximalOp n φ x :=
  dyadicMaximalOpOn_le fun _ _ hx _ ↦ setLAverage_le_dyadicMaximalOp n φ hx

/-- `dyadicMaximalOpOn` of the zero function vanishes everywhere. -/
@[simp, grind =]
theorem dyadicMaximalOpOn_zero (n : ℕ) (Q : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    dyadicMaximalOpOn n Q 0 x = 0 := by simp [dyadicMaximalOpOn_def]

/-- `dyadicMaximalOpOn` depends on `φ` only through `|φ|`. -/
@[simp]
theorem dyadicMaximalOpOn_abs (n : ℕ) (Q : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    dyadicMaximalOpOn n Q (fun u ↦ |φ u|) x = dyadicMaximalOpOn n Q φ x := by
  simp only [dyadicMaximalOpOn_def, abs_abs]

/-- `dyadicMaximalOpOn` of a constant on `unitIcoCube n` equals `ENNReal.ofReal |c|`. -/
theorem dyadicMaximalOpOn_unitIcoCube_const (n : ℕ) (c : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ unitIcoCube n) :
    dyadicMaximalOpOn n (unitIcoCube n) (fun _ ↦ c) x = ENNReal.ofReal |c| := by
  refine le_antisymm (dyadicMaximalOpOn_le fun N k _ _ ↦ ?_) ?_
  · rw [setLAverage_const (volume_dyadicCube_ne_zero n N k) (volume_dyadicCube_ne_top n N k)]
  · have h0 := dyadicCube_zero_zero n
    refine le_trans ?_
      (setLAverage_le_dyadicMaximalOpOn n (unitIcoCube n) (fun _ ↦ c) (h0.symm ▸ hx) h0.subset)
    rw [setLAverage_const (volume_dyadicCube_ne_zero n 0 0) (volume_dyadicCube_ne_top n 0 0)]

/-- Measurability of `dyadicMaximalOpOn n Q φ`. -/
theorem measurable_dyadicMaximalOpOn (n : ℕ) (Q : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    Measurable (dyadicMaximalOpOn n Q φ) := by
  classical
  have heq : dyadicMaximalOpOn n Q φ = fun x ↦ ⨆ p : ℕ × (Fin n → ℤ),
      if dyadicCube n p.1 p.2 ⊆ Q then (dyadicCube n p.1 p.2).indicator
          (fun _ ↦ ⨍⁻ u in dyadicCube n p.1 p.2, ENNReal.ofReal |φ u| ∂volume) x else 0 := by
    ext x; rw [dyadicMaximalOpOn_def, iSup_prod]; refine iSup_congr fun N ↦ iSup_congr fun k ↦ ?_
    by_cases hsub : dyadicCube n N k ⊆ Q <;> by_cases hx : x ∈ dyadicCube n N k <;> simp [hsub, hx]
  rw [heq]; refine Measurable.iSup fun p ↦ ?_
  by_cases hsub : dyadicCube n p.1 p.2 ⊆ Q <;> simp only [hsub, ↓reduceIte]
  · exact measurable_const.indicator (measurableSet_dyadicCube n p.1 p.2)
  · exact measurable_const

/-- The $L^p$ Bellman function of the localized dyadic maximal operator on a cube `Q` (`eq:0p4`). -/
def bellmanLpCube (n : ℕ) (Q : Set (Fin n → ℝ)) (p f F : ℝ) : ℝ≥0∞ :=
  ⨆ (φ : (Fin n → ℝ) → ℝ) (_ : AEStronglyMeasurable φ (volume.restrict Q))
    (_ : ∀ u ∈ Q, 0 ≤ φ u) (_ : ⨍⁻ u in Q, ENNReal.ofReal (φ u) ∂volume = ENNReal.ofReal f)
    (_ : ⨍⁻ u in Q, ENNReal.ofReal (φ u ^ p) ∂volume = ENNReal.ofReal F),
    ⨍⁻ u in Q, (dyadicMaximalOpOn n Q φ u) ^ p ∂volume

/-- Definitional unfolding of `bellmanLpCube`. -/
theorem bellmanLpCube_def (n : ℕ) (Q : Set (Fin n → ℝ)) (p f F : ℝ) :
    bellmanLpCube n Q p f F =
      ⨆ (φ : (Fin n → ℝ) → ℝ) (_ : AEStronglyMeasurable φ (volume.restrict Q))
        (_ : ∀ u ∈ Q, 0 ≤ φ u) (_ : ⨍⁻ u in Q, ENNReal.ofReal (φ u) ∂volume = ENNReal.ofReal f)
        (_ : ⨍⁻ u in Q, ENNReal.ofReal (φ u ^ p) ∂volume = ENNReal.ofReal F),
        ⨍⁻ u in Q, (dyadicMaximalOpOn n Q φ u) ^ p ∂volume := by rw [bellmanLpCube]

/-- Any admissible function `φ` provides a lower bound on `bellmanLpCube`. -/
theorem setLAverage_rpow_dyadicMaximalOpOn_le_bellmanLpCube {n : ℕ} {Q : Set (Fin n → ℝ)}
    {p f F : ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hmeas : AEStronglyMeasurable φ (volume.restrict Q)) (hnonneg : ∀ u ∈ Q, 0 ≤ φ u)
    (hf : ⨍⁻ u in Q, ENNReal.ofReal (φ u) ∂volume = ENNReal.ofReal f)
    (hF : ⨍⁻ u in Q, ENNReal.ofReal (φ u ^ p) ∂volume = ENNReal.ofReal F) :
    ⨍⁻ u in Q, (dyadicMaximalOpOn n Q φ u) ^ p ∂volume ≤ bellmanLpCube n Q p f F := by
  rw [bellmanLpCube_def]
  exact le_iSup_of_le φ (le_iSup_of_le hmeas (le_iSup_of_le hnonneg (le_iSup_of_le hf
    (le_iSup (fun _ : ⨍⁻ u in Q, ENNReal.ofReal (φ u ^ p) ∂volume = ENNReal.ofReal F ↦
      ⨍⁻ u in Q, (dyadicMaximalOpOn n Q φ u) ^ p ∂volume) hF))))

/-- Upper bound elimination rule for `bellmanLpCube`. -/
theorem bellmanLpCube_le {n : ℕ} {Q : Set (Fin n → ℝ)} {p f F : ℝ} {a : ℝ≥0∞}
    (ha : ∀ φ : (Fin n → ℝ) → ℝ,
      AEStronglyMeasurable φ (volume.restrict Q) → (∀ u ∈ Q, 0 ≤ φ u) →
      (⨍⁻ u in Q, ENNReal.ofReal (φ u) ∂volume = ENNReal.ofReal f) →
      (⨍⁻ u in Q, ENNReal.ofReal (φ u ^ p) ∂volume = ENNReal.ofReal F) →
      ⨍⁻ u in Q, (dyadicMaximalOpOn n Q φ u) ^ p ∂volume ≤ a) :
    bellmanLpCube n Q p f F ≤ a := by
  rw [bellmanLpCube_def]
  exact iSup_le fun φ ↦ iSup_le fun hm ↦ iSup_le fun hn ↦ iSup_le fun hf ↦ iSup_le (ha φ hm hn hf)

/-- Non-vacuity constant witness for `bellmanLpCube` on `unitIcoCube n`. -/
theorem le_bellmanLpCube_const (n : ℕ) {p f : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f) :
    ENNReal.ofReal (f ^ p) ≤ bellmanLpCube n (unitIcoCube n) p f (f ^ p) := by
  have hne0 : volume (unitIcoCube n) ≠ 0 := by rw [volume_unitIcoCube]; exact one_ne_zero
  have hnetop : volume (unitIcoCube n) ≠ ⊤ := by rw [volume_unitIcoCube]; exact ENNReal.one_ne_top
  have hfavg : ⨍⁻ _ in unitIcoCube n, ENNReal.ofReal f ∂volume = ENNReal.ofReal f :=
    setLAverage_const hne0 hnetop _
  have hFavg : ⨍⁻ _ in unitIcoCube n, ENNReal.ofReal (f ^ p) ∂volume = ENNReal.ofReal (f ^ p) :=
    setLAverage_const hne0 hnetop _
  refine le_trans ?_ (setLAverage_rpow_dyadicMaximalOpOn_le_bellmanLpCube
    aestronglyMeasurable_const (fun _ _ ↦ hf) hfavg hFavg)
  rw [setLAverage_congr_fun (measurableSet_unitIcoCube n) fun u hu ↦ by
    rw [dyadicMaximalOpOn_unitIcoCube_const n f hu, abs_of_nonneg hf,
      ENNReal.ofReal_rpow_of_nonneg hf hp], hFavg]

end DyadicMaximal

/-! ### 2. Concrete Dyadic Tree-Like Family on `[0, 1)^n` -/

section DyadicUnitTree

/-- Canonical probability measure on `↥(unitIcoCube n)`. -/
def unitCubeMeasure (n : ℕ) : Measure ↥(unitIcoCube n) :=
  (volume : Measure (Fin n → ℝ)).comap Subtype.val

/-- Pullback formula for `unitCubeMeasure n`. -/
theorem unitCubeMeasure_apply (n : ℕ) (S : Set ↥(unitIcoCube n)) :
    unitCubeMeasure n S = volume (Subtype.val '' S) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_unitIcoCube n)).comap_apply volume S

/-- `unitCubeMeasure n` is a probability measure for every dimension `n : ℕ`. -/
instance isProbabilityMeasure_unitCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure n) :=
  ⟨by rw [unitCubeMeasure_apply, Subtype.coe_image_univ, volume_unitIcoCube]⟩

/-- For positive dimension `n ≠ 0`, `unitCubeMeasure n` has zero mass on every singleton. -/
instance nullSingletonClass_unitCubeMeasure (n : ℕ) [NeZero n] :
    NullSingletonClass (unitCubeMeasure n) := by
  refine ⟨fun x ↦ ?_⟩; rw [unitCubeMeasure_apply, Set.image_singleton]
  have hsub : ({(x : Fin n → ℝ)} : Set (Fin n → ℝ)) =
      Set.univ.pi fun m ↦ {(x : Fin n → ℝ) m} := by ext y; simp [funext_iff]
  rw [hsub, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) (by simp)

private lemma unitCubeMeasure_preimage_dyadicCube {n j : ℕ} {k : Fin n → ℤ}
    (hk : k ∈ dyadicGrid n j) :
    unitCubeMeasure n (Subtype.val ⁻¹' (dyadicCube n j k)) =
      ENNReal.ofReal ((dyadicScale j) ^ n) := by
  have hsub : dyadicCube n j k ⊆ unitIcoCube n := by
    rw [unitIcoCube_eq_biUnion_dyadicGrid n j]; exact Set.subset_biUnion_of_mem hk
  rw [unitCubeMeasure_apply, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right hsub, volume_dyadicCube]

private lemma mem_dyadicGrid_dyadicParent {n m : ℕ} {k : Fin n → ℤ}
    (hk : k ∈ dyadicGrid n (m + 1)) : dyadicParent k ∈ dyadicGrid n m := by
  rw [mem_dyadicGrid_iff] at hk ⊢
  intro i; have hi := hk i; rw [pow_succ'] at hi
  change (0 : ℤ) ≤ k i / 2 ∧ k i / 2 < (2 : ℤ) ^ m; omega

/-- The concrete dyadic tree-like family on `↥(unitIcoCube n)`. -/
def dyadicUnitTreeFamily (n : ℕ) : TreeLikeFamily (unitCubeMeasure n) where
  level m :=
    (fun k : Fin n → ℤ ↦ Subtype.val ⁻¹' (dyadicCube n m k)) '' (dyadicGrid n m : Set (Fin n → ℤ))
  countable_level m := (dyadicGrid n m).finite_toSet.countable.image _
  measurableSet_mem m _ := by
    rintro ⟨k, _, rfl⟩; exact (measurableSet_dyadicCube n m k).preimage measurable_subtype_coe
  measure_pos m _ := by
    rintro ⟨k, hk, rfl⟩; rw [unitCubeMeasure_preimage_dyadicCube hk]
    exact ENNReal.ofReal_pos.mpr (pow_pos (dyadicScale_pos m) n)
  level_zero := by
    ext S; simp only [Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]; constructor
    · rintro ⟨k, hk, rfl⟩
      have hk0 : k = 0 := by
        ext m; have hm := mem_dyadicGrid_iff.mp hk m; simp only [pow_zero] at hm
        simp only [Pi.zero_apply]; omega
      subst hk0; rw [dyadicCube_zero_zero]; ext ⟨y, _⟩; simp
    · rintro rfl; refine ⟨0, by simp [mem_dyadicGrid_iff], ?_⟩
      rw [dyadicCube_zero_zero]; ext ⟨y, _⟩; simp
  disjoint_level m := by
    rintro _ ⟨k₁, _, rfl⟩ _ ⟨k₂, _, rfl⟩ hne
    have hkne : k₁ ≠ k₂ := by intro h; subst h; exact hne rfl
    exact (dyadicCube_pairwiseDisjoint n m hkne).preimage _
  iUnion_level m := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Set.mem_univ, iff_true, exists_prop]
    rw [unitIcoCube_eq_biUnion_dyadicGrid n m, Set.mem_iUnion₂] at hx
    obtain ⟨k, hk, hxk⟩ := hx; exact ⟨_, ⟨k, hk, rfl⟩, hxk⟩
  subset_parent m _ := by
    rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨dyadicParent k, mem_dyadicGrid_dyadicParent hk, rfl⟩,
      Set.preimage_mono (dyadicCube_subset_parent n m k)⟩

/-- Definitional characterization of the `m`-th level of `dyadicUnitTreeFamily n`. -/
@[simp]
theorem dyadicUnitTreeFamily_level (n : ℕ) (m : ℕ) :
    (dyadicUnitTreeFamily n).level m =
      (fun k : Fin n → ℤ ↦ Subtype.val ⁻¹' (dyadicCube n m k)) ''
        (dyadicGrid n m : Set (Fin n → ℤ)) := by rw [dyadicUnitTreeFamily]

end DyadicUnitTree

/-! ### 3. Multi-Variable Bellman Functions and Melas's Inequality -/

section TreeMaximalAndBellman

/-- The Bellman function of four variables (`eq:0p6`) associated with `eTreeMaximal 𝒯`. -/
def bellmanFourVar {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) (p f F L k : ℝ) : ℝ≥0∞ :=
  ⨆ (φ : X → ℝ) (_ : AEStronglyMeasurable φ μ) (_ : ∀ x, 0 ≤ φ x)
    (_ : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f)
    (_ : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F)
    (K : Set X) (_ : MeasurableSet K) (_ : μ K = ENNReal.ofReal k),
    ∫⁻ x in K, (max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) (ENNReal.ofReal L)) ^ p ∂μ

/-- Definitional unfolding of `bellmanFourVar`. -/
theorem bellmanFourVar_def {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) (p f F L k : ℝ) :
    bellmanFourVar 𝒯 p f F L k =
      ⨆ (φ : X → ℝ) (_ : AEStronglyMeasurable φ μ) (_ : ∀ x, 0 ≤ φ x)
        (_ : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f)
        (_ : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F)
        (K : Set X) (_ : MeasurableSet K) (_ : μ K = ENNReal.ofReal k),
        ∫⁻ x in K,
          (max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) (ENNReal.ofReal L)) ^ p ∂μ := by
  rw [bellmanFourVar]

/-- Any admissible pair `(φ, K)` provides a lower bound on `bellmanFourVar`. -/
theorem setLIntegral_max_eTreeMaximal_rpow_le_bellmanFourVar {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {𝒯 : TreeLikeFamily μ} {p f F L k : ℝ} {φ : X → ℝ} {K : Set X}
    (hmeas : AEStronglyMeasurable φ μ) (hnonneg : ∀ x, 0 ≤ φ x)
    (hf : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f)
    (hF : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F)
    (hK_meas : MeasurableSet K) (hK_vol : μ K = ENNReal.ofReal k) :
    ∫⁻ x in K, (max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) (ENNReal.ofReal L)) ^ p ∂μ ≤
      bellmanFourVar 𝒯 p f F L k := by
  rw [bellmanFourVar_def]
  exact le_iSup_of_le φ (le_iSup_of_le hmeas (le_iSup_of_le hnonneg (le_iSup_of_le hf
    (le_iSup_of_le hF (le_iSup_of_le K (le_iSup_of_le hK_meas (le_iSup
      (fun _ : μ K = ENNReal.ofReal k ↦
        ∫⁻ x in K,
          (max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x)
            (ENNReal.ofReal L)) ^ p ∂μ) hK_vol)))))))

/-- Upper bound elimination rule for `bellmanFourVar`. -/
theorem bellmanFourVar_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {𝒯 : TreeLikeFamily μ} {p f F L k : ℝ} {a : ℝ≥0∞}
    (ha : ∀ (φ : X → ℝ), AEStronglyMeasurable φ μ → (∀ x, 0 ≤ φ x) →
      (∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f) →
      (∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F) →
      ∀ (K : Set X), MeasurableSet K → μ K = ENNReal.ofReal k →
      ∫⁻ x in K,
        (max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) (ENNReal.ofReal L)) ^ p ∂μ ≤ a) :
    bellmanFourVar 𝒯 p f F L k ≤ a := by
  rw [bellmanFourVar_def]
  exact iSup_le fun φ ↦ iSup_le fun hm ↦ iSup_le fun hn ↦ iSup_le fun hf ↦
    iSup_le fun hF ↦ iSup_le fun K ↦ iSup_le fun hKm ↦ iSup_le (ha φ hm hn hf hF K hKm)

/-- Non-vacuity constant witness for `bellmanFourVar` at `k = 1` and `L ≥ f`. -/
theorem le_bellmanFourVar_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ] {p f L : ℝ}
    (hp : 0 ≤ p) (hf : 0 ≤ f) (hfL : f ≤ L) :
    ENNReal.ofReal (L ^ p) ≤ bellmanFourVar 𝒯 p f (f ^ p) L 1 := by
  refine le_trans ?_ (setLIntegral_max_eTreeMaximal_rpow_le_bellmanFourVar
    aestronglyMeasurable_const (fun _ ↦ hf) (by simp) (by simp) MeasurableSet.univ (by simp))
  have hcongr : ∀ x,
      (max (eTreeMaximal 𝒯 (fun _ ↦ ENNReal.ofReal |f|) x) (ENNReal.ofReal L)) ^ p =
        ENNReal.ofReal (L ^ p) := fun x ↦ by
    rw [eTreeMaximal_const, abs_of_nonneg hf, max_eq_right (ENNReal.ofReal_le_ofReal hfL),
      ← ENNReal.ofReal_rpow_of_nonneg (hf.trans hfL) hp]
  simp_rw [setLIntegral_univ, hcongr, lintegral_const, measure_univ, mul_one, le_refl]

private lemma melas_treeMaximal_ineq_eq0p7_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {p β f F : ℝ} (hp : 1 < p) (hβ : 0 < β) (hf0 : 0 ≤ f)
    {φ : X → ℝ} (hmeas : AEStronglyMeasurable φ μ) (hnonneg : ∀ x, 0 ≤ φ x)
    (hf : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f)
    (hF : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F) :
    ENNReal.ofReal (f ^ p / (β + 1) ^ (p - 1)) +
        ENNReal.ofReal ((p - 1) * β / (β + 1) ^ p) *
          ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ ≤
      ENNReal.ofReal F := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ1 : 0 < β + 1 := by linarith
  let g : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |φ y|
  have hg_eq : g = fun y ↦ ENNReal.ofReal (φ y) :=
    funext fun y ↦ by simp only [g, abs_of_nonneg (hnonneg y)]
  have hg_meas : AEMeasurable g μ := by
    rw [hg_eq]; exact ENNReal.measurable_ofReal.comp_aemeasurable hmeas.aemeasurable
  have hg_intp : ∫⁻ x, g x ^ p ∂μ = ENNReal.ofReal F := by
    have hpow : (fun x ↦ g x ^ p) = fun x ↦ ENNReal.ofReal (φ x ^ p) := funext fun x ↦ by
      rw [hg_eq]; dsimp only; exact ENNReal.ofReal_rpow_of_nonneg (hnonneg x) hp0.le
    rw [hpow, hF]
  have hmelas := melas_eTreeMaximal_ineq 𝒯 hg_meas hp hβ
  rw [hg_eq, hf, ← hg_eq, hg_intp, ENNReal.ofReal_rpow_of_nonneg hf0 hp0.le] at hmelas
  have hbp_pos : 0 < (β + 1) ^ p := Real.rpow_pos_of_pos hβ1 p
  have hscaled := mul_le_mul_right hmelas (ENNReal.ofReal (((β + 1) ^ p)⁻¹))
  have hc1 : ENNReal.ofReal (((β + 1) ^ p)⁻¹) *
      (ENNReal.ofReal (β + 1) * ENNReal.ofReal (f ^ p)) =
      ENNReal.ofReal (f ^ p / (β + 1) ^ (p - 1)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hbp_pos.le),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsplit : (β + 1) ^ p = (β + 1) * (β + 1) ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hβ1, Real.rpow_one]
    rw [hsplit]; field_simp [hβ1.ne', (Real.rpow_pos_of_pos hβ1 (p - 1)).ne']
  have hc2 : ENNReal.ofReal (((β + 1) ^ p)⁻¹) * ENNReal.ofReal ((p - 1) * β) =
      ENNReal.ofReal ((p - 1) * β / (β + 1) ^ p) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hbp_pos.le)]; congr 1; ring
  have hc3 : ENNReal.ofReal (((β + 1) ^ p)⁻¹) *
      (ENNReal.ofReal ((β + 1) ^ p) * ENNReal.ofReal F) = ENNReal.ofReal F := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hbp_pos.le),
      inv_mul_cancel₀ hbp_pos.ne', ENNReal.ofReal_one, one_mul]
  rwa [mul_add, hc1, ← mul_assoc, hc2, hc3] at hscaled

/-- Melas's one-parameter integral inequality (`eq:0p7`, `main.tex` line 115):
`f^p / (β + 1)^(p - 1) + ((p - 1) * β / (β + 1)^p) * ∫⁻ (M_𝒯 φ)^p ≤ F` for every `β ≥ 0`. -/
theorem melas_treeMaximal_ineq_eq0p7 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {p β f F : ℝ} (hp : 1 < p) (hβ : 0 ≤ β) (hf0 : 0 ≤ f)
    {φ : X → ℝ} (hmeas : AEStronglyMeasurable φ μ) (hnonneg : ∀ x, 0 ≤ φ x)
    (hf : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f)
    (hF : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F) :
    ENNReal.ofReal (f ^ p / (β + 1) ^ (p - 1)) +
        ENNReal.ofReal ((p - 1) * β / (β + 1) ^ p) *
          ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ ≤
      ENNReal.ofReal F := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp only [zero_add, Real.one_rpow, div_one, mul_zero, ENNReal.ofReal_zero, zero_mul,
      add_zero]
    have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (f ^ p / (t + 1) ^ (p - 1))) 0 := by
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
      exact (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by norm_num))
    have htend : Filter.Tendsto (fun t : ℝ ↦ ENNReal.ofReal (f ^ p / (t + 1) ^ (p - 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (f ^ p))) := by
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [zero_add, Real.one_rpow, div_one] using h0
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_self_add.trans
      (melas_treeMaximal_ineq_eq0p7_pos 𝒯 hp ht hf0 hmeas hnonneg hf hF)
  · exact melas_treeMaximal_ineq_eq0p7_pos 𝒯 hp hβ_pos hf0 hmeas hnonneg hf hF

private lemma one_sub_add_one_rpow_neg_le {p β : ℝ} (hp : 1 < p) (hβ : 0 ≤ β) :
    1 - (β + 1) ^ (-(p - 1)) ≤ (p - 1) * β := by
  let ψ : ℝ → ℝ := fun x ↦ 1 - (x + 1) ^ (-(p - 1)) - (p - 1) * x
  let ψ' : ℝ → ℝ := fun x ↦ (p - 1) * ((x + 1) ^ (-p) - 1)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hcont : ContinuousOn ψ (Set.Ici 0) :=
    (continuousOn_const.sub ((continuousOn_id.add continuousOn_const).rpow_const
      fun x hx ↦ Or.inl (by change x + 1 ≠ 0; linarith [Set.mem_Ici.mp hx]))).sub
      (continuousOn_id.const_mul (p - 1))
  have hanti : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := ψ') hcont ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : 0 < x + 1 := by linarith [Set.mem_Ioi.mp hx]
      have h1 : HasDerivAt (fun y : ℝ ↦ (y + 1) ^ (-(p - 1)))
          (-(p - 1) * (x + 1) ^ (-(p - 1) - 1)) x := by
        have hcomp := (Real.hasDerivAt_rpow_const (p := -(p - 1)) (Or.inl hx1.ne')).comp x
          ((hasDerivAt_id x).add_const 1)
        simpa only [Function.comp_def, id_eq, mul_one] using hcomp
      have hderiv : HasDerivAt ψ (ψ' x) x := by
        convert (h1.const_sub 1).sub ((hasDerivAt_id x).const_mul (p - 1)) using 1
        · rfl
        · dsimp [ψ']; rw [show -(p - 1) - 1 = -p by ring]; ring
      exact hderiv.hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : 1 ≤ x + 1 := by linarith [Set.mem_Ioi.mp hx]
      have hpow : (x + 1) ^ (-p) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos hp1.le (sub_nonpos.mpr hpow)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hle := hanti Set.self_mem_Ici hβ hβ
  dsimp [ψ] at hle; linarith

/-- Upper bound on `bellmanFourVar 𝒯 p f F f 1` (`main.tex` lines 108–117) obtained from
`melas_treeMaximal_ineq_eq0p7` with `β = Real.melasOmega p (f ^ p / F) - 1 ≥ 0`. -/
theorem bellmanFourVar_at_f_one_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ]
    {p f F : ℝ} (hp : 1 < p) (hf : 0 < f) (hfF : f ^ p ≤ F) :
    bellmanFourVar 𝒯 p f F f 1 ≤ ENNReal.ofReal (F * Real.melasOmega p (f ^ p / F) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hfp_pos : 0 < f ^ p := Real.rpow_pos_of_pos hf p
  rcases eq_or_lt_of_le hfF with hFeq | hfF_lt
  · rw [← hFeq, div_self hfp_pos.ne', Real.melasOmega_one hp, Real.one_rpow, mul_one]
    refine bellmanFourVar_le fun φ hmeas hnonneg hf_int hF_int K _ _ ↦ ?_
    have hmax_eq : ∀ x,
        max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) (ENNReal.ofReal f) =
          eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x := fun x ↦ by
      refine max_eq_left ?_
      have hg_eq : (fun y ↦ ENNReal.ofReal |φ y|) = fun y ↦ ENNReal.ofReal (φ y) :=
        funext fun y ↦ by simp only [abs_of_nonneg (hnonneg y)]
      rw [hg_eq, ← hf_int]; exact lintegral_le_eTreeMaximal 𝒯 _ x
    refine (by simp_rw [hmax_eq]; exact setLIntegral_le_lintegral _ _ :
      ∫⁻ x in K, (max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) (ENNReal.ofReal f)) ^ p ∂μ ≤
        ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ).trans ?_
    have hcont : ContinuousAt (fun β : ℝ ↦ ENNReal.ofReal ((β + 1) ^ p * f ^ p)) 0 := by
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      refine ContinuousAt.mul ?_ continuousAt_const
      exact (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by norm_num))
    have htend : Filter.Tendsto (fun β : ℝ ↦ ENNReal.ofReal ((β + 1) ^ p * f ^ p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (f ^ p))) := by
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [zero_add, Real.one_rpow, one_mul] using h0
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have hβ1 : 0 < β + 1 := by linarith
    have hineq := melas_treeMaximal_ineq_eq0p7 𝒯 hp hβ.le hf.le hmeas hnonneg hf_int hF_int
    have hsub_le : f ^ p - f ^ p / (β + 1) ^ (p - 1) ≤ f ^ p * ((p - 1) * β) := by
      have hid : f ^ p - f ^ p / (β + 1) ^ (p - 1) = f ^ p * (1 - (β + 1) ^ (-(p - 1))) := by
        rw [Real.rpow_neg hβ1.le, div_eq_mul_inv]; ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left (one_sub_add_one_rpow_neg_le hp hβ.le) hfp_pos.le
    have hsplit : ENNReal.ofReal (f ^ p) =
        ENNReal.ofReal (f ^ p / (β + 1) ^ (p - 1)) +
          ENNReal.ofReal (f ^ p - f ^ p / (β + 1) ^ (p - 1)) := by
      rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr
        (div_le_self hfp_pos.le (Real.one_le_rpow (by linarith) hp1.le))),
        add_sub_cancel]
    rw [hsplit] at hineq
    have hstep := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hineq
    have hc_pos : 0 < (p - 1) * β / (β + 1) ^ p :=
      div_pos (mul_pos hp1 hβ) (Real.rpow_pos_of_pos hβ1 p)
    have hrhs_le : ENNReal.ofReal (f ^ p - f ^ p / (β + 1) ^ (p - 1)) ≤
        ENNReal.ofReal ((p - 1) * β / (β + 1) ^ p) * ENNReal.ofReal ((β + 1) ^ p * f ^ p) := by
      rw [← ENNReal.ofReal_mul hc_pos.le]
      refine ENNReal.ofReal_le_ofReal (hsub_le.trans ?_)
      have hbp_ne : (β + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hβ1 p).ne'
      rw [show (p - 1) * β / (β + 1) ^ p * ((β + 1) ^ p * f ^ p) =
        f ^ p * ((p - 1) * β) by field_simp [hbp_ne]]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc_pos).ne'
      ENNReal.ofReal_ne_top).mp (hstep.trans hrhs_le)
  · have hF_pos : 0 < F := hfp_pos.trans hfF_lt
    set ω : ℝ := Real.melasOmega p (f ^ p / F)
    have hω_gt1 : 1 < ω := Real.one_lt_melasOmega hp ⟨(div_pos hfp_pos hF_pos).le,
      (div_lt_one hF_pos).mpr hfF_lt⟩
    have hω_pos : 0 < ω := zero_lt_one.trans hω_gt1
    set β : ℝ := ω - 1
    have hβ_pos : 0 < β := sub_pos.mpr hω_gt1
    have hmelas_id : F = f ^ p / ω ^ (p - 1) + ((p - 1) * β / ω ^ p) * (F * ω ^ p) := by
      have hH := Real.melasFunc_melasOmega hp ⟨(div_pos hfp_pos hF_pos).le,
        ((div_lt_one hF_pos).mpr hfF_lt).le⟩
      rw [Real.melasFunc_def] at hH
      change p * ω ^ (p - 1) - (p - 1) * ω ^ p = f ^ p / F at hH
      have hFp : f ^ p = F * (p * ω ^ (p - 1) - (p - 1) * ω ^ p) := by
        rw [hH, mul_div_cancel₀ _ hF_pos.ne']
      have hpow : ω ^ p = ω * ω ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add hω_pos, Real.rpow_one]
      calc F = F * (p - (p - 1) * ω + (p - 1) * (ω - 1)) := by ring
        _ = F * (p * ω ^ (p - 1) - (p - 1) * ω ^ p) / ω ^ (p - 1) +
              ((p - 1) * β / ω ^ p) * (F * ω ^ p) := by
            dsimp only [β]; rw [hpow]
            field_simp [(Real.rpow_pos_of_pos hω_pos (p - 1)).ne', hω_pos.ne']
        _ = f ^ p / ω ^ (p - 1) + ((p - 1) * β / ω ^ p) * (F * ω ^ p) := by rw [← hFp]
    refine bellmanFourVar_le fun φ hmeas hnonneg hf_int hF_int K _ _ ↦ ?_
    have hmax_eq : ∀ x,
        max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) (ENNReal.ofReal f) =
          eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x := fun x ↦ by
      refine max_eq_left ?_
      have hg_eq : (fun y ↦ ENNReal.ofReal |φ y|) = fun y ↦ ENNReal.ofReal (φ y) :=
        funext fun y ↦ by simp only [abs_of_nonneg (hnonneg y)]
      rw [hg_eq, ← hf_int]; exact lintegral_le_eTreeMaximal 𝒯 _ x
    refine (by simp_rw [hmax_eq]; exact setLIntegral_le_lintegral _ _ :
      ∫⁻ x in K, (max (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) (ENNReal.ofReal f)) ^ p ∂μ ≤
        ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ).trans ?_
    have hineq := melas_treeMaximal_ineq_eq0p7 𝒯 hp hβ_pos.le hf.le hmeas hnonneg hf_int hF_int
    rw [sub_add_cancel ω 1] at hineq
    have hconst_pos : 0 < (p - 1) * β / ω ^ p :=
      div_pos (mul_pos hp1 hβ_pos) (Real.rpow_pos_of_pos hω_pos p)
    rw [hmelas_id, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hconst_pos.le] at hineq
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hconst_pos).ne'
      ENNReal.ofReal_ne_top).mp ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hineq)

/-- The Bellman function of three integral variables (`eq:0p8`) associated with `eTreeMaximal 𝒯`. -/
def bellmanThreeVar {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) (p q f A F : ℝ) : ℝ≥0∞ :=
  ⨆ (φ : X → ℝ) (_ : AEStronglyMeasurable φ μ) (_ : ∀ x, 0 ≤ φ x)
    (_ : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f)
    (_ : ∫⁻ x, ENNReal.ofReal (φ x ^ q) ∂μ = ENNReal.ofReal A)
    (_ : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F),
    ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ

/-- Definitional unfolding of `bellmanThreeVar`. -/
theorem bellmanThreeVar_def {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) (p q f A F : ℝ) :
    bellmanThreeVar 𝒯 p q f A F =
      ⨆ (φ : X → ℝ) (_ : AEStronglyMeasurable φ μ) (_ : ∀ x, 0 ≤ φ x)
        (_ : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f)
        (_ : ∫⁻ x, ENNReal.ofReal (φ x ^ q) ∂μ = ENNReal.ofReal A)
        (_ : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F),
        ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ := by rw [bellmanThreeVar]

/-- Any admissible function `φ` provides a lower bound on `bellmanThreeVar`. -/
theorem lintegral_eTreeMaximal_rpow_le_bellmanThreeVar {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {𝒯 : TreeLikeFamily μ} {p q f A F : ℝ} {φ : X → ℝ}
    (hmeas : AEStronglyMeasurable φ μ) (hnonneg : ∀ x, 0 ≤ φ x)
    (hf : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f)
    (hA : ∫⁻ x, ENNReal.ofReal (φ x ^ q) ∂μ = ENNReal.ofReal A)
    (hF : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F) :
    ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ ≤
      bellmanThreeVar 𝒯 p q f A F := by
  rw [bellmanThreeVar_def]
  exact le_iSup_of_le φ (le_iSup_of_le hmeas (le_iSup_of_le hnonneg (le_iSup_of_le hf
    (le_iSup_of_le hA (le_iSup (fun _ : ∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F ↦
      ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ) hF)))))

/-- Upper bound elimination rule for `bellmanThreeVar`. -/
theorem bellmanThreeVar_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {𝒯 : TreeLikeFamily μ} {p q f A F : ℝ} {a : ℝ≥0∞}
    (ha : ∀ φ : X → ℝ, AEStronglyMeasurable φ μ → (∀ x, 0 ≤ φ x) →
      (∫⁻ x, ENNReal.ofReal (φ x) ∂μ = ENNReal.ofReal f) →
      (∫⁻ x, ENNReal.ofReal (φ x ^ q) ∂μ = ENNReal.ofReal A) →
      (∫⁻ x, ENNReal.ofReal (φ x ^ p) ∂μ = ENNReal.ofReal F) →
      ∫⁻ x, (eTreeMaximal 𝒯 (fun y ↦ ENNReal.ofReal |φ y|) x) ^ p ∂μ ≤ a) :
    bellmanThreeVar 𝒯 p q f A F ≤ a := by
  rw [bellmanThreeVar_def]
  exact iSup_le fun φ ↦ iSup_le fun hm ↦ iSup_le fun hn ↦ iSup_le fun hf ↦
    iSup_le fun hA ↦ iSup_le (ha φ hm hn hf hA)

/-- Non-vacuity constant witness for `bellmanThreeVar`. -/
theorem le_bellmanThreeVar_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (𝒯 : TreeLikeFamily μ) [IsProbabilityMeasure μ] {p q f : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f) :
    ENNReal.ofReal (f ^ p) ≤ bellmanThreeVar 𝒯 p q f (f ^ q) (f ^ p) := by
  refine le_trans ?_ (lintegral_eTreeMaximal_rpow_le_bellmanThreeVar
    aestronglyMeasurable_const (fun _ ↦ hf) (by simp) (by simp) (by simp))
  have hcongr : ∀ x,
      (eTreeMaximal 𝒯 (fun _ ↦ ENNReal.ofReal |f|) x) ^ p = ENNReal.ofReal (f ^ p) := fun x ↦ by
    rw [eTreeMaximal_const, abs_of_nonneg hf, ← ENNReal.ofReal_rpow_of_nonneg hf hp]
  simp_rw [hcongr, lintegral_const, measure_univ, mul_one, le_refl]

private lemma dyadicIoc_2_0 : dyadicIoc 2 0 = {x : Set.Ioc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 4} := by
  ext x; simp only [dyadicIoc_def, Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith [x.2.1], by linarith⟩⟩

private lemma dyadicIoc_2_1 :
    dyadicIoc 2 1 = {x : Set.Ioc (0 : ℝ) 1 | 1 / 4 < (x : ℝ) ∧ (x : ℝ) ≤ 1 / 2} := by
  ext x; simp only [dyadicIoc_def, Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma dyadicIoc_1_0 : dyadicIoc 1 0 = {x : Set.Ioc (0 : ℝ) 1 | (x : ℝ) ≤ 1 / 2} := by
  ext x; simp only [dyadicIoc_def, Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith [x.2.1], by linarith⟩⟩

private lemma dyadicIoc_1_1 : dyadicIoc 1 1 = {x : Set.Ioc (0 : ℝ) 1 | 1 / 2 < (x : ℝ)} := by
  ext x; simp only [dyadicIoc_def, Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith [x.2.2]⟩⟩

private lemma setLIntegral_dyadicIoc_const_real {m k : ℕ} (hk : k < 2 ^ m) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ _ in dyadicIoc m k, ENNReal.ofReal c ∂(volume.comap Subtype.val) =
      ENNReal.ofReal (c / (2 : ℝ) ^ m) := by
  rw [setLIntegral_const, volume_comap_dyadicIoc hk, ← ENNReal.ofReal_mul hc]; congr 1; ring

private lemma lintegral_dyadicStep3_real {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) :
    ∫⁻ x : Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (if (x : ℝ) ≤ 1 / 4 then a₀ else a₁) ∂(volume.comap Subtype.val) =
      ENNReal.ofReal ((a₀ + 3 * a₁) / 4) := by
  have heq : (fun x : Set.Ioc (0 : ℝ) 1 ↦ ENNReal.ofReal (if (x : ℝ) ≤ 1 / 4 then a₀ else a₁)) =
      fun x ↦ (dyadicIoc 2 0).indicator (fun _ ↦ ENNReal.ofReal a₀) x +
        ((dyadicIoc 2 1).indicator (fun _ ↦ ENNReal.ofReal a₁) x +
          (dyadicIoc 1 1).indicator (fun _ ↦ ENNReal.ofReal a₁) x) := by
    ext x; rw [dyadicIoc_2_0, dyadicIoc_2_1, dyadicIoc_1_1]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h1 : (x : ℝ) ≤ 1 / 4
    · have h2 : ¬(1 / 4 < (x : ℝ) ∧ (x : ℝ) ≤ 1 / 2) := fun h ↦ by linarith
      have h3 : ¬(1 / 2 < (x : ℝ)) := by linarith
      simp only [h1, h2, h3, ↓reduceIte, add_zero]
    · by_cases h2 : (x : ℝ) ≤ 1 / 2
      · have h3 : 1 / 4 < (x : ℝ) := lt_of_not_ge h1
        have h4 : ¬(1 / 2 < (x : ℝ)) := by linarith
        simp only [h1, h2, h3, h4, and_self, ↓reduceIte, zero_add, add_zero]
      · have h3 : ¬(1 / 4 < (x : ℝ) ∧ (x : ℝ) ≤ 1 / 2) := fun h ↦ h2 h.2
        have h4 : 1 / 2 < (x : ℝ) := lt_of_not_ge h2
        simp only [h1, h3, h4, ↓reduceIte, zero_add]
  rw [heq, lintegral_add_left (measurable_const.indicator (measurableSet_dyadicIoc 2 0)),
    lintegral_add_left (measurable_const.indicator (measurableSet_dyadicIoc 2 1)),
    lintegral_indicator_const (measurableSet_dyadicIoc 2 0),
    lintegral_indicator_const (measurableSet_dyadicIoc 2 1),
    lintegral_indicator_const (measurableSet_dyadicIoc 1 1),
    ← setLIntegral_const (dyadicIoc 2 0), ← setLIntegral_const (dyadicIoc 2 1),
    ← setLIntegral_const (dyadicIoc 1 1),
    setLIntegral_dyadicIoc_const_real (by norm_num) ha₀,
    setLIntegral_dyadicIoc_const_real (by norm_num) ha₁,
    setLIntegral_dyadicIoc_const_real (by norm_num) ha₁,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma setLIntegral_dyadicIoc_rpow3_ge {m k : ℕ} (hk : k < 2 ^ m)
    {g : Set.Ioc (0 : ℝ) 1 → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hlb : ∀ x ∈ dyadicIoc m k, ENNReal.ofReal c ≤ g x) :
    ENNReal.ofReal (c ^ (3 : ℝ) / (2 : ℝ) ^ m) ≤
      ∫⁻ x in dyadicIoc m k, g x ^ (3 : ℝ) ∂(volume.comap Subtype.val) := by
  calc ENNReal.ofReal (c ^ (3 : ℝ) / (2 : ℝ) ^ m)
      = ∫⁻ _ in dyadicIoc m k, ENNReal.ofReal (c ^ (3 : ℝ)) ∂(volume.comap Subtype.val) :=
        (setLIntegral_dyadicIoc_const_real hk (by positivity)).symm
    _ ≤ _ := setLIntegral_mono' (measurableSet_dyadicIoc m k) fun x hx ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg hc (by norm_num : (0 : ℝ) ≤ 3)]
        exact ENNReal.rpow_le_rpow (hlb x hx) (by norm_num : (0 : ℝ) ≤ 3)

/-- Interior non-vacuity witness for `bellmanThreeVar` on `MeasureTheory.dyadicIocTree` with
`p = 3`, `q = 2`, `f = 3 / 2`, `A = 3`, and `F = 15 / 2`. -/
theorem bellmanThreeVar_interior_witness :
    let p : ℝ := 3
    let q : ℝ := 2
    let f : ℝ := 3 / 2
    let A : ℝ := 3
    let F : ℝ := 15 / 2
    1 < q ∧ q < p ∧
      (0 < f ^ q ∧ f ^ q < A ∧
        A < f ^ ((p - q) / (p - 1)) * F ^ ((q - 1) / (p - 1))) ∧
      ENNReal.ofReal F < bellmanThreeVar MeasureTheory.dyadicIocTree p q f A F := by
  dsimp only
  let μ01 : Measure (Set.Ioc (0 : ℝ) 1) := volume.comap Subtype.val
  have : IsProbabilityMeasure μ01 := isProbabilityMeasure_volume_comap_Ioc
  have hdom : (0 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℝ) ∧ (3 / 2 : ℝ) ^ (2 : ℝ) < 3 ∧
      (3 : ℝ) < (3 / 2 : ℝ) ^ (((3 : ℝ) - 2) / (3 - 1)) *
        (15 / 2 : ℝ) ^ (((2 : ℝ) - 1) / (3 - 1)) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [show ((3 : ℝ) - 2) / (3 - 1) = 1 / 2 by norm_num,
      show ((2 : ℝ) - 1) / (3 - 1) = 1 / 2 by norm_num,
      ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow]
    conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let φ : Set.Ioc (0 : ℝ) 1 → ℝ := fun x ↦ if (x : ℝ) ≤ 1 / 4 then 3 else 1
  have hφ_meas : AEStronglyMeasurable φ μ01 :=
    (Measurable.ite (measurableSet_Iic.preimage measurable_subtype_coe)
      measurable_const measurable_const).aestronglyMeasurable
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ by dsimp only [φ]; split_ifs <;> norm_num
  have hφ_1 : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ01 = ENNReal.ofReal (3 / 2) := by
    convert lintegral_dyadicStep3_real (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 1)
      using 2; norm_num
  have hφ_2 : ∫⁻ x, ENNReal.ofReal (φ x ^ (2 : ℝ)) ∂μ01 = ENNReal.ofReal 3 := by
    have heq : (fun x : Set.Ioc (0 : ℝ) 1 ↦ ENNReal.ofReal (φ x ^ (2 : ℝ))) =
        fun x : Set.Ioc (0 : ℝ) 1 ↦ ENNReal.ofReal (if (x : ℝ) ≤ 1 / 4 then (9 : ℝ) else 1) := by
      ext x; dsimp only [φ]; split_ifs <;> norm_num
    rw [heq]; convert lintegral_dyadicStep3_real (by norm_num : (0 : ℝ) ≤ 9)
      (by norm_num : (0 : ℝ) ≤ 1) using 2; norm_num
  have hφ_3 : ∫⁻ x, ENNReal.ofReal (φ x ^ (3 : ℝ)) ∂μ01 = ENNReal.ofReal (15 / 2) := by
    have heq : (fun x : Set.Ioc (0 : ℝ) 1 ↦ ENNReal.ofReal (φ x ^ (3 : ℝ))) =
        fun x : Set.Ioc (0 : ℝ) 1 ↦ ENNReal.ofReal (if (x : ℝ) ≤ 1 / 4 then (27 : ℝ) else 1) := by
      ext x; dsimp only [φ]; split_ifs <;> norm_num
    rw [heq]; convert lintegral_dyadicStep3_real (by norm_num : (0 : ℝ) ≤ 27)
      (by norm_num : (0 : ℝ) ≤ 1) using 2; norm_num
  let fabs : Set.Ioc (0 : ℝ) 1 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |φ y|
  have hfabs_eq : fabs = fun y ↦ ENNReal.ofReal (φ y) :=
    funext fun y ↦ by simp only [fabs, abs_of_nonneg (hφ_nn y)]
  have hc20 : Set.EqOn fabs (fun _ ↦ ENNReal.ofReal 3) (dyadicIoc 2 0) := fun y hy ↦ by
    rw [dyadicIoc_2_0, Set.mem_ofPred_eq] at hy; simp only [hfabs_eq, φ, hy, ↓reduceIte]
  have hc21 : Set.EqOn fabs (fun _ ↦ ENNReal.ofReal 1) (dyadicIoc 2 1) := fun y hy ↦ by
    rw [dyadicIoc_2_1, Set.mem_ofPred_eq] at hy; simp only [hfabs_eq, φ, not_le.mpr hy.1,
      ↓reduceIte]
  have hdisj2 : Disjoint (dyadicIoc 2 0) (dyadicIoc 2 1) := by
    rw [Set.disjoint_left, dyadicIoc_2_0, dyadicIoc_2_1]; intro y h1 h2
    rw [Set.mem_ofPred_eq] at h1 h2; linarith
  have hdisj_a : Disjoint (dyadicIoc 2 0 ∪ dyadicIoc 2 1) (dyadicIoc 1 1) := by
    rw [Set.disjoint_left, dyadicIoc_2_0, dyadicIoc_2_1, dyadicIoc_1_1]
    rintro y (h1 | ⟨_, h2⟩) h3 <;> (rw [Set.mem_ofPred_eq] at *; linarith)
  have h1 : ENNReal.ofReal ((3 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (2 : ℕ)) ≤
      ∫⁻ x in dyadicIoc 2 0, eTreeMaximal dyadicIocTree fabs x ^ (3 : ℝ) ∂μ01 := by
    refine setLIntegral_dyadicIoc_rpow3_ge (by norm_num) (by norm_num) fun x hx ↦ ?_
    have havg : ⨍⁻ y in dyadicIoc 2 0, fabs y ∂μ01 = ENNReal.ofReal 3 := by
      rw [setLAverage_congr_fun (measurableSet_dyadicIoc 2 0) hc20,
        setLAverage_const (by rw [volume_comap_dyadicIoc (by norm_num)]; norm_num)
          (measure_ne_top μ01 _)]
    exact havg.symm.trans_le
      (setLAverage_le_eTreeMaximal dyadicIocTree fabs ⟨⟨0, by norm_num⟩, rfl⟩ hx)
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (2 : ℕ)) ≤
      ∫⁻ x in dyadicIoc 2 1, eTreeMaximal dyadicIocTree fabs x ^ (3 : ℝ) ∂μ01 := by
    refine setLIntegral_dyadicIoc_rpow3_ge (by norm_num) (by norm_num) fun x hx ↦ ?_
    have hx10 : x ∈ dyadicIoc 1 0 := by rw [dyadicIoc_2_1] at hx; rw [dyadicIoc_1_0]; exact hx.2
    have hsplit10 : dyadicIoc 1 0 = dyadicIoc 2 0 ∪ dyadicIoc 2 1 := by
      ext y; rw [Set.mem_union, dyadicIoc_1_0, dyadicIoc_2_0, dyadicIoc_2_1]
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hy ↦ if h : (y : ℝ) ≤ 1 / 4 then Or.inl h else Or.inr ⟨lt_of_not_ge h, hy⟩,
        by rintro (h | ⟨_, h⟩) <;> linarith⟩
    have havg : ⨍⁻ y in dyadicIoc 1 0, fabs y ∂μ01 = ENNReal.ofReal 2 := by
      have hnum : ∫⁻ y in dyadicIoc 1 0, fabs y ∂μ01 = ENNReal.ofReal 1 := by
        rw [hsplit10, lintegral_union (measurableSet_dyadicIoc 2 1) hdisj2,
          setLIntegral_congr_fun (measurableSet_dyadicIoc 2 0) hc20,
          setLIntegral_congr_fun (measurableSet_dyadicIoc 2 1) hc21,
          setLIntegral_dyadicIoc_const_real (by norm_num) (by norm_num),
          setLIntegral_dyadicIoc_const_real (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [setLAverage_eq, hnum, volume_comap_dyadicIoc (m := 1) (k := 0) (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    exact havg.symm.trans_le
      (setLAverage_le_eTreeMaximal dyadicIocTree fabs ⟨⟨0, by norm_num⟩, rfl⟩ hx10)
  have h3 : ENNReal.ofReal ((3 / 2 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (1 : ℕ)) ≤
      ∫⁻ x in dyadicIoc 1 1, eTreeMaximal dyadicIocTree fabs x ^ (3 : ℝ) ∂μ01 :=
    setLIntegral_dyadicIoc_rpow3_ge (by norm_num) (by norm_num) fun x _ ↦
      (hfabs_eq ▸ hφ_1).symm.trans_le (lintegral_le_eTreeMaximal dyadicIocTree fabs x)
  have hint_gt : ENNReal.ofReal (15 / 2) <
      ∫⁻ x, eTreeMaximal dyadicIocTree fabs x ^ (3 : ℝ) ∂μ01 := by
    have h167 : ENNReal.ofReal (15 / 2) <
        ENNReal.ofReal ((3 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (2 : ℕ)) +
          ENNReal.ofReal ((2 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (2 : ℕ)) +
          ENNReal.ofReal ((3 / 2 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (1 : ℕ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      norm_num
    refine h167.trans_le ((add_le_add (add_le_add h1 h2) h3).trans ?_)
    rw [← lintegral_union (measurableSet_dyadicIoc 2 1) hdisj2,
      ← lintegral_union (measurableSet_dyadicIoc 1 1) hdisj_a]
    exact setLIntegral_le_lintegral _ _
  exact ⟨by norm_num, by norm_num, hdom, hint_gt.trans_le
    (lintegral_eTreeMaximal_rpow_le_bellmanThreeVar hφ_meas hφ_nn hφ_1 hφ_2 hφ_3)⟩

end TreeMaximalAndBellman

/-! ### 4. Normalized Parameters and Domain Equivalence -/

section Parameters

/-- Normalized parameter `s₁ = x^p / (κ^(p - 1) * z)`. -/
def s1Param (p κ x z : ℝ) : ℝ := x ^ p / (κ ^ (p - 1) * z)

/-- Definitional unfolding of `s1Param`. -/
theorem s1Param_def (p κ x z : ℝ) : s1Param p κ x z = x ^ p / (κ ^ (p - 1) * z) := by rw [s1Param]

/-- Positivity of `s1Param` for positive parameters `κ`, `x`, and `z`. -/
theorem s1Param_pos {p κ x z : ℝ} (hκ : 0 < κ) (hx : 0 < x) (hz : 0 < z) :
    0 < s1Param p κ x z := by
  rw [s1Param_def]
  exact div_pos (Real.rpow_pos_of_pos hx p) (mul_pos (Real.rpow_pos_of_pos hκ (p - 1)) hz)

/-- Normalized parameter `s₂ = x^q / (κ^(q - 1) * y)`. -/
def s2Param (q κ x y : ℝ) : ℝ := x ^ q / (κ ^ (q - 1) * y)

/-- Definitional unfolding of `s2Param`. -/
theorem s2Param_def (q κ x y : ℝ) : s2Param q κ x y = x ^ q / (κ ^ (q - 1) * y) := by rw [s2Param]

/-- Positivity of `s2Param` for positive parameters `κ`, `x`, and `y`. -/
theorem s2Param_pos {q κ x y : ℝ} (hκ : 0 < κ) (hx : 0 < x) (hy : 0 < y) :
    0 < s2Param q κ x y := by
  rw [s2Param_def]
  exact div_pos (Real.rpow_pos_of_pos hx q) (mul_pos (Real.rpow_pos_of_pos hκ (q - 1)) hy)

/-- Exponent-inversion equivalence `s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ ↔ s₁ ≤ s₂ ^ ((p - 1) / (q - 1))`
for `1 < q < p` and nonnegative `s₁, s₂`. -/
theorem s1_le_rpow_iff_rpow_le_s2 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    s₁ ^ ((q - 1) / (p - 1)) ≤ s₂ ↔ s₁ ≤ s₂ ^ ((p - 1) / (q - 1)) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hqp)
  have hαβ : ((q - 1) / (p - 1)) * ((p - 1) / (q - 1)) = 1 := by field_simp [hq1.ne', hp1.ne']
  have hβα : ((p - 1) / (q - 1)) * ((q - 1) / (p - 1)) = 1 := by field_simp [hq1.ne', hp1.ne']
  constructor
  · intro h
    calc s₁ = s₁ ^ (((q - 1) / (p - 1)) * ((p - 1) / (q - 1))) := by rw [hαβ, Real.rpow_one]
      _ = (s₁ ^ ((q - 1) / (p - 1))) ^ ((p - 1) / (q - 1)) := Real.rpow_mul hs₁ _ _
      _ ≤ s₂ ^ ((p - 1) / (q - 1)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hs₁ _) h (div_pos hp1 hq1).le
  · intro h
    calc s₁ ^ ((q - 1) / (p - 1))
        ≤ (s₂ ^ ((p - 1) / (q - 1))) ^ ((q - 1) / (p - 1)) :=
          Real.rpow_le_rpow hs₁ h (div_pos hq1 hp1).le
      _ = s₂ ^ (((p - 1) / (q - 1)) * ((q - 1) / (p - 1))) := (Real.rpow_mul hs₂ _ _).symm
      _ = s₂ := by rw [hβα, Real.rpow_one]

/-- Strict ordering `s₁ < s₂` from `0 < s₁`, `0 ≤ s₂ < 1`, and `s₁ ≤ s₂ ^ ((p - 1) / (q - 1))`. -/
theorem s1_lt_s2_of_le_rpow {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : 0 < s₁) (hs₂₀ : 0 ≤ s₂) (hs₂₁ : s₂ < 1)
    (hle : s₁ ≤ s₂ ^ ((p - 1) / (q - 1))) : s₁ < s₂ := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hqp)
  have hgt1 : 1 < (p - 1) / (q - 1) := by rw [one_lt_div hq1]; linarith
  have hs₂_pos : 0 < s₂ := by
    by_contra hle0
    rw [le_antisymm (not_lt.mp hle0) hs₂₀, Real.zero_rpow (div_pos hp1 hq1).ne'] at hle
    exact (hs₁.trans_le hle).false
  exact hle.trans_lt (by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hs₂_pos hs₂₁ hgt1)

/-- Strict ordering `s₁ < s₂` from `0 < s₁`, `s₂ < 1`, and `s₁ ^ ((q - 1) / (p - 1)) ≤ s₂`. -/
theorem s1_lt_s2_of_rpow_le {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : 0 < s₁) (hs₂ : s₂ < 1)
    (hle : s₁ ^ ((q - 1) / (p - 1)) ≤ s₂) : s₁ < s₂ := by
  have hs₂_pos : 0 < s₂ := (Real.rpow_pos_of_pos hs₁ _).trans_le hle
  exact s1_lt_s2_of_le_rpow hq hqp hs₁ hs₂_pos.le hs₂
    ((s1_le_rpow_iff_rpow_le_s2 hq hqp hs₁.le hs₂_pos.le).mp hle)

/-- Exact equivalence between the integral-moment domain `(x, y, z)` and `(s₁, s₂)`. -/
theorem threeVarDomain_iff {p q κ x y z : ℝ}
    (hq : 1 < q) (hqp : q < p) (hκ : 0 < κ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (x ^ q / κ ^ (q - 1) < y ∧ y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) ↔
      (0 < (s1Param p κ x z) ^ ((q - 1) / (p - 1)) ∧
        (s1Param p κ x z) ^ ((q - 1) / (p - 1)) ≤ s2Param q κ x y ∧
        s2Param q κ x y < 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (hq.trans hqp)
  have hκp1 : 0 < κ ^ (p - 1) := Real.rpow_pos_of_pos hκ (p - 1)
  have hκq1 : 0 < κ ^ (q - 1) := Real.rpow_pos_of_pos hκ (q - 1)
  have hpart1 : x ^ q / κ ^ (q - 1) < y ↔ s2Param q κ x y < 1 := by
    rw [s2Param_def, div_lt_one (mul_pos hκq1 hy), div_lt_iff₀ hκq1, mul_comm y (κ ^ (q - 1))]
  have hs1_eq : (s1Param p κ x z) ^ ((q - 1) / (p - 1)) =
      x ^ (p * ((q - 1) / (p - 1))) / (κ ^ (q - 1) * z ^ ((q - 1) / (p - 1))) := by
    rw [s1Param_def, Real.div_rpow (Real.rpow_nonneg hx.le p) (mul_pos hκp1 hz).le,
      Real.mul_rpow hκp1.le hz.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hκ.le,
      show (p - 1) * ((q - 1) / (p - 1)) = q - 1 by field_simp [hp1.ne']]
  have hpart2 :
      y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1)) ↔
        (s1Param p κ x z) ^ ((q - 1) / (p - 1)) ≤ s2Param q κ x y := by
    rw [hs1_eq, s2Param_def, div_le_div_iff₀
      (mul_pos hκq1 (Real.rpow_pos_of_pos hz _)) (mul_pos hκq1 hy),
      show x ^ q = x ^ ((p - q) / (p - 1)) * x ^ (p * ((q - 1) / (p - 1))) by
        rw [← Real.rpow_add hx]; congr 1; field_simp [hp1.ne']; ring,
      show x ^ (p * ((q - 1) / (p - 1))) * (κ ^ (q - 1) * y) =
        (x ^ (p * ((q - 1) / (p - 1))) * κ ^ (q - 1)) * y by ring,
      show x ^ ((p - q) / (p - 1)) * x ^ (p * ((q - 1) / (p - 1))) *
          (κ ^ (q - 1) * z ^ ((q - 1) / (p - 1))) =
        (x ^ (p * ((q - 1) / (p - 1))) * κ ^ (q - 1)) *
          (x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) by ring,
      mul_le_mul_iff_right₀ (mul_pos (Real.rpow_pos_of_pos hx _) hκq1)]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨Real.rpow_pos_of_pos (s1Param_pos hκ hx hz) _, hpart2.mp h2, hpart1.mp h1⟩,
    fun ⟨_, h2, h1⟩ ↦ ⟨hpart1.mpr h1, hpart2.mpr h2⟩⟩

/-- Concrete non-vacuity witness showing the three-variable parameter domain is non-empty and
satisfies `s₁ < s₂ < 1` (`p = 3, q = 2, κ = 1, x = 3/2, y = 5/2, z = 9/2`). -/
theorem threeVarDomain_witness :
    let p : ℝ := 3
    let q : ℝ := 2
    let κ : ℝ := 1
    let x : ℝ := 3 / 2
    let y : ℝ := 5 / 2
    let z : ℝ := 9 / 2
    1 < q ∧ q < p ∧ 0 < κ ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      (x ^ q / κ ^ (q - 1) < y ∧ y ≤ x ^ ((p - q) / (p - 1)) * z ^ ((q - 1) / (p - 1))) ∧
      (0 < (s1Param p κ x z) ^ ((q - 1) / (p - 1)) ∧
        (s1Param p κ x z) ^ ((q - 1) / (p - 1)) ≤ s2Param q κ x y ∧
        s2Param q κ x y < 1) ∧
      s1Param p κ x z < s2Param q κ x y := by
  have hs₁ : s1Param 3 1 (3 / 2) (9 / 2) = 3 / 4 := by rw [s1Param_def]; norm_num
  have hs₂ : s2Param 2 1 (3 / 2) (5 / 2) = 9 / 10 := by rw [s2Param_def]; norm_num
  have hrhs : 0 < (s1Param 3 1 (3 / 2) (9 / 2)) ^ ((2 - 1) / (3 - 1 : ℝ)) ∧
      (s1Param 3 1 (3 / 2) (9 / 2)) ^ ((2 - 1) / (3 - 1 : ℝ)) ≤ s2Param 2 1 (3 / 2) (5 / 2) ∧
      s2Param 2 1 (3 / 2) (5 / 2) < 1 := by
    rw [hs₁, hs₂]
    refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_, by norm_num⟩
    rw [← Real.sqrt_sq (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) _),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    (threeVarDomain_iff (p := 3) (q := 2) (κ := 1) (x := 3 / 2) (y := 5 / 2) (z := 9 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mpr hrhs, hrhs, ?_⟩
  rw [hs₁, hs₂]; norm_num

end Parameters

end Papers.arxiv_2501_14235

end
