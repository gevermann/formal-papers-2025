module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Ground state energies of
   multipartite $p$-spin models -- partially lifted RDT view", arXiv:2509.05916,
   https://arxiv.org/abs/2509.05916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Definitions for Multipartite $p$-Spin Ground State Energies

Core definitions and API lemmas for the multipartite and single-partite $p$-spin models,
Gaussian comparison quantities, and spherical/Ising large-deviation rate functions from
Stojnic (`arXiv:2509.05916`).

## Main declarations

* `Papers.arxiv_2509_05916.unitSphere`, `Papers.arxiv_2509_05916.isingCube`: spherical and
  Ising spin constraint sets in `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2509_05916.stdGaussianOn`: product law of independent standard normal variables.
* `Papers.arxiv_2509_05916.spinForm`, `Papers.arxiv_2509_05916.flexSpinForm`,
  `Papers.arxiv_2509_05916.singleSpinForm`: multipartite and single-partite $p$-spin Hamiltonians.
* `Papers.arxiv_2509_05916.varphi`, `Papers.arxiv_2509_05916.xi`,
  `Papers.arxiv_2509_05916.xiU`, `Papers.arxiv_2509_05916.xiL`,
  `Papers.arxiv_2509_05916.xiL0`, `Papers.arxiv_2509_05916.flexVarphi`,
  `Papers.arxiv_2509_05916.flexXi`, `Papers.arxiv_2509_05916.flexXiU`,
  `Papers.arxiv_2509_05916.flexXiL`: finite-$n$ (equal- and unequal-dimension) multipartite
  log-MGF and expectation quantities.
* `Papers.arxiv_2509_05916.zeta`, `Papers.arxiv_2509_05916.xiU0`,
  `Papers.arxiv_2509_05916.xiL0Single`, `Papers.arxiv_2509_05916.xiL0SingleC3`:
  single-partite specialization quantities.
* `Papers.arxiv_2509_05916.uStar`, `Papers.arxiv_2509_05916.phiSph`,
  `Papers.arxiv_2509_05916.sphGammaHat`, `Papers.arxiv_2509_05916.phi1Sph`,
  `Papers.arxiv_2509_05916.sphGSObj`, `Papers.arxiv_2509_05916.uGSSph`:
  spherical LDP rate function and ground-state threshold.
* `Papers.arxiv_2509_05916.phiIsingObj`, `Papers.arxiv_2509_05916.phiIsingObjLit`,
  `Papers.arxiv_2509_05916.phiIsing`, `Papers.arxiv_2509_05916.isingGSObj`,
  `Papers.arxiv_2509_05916.uGSSk`: Ising LDP rate function and ground-state threshold.

## Source correspondence

* `multpartsph.tex`: Equations `(eq:inteq1)`–`(eq:inteq1c)`,
  `(eq:thm1eq1)`, `Remark 2`, `(eq:cor1eq2)`, `(eq:cor1eq5)`,
  `(eq:ldpeq1)`, `(eq:cor2eq1)`, `(eq:thm3eq0)`, `(eq:ldpeq4a)`, `(eq:ldpeq5)`,
  `(eq:ldpeq18)`–`(eq:ldpeq18a)`, `(eq:thmeq00a)`, `(eq:thm4eq0)`, `(eq:ldpeq21)`, and
  `(eq:ldpeq25)`.

## Formalization Notes

* `phiIsingObjLit` preserves the literal misplaced parenthesis in `(eq:thmeq00a)`
  (`multpartsph.tex:1781`) for disproof in `IsingLDP.lean`, while `phiIsingObj` implements the
  intended objective matching `(eq:thm4eq0)` and `(eq:ldpeq21)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2509_05916

/-! ### Spin sets and Gaussian laws -/

/-- The unit sphere `𝕊^n = {x ∈ ℝ^n | ‖x‖₂ = 1}` in `EuclideanSpace ℝ (Fin n)`. -/
def unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1

/-- Definitional unfolding of `unitSphere`. -/
theorem unitSphere_def (n : ℕ) :
    unitSphere n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by rfl

/-- Membership characterization for `unitSphere`. -/
@[simp]
theorem mem_unitSphere_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitSphere n ↔ ‖x‖ = 1 := by
  simp [unitSphere_def]

/-- Sum-of-squares characterization of `unitSphere`. -/
theorem mem_unitSphere_iff_sum_sq {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitSphere n ↔ ∑ i : Fin n, x i ^ 2 = 1 := by
  rw [mem_unitSphere_iff, EuclideanSpace.norm_eq]
  constructor
  · intro h
    have hsq : Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2) ^ 2 = 1 ^ 2 := by rw [h]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  · intro h
    simp [Real.norm_eq_abs, sq_abs, h]

/-- Nonemptiness of `unitSphere n` for `1 ≤ n`. -/
theorem unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) : (unitSphere n).Nonempty := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ if i = i₀ then (1 : ℝ) else 0), ?_⟩
  rw [mem_unitSphere_iff_sum_sq]
  simp [i₀]

/-- The scaled binary hypercube `𝔹^n = {x ∈ ℝ^n | ∀ i, x_i^2 = 1 / n}`. -/
def isingCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ^ 2 = (n : ℝ)⁻¹}

/-- Definitional unfolding of `isingCube`. -/
theorem isingCube_def (n : ℕ) :
    isingCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ^ 2 = (n : ℝ)⁻¹} := by rfl

/-- Membership characterization for `isingCube`. -/
@[simp]
theorem mem_isingCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ isingCube n ↔ ∀ i : Fin n, x i ^ 2 = (n : ℝ)⁻¹ := by rfl

/-- For `1 ≤ n`, every point of `isingCube n` lies on `unitSphere n`. -/
theorem isingCube_subset_unitSphere {n : ℕ} (hn : 1 ≤ n) : isingCube n ⊆ unitSphere n := by
  intro x hx
  rw [mem_unitSphere_iff_sum_sq]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [mem_isingCube_iff.mp hx]
  simp [hne]

/-- Nonemptiness of `isingCube n` for all `n`. -/
theorem isingCube_nonempty (n : ℕ) : (isingCube n).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹), ?_⟩
  rw [mem_isingCube_iff]
  intro i
  simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Product law of i.i.d. standard normal random variables indexed by `ι`. -/
def stdGaussianOn (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

/-- Definitional unfolding of `stdGaussianOn`. -/
theorem stdGaussianOn_def (ι : Type*) [Fintype ι] :
    stdGaussianOn ι = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by rfl

/-- `stdGaussianOn ι` is a probability measure whenever `ι` is finite. -/
instance instIsProbabilityMeasureStdGaussianOn {ι : Type*} [Fintype ι] :
    IsProbabilityMeasure (stdGaussianOn ι) := by
  rw [stdGaussianOn_def]
  infer_instance

/-! ### $p$-spin Hamiltonians and comparison functionals -/

/-- Multipartite $p$-spin interaction form `∑_{i_1,...,i_p} A_{i_1,...,i_p} ∏_j x^{(j)}_{i_j}`
with equal dimensions `n`. -/
def spinForm {p n : ℕ} (A : (Fin p → Fin n) → ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin p → Fin n, A i * ∏ j : Fin p, x j (i j)

/-- Definitional unfolding of `spinForm`. -/
theorem spinForm_def {p n : ℕ} (A : (Fin p → Fin n) → ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin n)) :
    spinForm A x = ∑ i : Fin p → Fin n, A i * ∏ j : Fin p, x j (i j) := by rfl

/-- Unequal-dimension multipartite $p$-spin interaction form (`Remark 2`). -/
def flexSpinForm {p : ℕ} {n : Fin p → ℕ} (A : ((j : Fin p) → Fin (n j)) → ℝ)
    (x : (j : Fin p) → EuclideanSpace ℝ (Fin (n j))) : ℝ :=
  ∑ i : (j : Fin p) → Fin (n j), A i * ∏ j : Fin p, x j (i j)

/-- Definitional unfolding of `flexSpinForm`. -/
theorem flexSpinForm_def {p : ℕ} {n : Fin p → ℕ} (A : ((j : Fin p) → Fin (n j)) → ℝ)
    (x : (j : Fin p) → EuclideanSpace ℝ (Fin (n j))) :
    flexSpinForm A x = ∑ i : (j : Fin p) → Fin (n j), A i * ∏ j : Fin p, x j (i j) := by rfl

/-- Specialization of `flexSpinForm` to constant dimension `n`. -/
theorem flexSpinForm_const {p n : ℕ} (A : (Fin p → Fin n) → ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin n)) :
    flexSpinForm (n := fun _ ↦ n) A x = spinForm A x := by rfl

/-- Single-partite $p$-spin interaction form `∑_{i_1,...,i_p} A_{i_1,...,i_p} ∏_k x_{i_k}`. -/
def singleSpinForm {p n : ℕ} (A : (Fin p → Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin p → Fin n, A i * ∏ k : Fin p, x (i k)

/-- Definitional unfolding of `singleSpinForm`. -/
theorem singleSpinForm_def {p n : ℕ} (A : (Fin p → Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    singleSpinForm A x = ∑ i : Fin p → Fin n, A i * ∏ k : Fin p, x (i k) := by rfl

/-- `singleSpinForm A x` equals `spinForm A (fun _ ↦ x)`. -/
theorem singleSpinForm_eq_spinForm {p n : ℕ} (A : (Fin p → Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    singleSpinForm A x = spinForm A (fun _ ↦ x) := by rfl

/-- Ground state energy function `φ(p; S̄, n)(A)` from `(eq:thm1eq1)`. -/
def varphi (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (A : (Fin p → Fin n) → ℝ) : ℝ :=
  ⨆ x : (j : Fin p) → ↥(S j), spinForm A (fun j ↦ (x j : EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `varphi`. -/
theorem varphi_def (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (A : (Fin p → Fin n) → ℝ) :
    varphi p n S A =
      ⨆ x : (j : Fin p) → ↥(S j), spinForm A (fun j ↦ (x j : EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- Finite-$n$ log-MGF normalized energy `ξ(p; S̄, n, c_3)` from `(eq:thm1eq1)`. -/
def xi (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * c3⁻¹ *
    Real.log (∫ A, Real.exp (c3 * varphi p n S A) ∂stdGaussianOn (Fin p → Fin n))

/-- Definitional unfolding of `xi`. -/
theorem xi_def (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xi p n S c3 = (Real.sqrt n)⁻¹ * c3⁻¹ *
      Real.log (∫ A, Real.exp (c3 * varphi p n S A) ∂stdGaussianOn (Fin p → Fin n)) := by rfl

/-- Upper comparison bound `ξ_u(p; S̄, n, c_3)` from `(eq:thm1eq1)`. -/
def xiU (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * (-(c3 / 2) * ((p : ℝ) - 1) +
    c3⁻¹ * Real.log (∫ g, Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
      ∑ j : Fin p, ∑ i : Fin n, g (j, i) * (x j : EuclideanSpace ℝ (Fin n)) i)
      ∂stdGaussianOn (Fin p × Fin n)))

/-- Definitional unfolding of `xiU`. -/
theorem xiU_def (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xiU p n S c3 = (Real.sqrt n)⁻¹ * (-(c3 / 2) * ((p : ℝ) - 1) +
      c3⁻¹ * Real.log (∫ g, Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
        ∑ j : Fin p, ∑ i : Fin n, g (j, i) * (x j : EuclideanSpace ℝ (Fin n)) i)
        ∂stdGaussianOn (Fin p × Fin n))) := by rfl

/-- Lower comparison bound `ξ_l(p; S̄, n, c_3)` from `(eq:thm1eq1)`. -/
def xiL (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * c3⁻¹ * Real.log (∫ A, Real.exp ((Real.sqrt p)⁻¹ * c3 *
    ⨆ x : (j : Fin p) → ↥(S j),
      ∑ j : Fin p, singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n)))
    ∂stdGaussianOn (Fin p × (Fin p → Fin n)))

/-- Definitional unfolding of `xiL`. -/
theorem xiL_def (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xiL p n S c3 = (Real.sqrt n)⁻¹ * c3⁻¹ * Real.log (∫ A, Real.exp ((Real.sqrt p)⁻¹ * c3 *
      ⨆ x : (j : Fin p) → ↥(S j),
        ∑ j : Fin p, singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n)))
      ∂stdGaussianOn (Fin p × (Fin p → Fin n))) := by rfl

/-- Expectation limit `ξ_l(p; S̄, n, 0)` from `(eq:cor1eq2)`. -/
def xiL0 (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (Real.sqrt (p * n))⁻¹ * ∫ A, (⨆ x : (j : Fin p) → ↥(S j),
    ∑ j : Fin p, singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n)))
    ∂stdGaussianOn (Fin p × (Fin p → Fin n))

/-- Definitional unfolding of `xiL0`. -/
theorem xiL0_def (p n : ℕ) (S : Fin p → Set (EuclideanSpace ℝ (Fin n))) :
    xiL0 p n S = (Real.sqrt (p * n))⁻¹ * ∫ A, (⨆ x : (j : Fin p) → ↥(S j),
      ∑ j : Fin p, singleSpinForm (fun idx ↦ A (j, idx)) (x j : EuclideanSpace ℝ (Fin n)))
      ∂stdGaussianOn (Fin p × (Fin p → Fin n)) := by rfl

/-- Unequal-dimension ground-state supremum `φ_flex(p; S̄, n)(A)` (`Remark 2`). -/
def flexVarphi {p : ℕ} {n : Fin p → ℕ}
    (S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j))))
    (A : ((j : Fin p) → Fin (n j)) → ℝ) : ℝ :=
  ⨆ x : (j : Fin p) → ↥(S j), flexSpinForm A (fun j ↦ (x j : EuclideanSpace ℝ (Fin (n j))))

/-- Definitional unfolding of `flexVarphi`. -/
theorem flexVarphi_def {p : ℕ} {n : Fin p → ℕ}
    (S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j))))
    (A : ((j : Fin p) → Fin (n j)) → ℝ) :
    flexVarphi S A =
      ⨆ x : (j : Fin p) → ↥(S j),
        flexSpinForm A (fun j ↦ (x j : EuclideanSpace ℝ (Fin (n j)))) := by rfl

/-- Unequal-dimension unnormalized log-MGF energy (`Remark 2`). -/
def flexXi (p : ℕ) (n : Fin p → ℕ)
    (S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))) (c3 : ℝ) : ℝ :=
  c3⁻¹ * Real.log (∫ A, Real.exp (c3 * flexVarphi S A)
    ∂stdGaussianOn ((j : Fin p) → Fin (n j)))

/-- Definitional unfolding of `flexXi`. -/
theorem flexXi_def (p : ℕ) (n : Fin p → ℕ)
    (S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))) (c3 : ℝ) :
    flexXi p n S c3 = c3⁻¹ * Real.log (∫ A, Real.exp (c3 * flexVarphi S A)
      ∂stdGaussianOn ((j : Fin p) → Fin (n j))) := by rfl

/-- Unequal-dimension unnormalized upper comparison bound (`Remark 2`). -/
def flexXiU (p : ℕ) (n : Fin p → ℕ)
    (S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))) (c3 : ℝ) : ℝ :=
  -(c3 / 2) * ((p : ℝ) - 1) +
    c3⁻¹ * Real.log (∫ g, Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
      ∑ j : Fin p, ∑ i : Fin (n j), g ⟨j, i⟩ * (x j : EuclideanSpace ℝ (Fin (n j))) i)
      ∂stdGaussianOn ((j : Fin p) × Fin (n j)))

/-- Definitional unfolding of `flexXiU`. -/
theorem flexXiU_def (p : ℕ) (n : Fin p → ℕ)
    (S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))) (c3 : ℝ) :
    flexXiU p n S c3 = -(c3 / 2) * ((p : ℝ) - 1) +
      c3⁻¹ * Real.log (∫ g, Real.exp (c3 * ⨆ x : (j : Fin p) → ↥(S j),
        ∑ j : Fin p, ∑ i : Fin (n j), g ⟨j, i⟩ * (x j : EuclideanSpace ℝ (Fin (n j))) i)
        ∂stdGaussianOn ((j : Fin p) × Fin (n j))) := by rfl

/-- Unequal-dimension unnormalized lower comparison bound (`Remark 2`). -/
def flexXiL (p : ℕ) (n : Fin p → ℕ)
    (S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))) (c3 : ℝ) : ℝ :=
  c3⁻¹ * Real.log (∫ A, Real.exp ((Real.sqrt p)⁻¹ * c3 *
    ⨆ x : (j : Fin p) → ↥(S j),
      ∑ j : Fin p,
        singleSpinForm (fun idx ↦ A ⟨j, idx⟩) (x j : EuclideanSpace ℝ (Fin (n j))))
    ∂stdGaussianOn ((j : Fin p) × (Fin p → Fin (n j))))

/-- Definitional unfolding of `flexXiL`. -/
theorem flexXiL_def (p : ℕ) (n : Fin p → ℕ)
    (S : (j : Fin p) → Set (EuclideanSpace ℝ (Fin (n j)))) (c3 : ℝ) :
    flexXiL p n S c3 = c3⁻¹ * Real.log (∫ A, Real.exp ((Real.sqrt p)⁻¹ * c3 *
      ⨆ x : (j : Fin p) → ↥(S j),
        ∑ j : Fin p,
          singleSpinForm (fun idx ↦ A ⟨j, idx⟩) (x j : EuclideanSpace ℝ (Fin (n j))))
      ∂stdGaussianOn ((j : Fin p) × (Fin p → Fin (n j)))) := by rfl

/-- Single-partite normalized energy `ζ(p; S, n)(A)` from `(eq:ldpeq1)`. -/
def zeta (p n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : (Fin p → Fin n) → ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * ⨆ x : ↥S, singleSpinForm A (x : EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `zeta`. -/
theorem zeta_def (p n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (A : (Fin p → Fin n) → ℝ) :
    zeta p n S A =
      (Real.sqrt n)⁻¹ * ⨆ x : ↥S, singleSpinForm A (x : EuclideanSpace ℝ (Fin n)) := by rfl

/-- Single-partite upper bound `ξ_u^0(p; S, n, c_3)` from `(eq:cor1eq5)` and `(eq:cor2eq1)`. -/
def xiU0 (p n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) : ℝ :=
  (Real.sqrt p / Real.sqrt n) * (-(c3 / 2) * ((p : ℝ) - 1) +
    c3⁻¹ * Real.log (∫ g, Real.exp (c3 * Real.sqrt p *
      ⨆ x : ↥S, ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
      ∂stdGaussianOn (Fin n)))

/-- Definitional unfolding of `xiU0`. -/
theorem xiU0_def (p n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xiU0 p n S c3 = (Real.sqrt p / Real.sqrt n) * (-(c3 / 2) * ((p : ℝ) - 1) +
      c3⁻¹ * Real.log (∫ g, Real.exp (c3 * Real.sqrt p *
        ⨆ x : ↥S, ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i)
        ∂stdGaussianOn (Fin n))) := by rfl

/-- Single-partite lower expectation bound `ξ_l^0(p; S, n)` from `(eq:cor1eq5)`. -/
def xiL0Single (p n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (Real.sqrt p / Real.sqrt n) *
    ∫ A, (⨆ x : ↥S, singleSpinForm A (x : EuclideanSpace ℝ (Fin n)))
      ∂stdGaussianOn (Fin p → Fin n)

/-- Definitional unfolding of `xiL0Single`. -/
theorem xiL0Single_def (p n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    xiL0Single p n S = (Real.sqrt p / Real.sqrt n) *
      ∫ A, (⨆ x : ↥S, singleSpinForm A (x : EuclideanSpace ℝ (Fin n)))
        ∂stdGaussianOn (Fin p → Fin n) := by rfl

/-- Single-partite log-MGF lower quantity `ξ_l^0(p; S, n, c_3)` from `(eq:cor2eq1)`. -/
def xiL0SingleC3 (p n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) : ℝ :=
  (Real.sqrt p / Real.sqrt n) * c3⁻¹ *
    Real.log (∫ A, Real.exp (c3 * Real.sqrt n * zeta p n S A) ∂stdGaussianOn (Fin p → Fin n))

/-- Definitional unfolding of `xiL0SingleC3`. -/
theorem xiL0SingleC3_def (p n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) (c3 : ℝ) :
    xiL0SingleC3 p n S c3 = (Real.sqrt p / Real.sqrt n) * c3⁻¹ *
      Real.log (∫ A, Real.exp (c3 * Real.sqrt n * zeta p n S A)
        ∂stdGaussianOn (Fin p → Fin n)) := by rfl

/-! ### Spherical and Ising rate functions and thresholds -/

/-- Threshold energy `u_* = 2 √((p - 1) / p)` from `(eq:thm3eq0)`. -/
def uStar (p : ℕ) : ℝ :=
  2 * Real.sqrt (((p : ℝ) - 1) / p)

/-- Definitional unfolding of `uStar`. -/
theorem uStar_def (p : ℕ) : uStar p = 2 * Real.sqrt (((p : ℝ) - 1) / p) := by rfl

/-- Spherical LDP rate bound `φ_{𝕊^n}(p, u)` from `(eq:thm3eq0)`. -/
def phiSph (p : ℕ) (u : ℝ) : ℝ :=
  2⁻¹ * Real.log ((p : ℝ) - 1) - ((p : ℝ) - 2) / (4 * ((p : ℝ) - 1)) * u ^ 2 -
    Real.sqrt (u ^ 2 - uStar p ^ 2) / uStar p ^ 2 * u +
    Real.log ((u + Real.sqrt (u ^ 2 - uStar p ^ 2)) / uStar p)

/-- Definitional unfolding of `phiSph`. -/
theorem phiSph_def (p : ℕ) (u : ℝ) :
    phiSph p u = 2⁻¹ * Real.log ((p : ℝ) - 1) - ((p : ℝ) - 2) / (4 * ((p : ℝ) - 1)) * u ^ 2 -
      Real.sqrt (u ^ 2 - uStar p ^ 2) / uStar p ^ 2 * u +
      Real.log ((u + Real.sqrt (u ^ 2 - uStar p ^ 2)) / uStar p) := by rfl

/-- Optimal inner tilt parameter `γ̂ = (c_3 √p + √(c_3^2 p + 4)) / 4` from `(eq:ldpeq5)`. -/
def sphGammaHat (p : ℕ) (c3 : ℝ) : ℝ :=
  (c3 * Real.sqrt p + Real.sqrt (c3 ^ 2 * p + 4)) / 4

/-- Definitional unfolding of `sphGammaHat`. -/
theorem sphGammaHat_def (p : ℕ) (c3 : ℝ) :
    sphGammaHat p c3 = (c3 * Real.sqrt p + Real.sqrt (c3 ^ 2 * p + 4)) / 4 := by rfl

/-- Inner rate objective `φ_1(γ) = γ a - (1 / 2) log(1 - a / (2 γ))` from `(eq:ldpeq4a)`. -/
def phi1Sph (a γ : ℝ) : ℝ :=
  γ * a - 2⁻¹ * Real.log (1 - a / (2 * γ))

/-- Definitional unfolding of `phi1Sph`. -/
theorem phi1Sph_def (a γ : ℝ) : phi1Sph a γ = γ * a - 2⁻¹ * Real.log (1 - a / (2 * γ)) := by rfl

/-- Variational objective for `u_{GS}^{(sph)}` from `(eq:ldpeq18a)`. -/
def sphGSObj (p : ℕ) (c3 : ℝ) : ℝ :=
  -(c3 / 2) * ((p : ℝ) - 1) + sphGammaHat p c3 * Real.sqrt p -
    (2 * c3)⁻¹ * Real.log (1 - c3 * Real.sqrt p / (2 * sphGammaHat p c3))

/-- Definitional unfolding of `sphGSObj`. -/
theorem sphGSObj_def (p : ℕ) (c3 : ℝ) :
    sphGSObj p c3 = -(c3 / 2) * ((p : ℝ) - 1) + sphGammaHat p c3 * Real.sqrt p -
      (2 * c3)⁻¹ * Real.log (1 - c3 * Real.sqrt p / (2 * sphGammaHat p c3)) := by rfl

/-- Spherical single-partite GSE bound `u_{GS}^{(sph)}` from `(eq:ldpeq18)`. -/
def uGSSph (p : ℕ) : ℝ :=
  sInf {u : ℝ | uStar p ≤ u ∧ phiSph p u ≤ 0}

/-- Definitional unfolding of `uGSSph`. -/
theorem uGSSph_def (p : ℕ) : uGSSph p = sInf {u : ℝ | uStar p ≤ u ∧ phiSph p u ≤ 0} := by rfl

/-- Ising tilt objective `φ_3(c_3) = c_3^2 / 2 + log(erfc(-c_3 √p / √2)) - c_3 u`
from `(eq:ldpeq21)` and `(eq:thm4eq0)`. -/
def phiIsingObj (p : ℕ) (u c3 : ℝ) : ℝ :=
  c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) - c3 * u

/-- Definitional unfolding of `phiIsingObj`. -/
theorem phiIsingObj_def (p : ℕ) (u c3 : ℝ) :
    phiIsingObj p u c3 =
      c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) - c3 * u := by
  rfl

/-- Literal parenthesized expression from `(eq:thmeq00a)` (`multpartsph.tex:1781`) where `- c_3 u`
is placed inside `log(...)`; used in `IsingLDP.lean` to document the source erratum. -/
def phiIsingObjLit (p : ℕ) (u c3 : ℝ) : ℝ :=
  c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2) - c3 * u)

/-- Definitional unfolding of `phiIsingObjLit`. -/
theorem phiIsingObjLit_def (p : ℕ) (u c3 : ℝ) :
    phiIsingObjLit p u c3 =
      c3 ^ 2 / 2 + Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2) - c3 * u) := by
  rfl

/-- Ising rate expression `φ_{𝔹^n}(p, u)` from `(eq:thm4eq0)`. -/
def phiIsing (p : ℕ) (u c3hat : ℝ) : ℝ :=
  -(c3hat ^ 2 / 2 * ((p : ℝ) - 1)) - Real.log (u - c3hat) - c3hat * u -
    2⁻¹ * Real.log (Real.pi / (2 * p))

/-- Definitional unfolding of `phiIsing`. -/
theorem phiIsing_def (p : ℕ) (u c3hat : ℝ) :
    phiIsing p u c3hat = -(c3hat ^ 2 / 2 * ((p : ℝ) - 1)) - Real.log (u - c3hat) - c3hat * u -
      2⁻¹ * Real.log (Real.pi / (2 * p)) := by rfl

/-- Variational objective `c_3 / 2 + c_3⁻¹ log(erfc(-c_3 √p / √2))` from `(eq:ldpeq25)`. -/
def isingGSObj (p : ℕ) (c3 : ℝ) : ℝ :=
  c3 / 2 + c3⁻¹ * Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2))

/-- Definitional unfolding of `isingGSObj`. -/
theorem isingGSObj_def (p : ℕ) (c3 : ℝ) :
    isingGSObj p c3 =
      c3 / 2 + c3⁻¹ * Real.log (TauCeti.Real.erfc (-c3 * Real.sqrt p / Real.sqrt 2)) := by rfl

/-- Ising single-partite GSE upper bound `u_{GS}^{(sk)}` from `(eq:ldpeq25)`. -/
def uGSSk (p : ℕ) : ℝ :=
  sInf (isingGSObj p '' Set.Ioi 0)

/-- Definitional unfolding of `uGSSk`. -/
theorem uGSSk_def (p : ℕ) : uGSSk p = sInf (isingGSObj p '' Set.Ioi 0) := by rfl

end Papers.arxiv_2509_05916
