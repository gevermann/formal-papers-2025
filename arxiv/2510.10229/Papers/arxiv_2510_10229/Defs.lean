module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina M. Gottschling, David Iagaru, Jakob
   Gawlikowski, Ioannis Sgouralis, "Average Kernel Sizes -- Computable Sharp Accuracy Bounds for
   Inverse Problems", arXiv:2510.10229, https://arxiv.org/abs/2510.10229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Core Definitions for Average Kernel Sizes in Inverse Problems

Definitions from Sections 3.1--3.2 of Gottschling et al. (`arXiv:2510.10229`), proved under
standard Lean axioms: feasible sets (`eq:feasset`), noise models (`eq:noisemodels`), Hausdorff
reconstruction error (`eq:empiricalerror`), accuracy limits (`eq:empiricalerrorlimit`),
regularized decoders (`eq:regsolvers`), Algorithm 1 (`alg:feasset`), index reassignment
(`eq:mapindiexdown`, `eq:mapindices2`), and average kernel size (`eq:lowerboundogboiz0`,
`eq:lowerboundogboiz`).

## Main declarations
- `feasibleSet`, `measurementImage`, `NonInjectiveForward`, `additiveNoiseForward`,
  `multiplicativeNoiseForward`, `mixedNoiseForward`.
- `setReconError`, `empiricalReconError`, `singleEmpiricalReconError`, `empiricalReconErrorEDist`,
  `IsNonemptyBoundedDecoder`, `accuracyLimit`, `singleAccuracyLimit`, `IsRegularizedDecoder`.
- `FeasibleAllocation`, `blockIndexCost`, `blockIndexMap`, `sampleIndexEquiv`,
  `feasibleSetAlgorithm_exists`, `averageKernelSize`, `averageKernelSize_pow_eq_of_const`.
-/

public section

namespace Papers.arxiv_2510_10229

open scoped ENNReal

/-! ### 1. Forward problems, feasible sets, and noise models -/

section ForwardProblem
variable {X Z Y : Type*}

/-- Feasible set $F_y = \{x \in \mathcal{M}_1 : \exists e \in \mathcal{E},\, F(x, e) = y\}$. -/
def feasibleSet (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (y : Y) : Set X :=
  {x ∈ M₁ | ∃ e ∈ E, F x e = y}
theorem feasibleSet_def (F : X → Z → Y) (M₁ : Set X) (E : Set Z) :
    feasibleSet F M₁ E = fun y ↦ {x ∈ M₁ | ∃ e ∈ E, F x e = y} := by rfl
@[simp, grind =] theorem mem_feasibleSet_iff {F : X → Z → Y} {M₁ : Set X} {E : Set Z}
    {y : Y} {x : X} : x ∈ feasibleSet F M₁ E y ↔ x ∈ M₁ ∧ ∃ e ∈ E, F x e = y := by rfl
theorem feasibleSet_subset (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (y : Y) :
    feasibleSet F M₁ E y ⊆ M₁ := fun _ hx ↦ hx.1
/-- `feasibleSet F M₁ E y` equals `Prod.fst '' ((M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y})`. -/
theorem feasibleSet_eq_fst_image (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (y : Y) :
    feasibleSet F M₁ E y = Prod.fst '' ((M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y}) := by
  ext x
  simp only [mem_feasibleSet_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
    Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_singleton_iff, Prod.exists]
  exact ⟨fun ⟨hx, e, he, hF⟩ ↦ ⟨x, e, ⟨⟨hx, he⟩, hF⟩, rfl⟩,
    fun ⟨_, e, ⟨⟨ha, he⟩, hF⟩, h⟩ ↦ h ▸ ⟨ha, e, he, hF⟩⟩

/-- Measurement image $\mathcal{M}_2 = F(\mathcal{M}_1 \times \mathcal{E})$. -/
def measurementImage (F : X → Z → Y) (M₁ : Set X) (E : Set Z) : Set Y :=
  {y : Y | ∃ x ∈ M₁, ∃ e ∈ E, F x e = y}
theorem measurementImage_def (F : X → Z → Y) (M₁ : Set X) (E : Set Z) :
    measurementImage F M₁ E = {y : Y | ∃ x ∈ M₁, ∃ e ∈ E, F x e = y} := by rfl
@[simp, grind =] theorem mem_measurementImage_iff {F : X → Z → Y} {M₁ : Set X} {E : Set Z}
    {y : Y} : y ∈ measurementImage F M₁ E ↔ ∃ x ∈ M₁, ∃ e ∈ E, F x e = y := by rfl
theorem measurementImage_eq_image_prod (F : X → Z → Y) (M₁ : Set X) (E : Set Z) :
    measurementImage F M₁ E = Function.uncurry F '' (M₁ ×ˢ E) := by
  ext y; simp only [mem_measurementImage_iff, Set.mem_image, Set.mem_prod, Prod.exists,
    Function.uncurry_apply_pair]; tauto
theorem feasibleSet_nonempty_iff_mem_measurementImage
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {y : Y} :
    (feasibleSet F M₁ E y).Nonempty ↔ y ∈ measurementImage F M₁ E := by
  simp only [Set.Nonempty, mem_feasibleSet_iff, mem_measurementImage_iff]
theorem mem_measurementImage_of_mem {F : X → Z → Y} {M₁ : Set X} {E : Set Z}
    {x : X} {e : Z} (hx : x ∈ M₁) (he : e ∈ E) : F x e ∈ measurementImage F M₁ E :=
  ⟨x, hx, e, he, rfl⟩

/-- Non-injectivity of the forward problem on signal space (`eq:centralassumption`). -/
def NonInjectiveForward (F : X → Z → Y) (M₁ : Set X) (E : Set Z) : Prop :=
  ∃ y ∈ measurementImage F M₁ E,
    ∃ x ∈ feasibleSet F M₁ E y, ∃ x' ∈ feasibleSet F M₁ E y, x ≠ x'
theorem nonInjectiveForward_def (F : X → Z → Y) (M₁ : Set X) (E : Set Z) :
    NonInjectiveForward F M₁ E = (∃ y ∈ measurementImage F M₁ E,
      ∃ x ∈ feasibleSet F M₁ E y, ∃ x' ∈ feasibleSet F M₁ E y, x ≠ x') := by rfl
theorem nonInjectiveForward_iff (F : X → Z → Y) (M₁ : Set X) (E : Set Z) :
    NonInjectiveForward F M₁ E ↔ ∃ y ∈ measurementImage F M₁ E,
      ∃ x ∈ feasibleSet F M₁ E y, ∃ x' ∈ feasibleSet F M₁ E y, x ≠ x' := by rfl
/-- Existential characterization of `NonInjectiveForward`. -/
theorem nonInjectiveForward_iff_exists (F : X → Z → Y) (M₁ : Set X) (E : Set Z) :
    NonInjectiveForward F M₁ E ↔
      ∃ x ∈ M₁, ∃ e ∈ E, ∃ x' ∈ M₁, ∃ e' ∈ E, x ≠ x' ∧ F x e = F x' e' := by
  refine ⟨fun ⟨_, _, x, ⟨hx, e, he, hxy⟩, x', ⟨hx', e', he', hx'y⟩, hne⟩ ↦
    ⟨x, hx, e, he, x', hx', e', he', hne, hxy.trans hx'y.symm⟩, ?_⟩
  rintro ⟨x, hx, e, he, x', hx', e', he', hne, heq⟩
  exact ⟨F x e, mem_measurementImage_of_mem hx he, x, ⟨hx, e, he, rfl⟩,
    x', ⟨hx', e', he', heq.symm⟩, hne⟩

/-- Additive-noise forward model $F(x, e) = G(x) + e$. -/
def additiveNoiseForward [Add Y] (G : X → Y) (x : X) (e : Y) : Y := G x + e
theorem additiveNoiseForward_def [Add Y] (G : X → Y) :
    additiveNoiseForward G = fun x e ↦ G x + e := by rfl
@[simp, grind =] theorem additiveNoiseForward_apply [Add Y] (G : X → Y) (x : X) (e : Y) :
    additiveNoiseForward G x e = G x + e := by rfl

/-- Multiplicative-noise forward model $F(x, e) = \mathrm{mul}(G(x), e)$. -/
def multiplicativeNoiseForward {W : Type*} (G : X → W) (mul : W → Z → Y) (x : X) (e : Z) : Y :=
  mul (G x) e
theorem multiplicativeNoiseForward_def {W : Type*} (G : X → W) (mul : W → Z → Y) :
    multiplicativeNoiseForward G mul = fun x e ↦ mul (G x) e := by rfl
@[simp, grind =] theorem multiplicativeNoiseForward_apply {W : Type*} (G : X → W)
    (mul : W → Z → Y) (x : X) (e : Z) : multiplicativeNoiseForward G mul x e = mul (G x) e := by
  rfl

/-- Mixed multiplicative-additive model $F(x, (e_1, e_2)) = \mathrm{mul}(G(x), e_1) + e_2$. -/
def mixedNoiseForward {Z₁ W : Type*} [Add Y] (G : X → W) (mul : W → Z₁ → Y)
    (x : X) (e : Z₁ × Y) : Y := mul (G x) e.1 + e.2
theorem mixedNoiseForward_def {Z₁ W : Type*} [Add Y] (G : X → W) (mul : W → Z₁ → Y) :
    mixedNoiseForward G mul = fun x e ↦ mul (G x) e.1 + e.2 := by rfl
@[simp, grind =] theorem mixedNoiseForward_apply {Z₁ W : Type*} [Add Y] (G : X → W)
    (mul : W → Z₁ → Y) (x : X) (e : Z₁ × Y) :
    mixedNoiseForward G mul x e = mul (G x) e.1 + e.2 := by rfl
end ForwardProblem

/-! ### 2. Reconstruction error, accuracy limit, and regularized decoders -/

section ReconstructionError

/-- Hausdorff distance from `{x}` to a bounded set `S` bounds `dist x z` for `z ∈ S`. -/
theorem dist_le_hausdorffDist_of_mem {X : Type*} [PseudoMetricSpace X]
    {x z : X} {S : Set X} (hb : Bornology.IsBounded S) (hz : z ∈ S) :
    dist x z ≤ Metric.hausdorffDist ({x} : Set X) S := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨z, hz⟩
    (Set.singleton_nonempty x) hb Bornology.isBounded_singleton
  have hinf := Metric.infDist_le_hausdorffDist_of_mem hz hfin
  rwa [Metric.infDist_singleton, dist_comm, Metric.hausdorffDist_comm] at hinf

/-- Extended Hausdorff distance from `{x}` to a nonempty set `S` equals `⨆ z ∈ S, edist x z`. -/
theorem hausdorffEDist_singleton_left {X : Type*} [PseudoEMetricSpace X]
    {x : X} {S : Set X} (hS : S.Nonempty) :
    Metric.hausdorffEDist ({x} : Set X) S = ⨆ z ∈ S, edist x z := by
  rw [Metric.hausdorffEDist_def]
  have hleft : (⨆ y ∈ ({x} : Set X), Metric.infEDist y S) = Metric.infEDist x S := by simp
  have hright : (⨆ z ∈ S, Metric.infEDist z ({x} : Set X)) = ⨆ z ∈ S, edist x z :=
    iSup_congr fun z ↦ iSup_congr fun _ ↦ by rw [Metric.infEDist_singleton, edist_comm]
  rw [hleft, hright, sup_eq_right]
  rcases hS with ⟨z₀, hz₀⟩
  exact le_trans (Metric.infEDist_le_edist_of_mem hz₀) (le_iSup₂_of_le z₀ hz₀ le_rfl)

section PseudoMetric
variable {X Y : Type*} [PseudoMetricSpace X] {M : ℕ}

/-- Pointwise $p$-th power Hausdorff reconstruction error $d^H_{\mathcal{X}}(\{x\}, S)^p$. -/
noncomputable def setReconError (p : ℝ) (x : X) (S : Set X) : ℝ :=
  (Metric.hausdorffDist ({x} : Set X) S) ^ p
theorem setReconError_def :
    setReconError (X := X) = fun p x S ↦ (Metric.hausdorffDist ({x} : Set X) S) ^ p := by rfl
theorem setReconError_apply (p : ℝ) (x : X) (S : Set X) :
    setReconError p x S = (Metric.hausdorffDist ({x} : Set X) S) ^ p := by rfl
theorem setReconError_nonneg (p : ℝ) (x : X) (S : Set X) : 0 ≤ setReconError p x S :=
  Real.rpow_nonneg Metric.hausdorffDist_nonneg p
@[simp, grind =] theorem setReconError_singleton (p : ℝ) (x y : X) :
    setReconError p x {y} = (dist x y) ^ p := by simp [setReconError_apply]

/-- Empirical $L^p$-Hausdorff reconstruction error $\mathcal{L}(\mathcal{D}_M, \phi, p)$. -/
noncomputable def empiricalReconError (D : Fin M → X × Y) (φ : Y → Set X) (p : ℝ) : ℝ :=
  ((M : ℝ)⁻¹ * ∑ m : Fin M,
    (Metric.hausdorffDist ({(D m).1} : Set X) (φ (D m).2)) ^ p) ^ (1 / p)
theorem empiricalReconError_def :
    empiricalReconError (X := X) (Y := Y) (M := M) = fun D φ p ↦ ((M : ℝ)⁻¹ * ∑ m : Fin M,
      (Metric.hausdorffDist ({(D m).1} : Set X) (φ (D m).2)) ^ p) ^ (1 / p) := by rfl
theorem empiricalReconError_apply (D : Fin M → X × Y) (φ : Y → Set X) (p : ℝ) :
    empiricalReconError D φ p = ((M : ℝ)⁻¹ * ∑ m : Fin M,
      (Metric.hausdorffDist ({(D m).1} : Set X) (φ (D m).2)) ^ p) ^ (1 / p) := by rfl
theorem empiricalReconError_nonneg (D : Fin M → X × Y) (φ : Y → Set X) (p : ℝ) :
    0 ≤ empiricalReconError D φ p := by
  rw [empiricalReconError_apply]
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.hausdorffDist_nonneg p)) _
/-- $p$-th power of `empiricalReconError` for `0 < p`. -/
theorem empiricalReconError_rpow_eq (D : Fin M → X × Y) (φ : Y → Set X) {p : ℝ} (hp : 0 < p) :
    (empiricalReconError D φ p) ^ p = (M : ℝ)⁻¹ * ∑ m : Fin M,
      (Metric.hausdorffDist ({(D m).1} : Set X) (φ (D m).2)) ^ p := by
  rw [empiricalReconError_apply, one_div]
  exact Real.rpow_inv_rpow (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.hausdorffDist_nonneg p)) hp.ne'

/-- Empirical $L^p$ reconstruction error for a single-valued decoder. -/
noncomputable def singleEmpiricalReconError (D : Fin M → X × Y) (φ : Y → X) (p : ℝ) : ℝ :=
  ((M : ℝ)⁻¹ * ∑ m : Fin M, (dist (D m).1 (φ (D m).2)) ^ p) ^ (1 / p)
theorem singleEmpiricalReconError_def :
    singleEmpiricalReconError (X := X) (Y := Y) (M := M) = fun D φ p ↦
      ((M : ℝ)⁻¹ * ∑ m : Fin M, (dist (D m).1 (φ (D m).2)) ^ p) ^ (1 / p) := by rfl
theorem singleEmpiricalReconError_apply (D : Fin M → X × Y) (φ : Y → X) (p : ℝ) :
    singleEmpiricalReconError D φ p =
      ((M : ℝ)⁻¹ * ∑ m : Fin M, (dist (D m).1 (φ (D m).2)) ^ p) ^ (1 / p) := by rfl
theorem singleEmpiricalReconError_nonneg (D : Fin M → X × Y) (φ : Y → X) (p : ℝ) :
    0 ≤ singleEmpiricalReconError D φ p := by
  rw [singleEmpiricalReconError_apply]
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)) _
/-- $p$-th power of `singleEmpiricalReconError` for `0 < p`. -/
theorem singleEmpiricalReconError_rpow_eq (D : Fin M → X × Y) (φ : Y → X) {p : ℝ} (hp : 0 < p) :
    (singleEmpiricalReconError D φ p) ^ p =
      (M : ℝ)⁻¹ * ∑ m : Fin M, (dist (D m).1 (φ (D m).2)) ^ p := by
  rw [singleEmpiricalReconError_apply, one_div]
  exact Real.rpow_inv_rpow (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)) hp.ne'
@[simp] theorem empiricalReconError_singleton_eq (D : Fin M → X × Y) (φ : Y → X) (p : ℝ) :
    empiricalReconError D (fun y ↦ {φ y}) p = singleEmpiricalReconError D φ p := by
  simp [empiricalReconError_apply, singleEmpiricalReconError_apply]

/-- Predicate asserting that a set-valued decoder returns nonempty bounded sets on `M₂`. -/
def IsNonemptyBoundedDecoder (M₂ : Set Y) (φ : Y → Set X) : Prop :=
  ∀ y ∈ M₂, (φ y).Nonempty ∧ Bornology.IsBounded (φ y)
theorem isNonemptyBoundedDecoder_def (M₂ : Set Y) (φ : Y → Set X) :
    IsNonemptyBoundedDecoder M₂ φ =
      (∀ y ∈ M₂, (φ y).Nonempty ∧ Bornology.IsBounded (φ y)) := by rfl
@[simp, grind =] theorem isNonemptyBoundedDecoder_iff (M₂ : Set Y) (φ : Y → Set X) :
    IsNonemptyBoundedDecoder M₂ φ ↔
      ∀ y ∈ M₂, (φ y).Nonempty ∧ Bornology.IsBounded (φ y) := by rfl

/-- Empirical accuracy limit $c_{\mathrm{lim}}(\mathcal{D}_M, p)$ (`eq:empiricalerrorlimit`). -/
noncomputable def accuracyLimit (D : Fin M → X × Y) (p : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ φ : Y → Set X,
    (∀ m : Fin M, (φ (D m).2).Nonempty ∧ Bornology.IsBounded (φ (D m).2)) ∧
      r = empiricalReconError D φ p}
theorem accuracyLimit_def :
    accuracyLimit (X := X) (Y := Y) (M := M) = fun D p ↦ sInf {r : ℝ | ∃ φ : Y → Set X,
      (∀ m : Fin M, (φ (D m).2).Nonempty ∧ Bornology.IsBounded (φ (D m).2)) ∧
        r = empiricalReconError D φ p} := by rfl
theorem accuracyLimit_apply (D : Fin M → X × Y) (p : ℝ) :
    accuracyLimit D p = sInf {r : ℝ | ∃ φ : Y → Set X,
      (∀ m : Fin M, (φ (D m).2).Nonempty ∧ Bornology.IsBounded (φ (D m).2)) ∧
        r = empiricalReconError D φ p} := by rfl
theorem accuracyLimit_nonneg (D : Fin M → X × Y) (p : ℝ) : 0 ≤ accuracyLimit D p := by
  rw [accuracyLimit_apply]
  exact Real.sInf_nonneg fun _ ⟨φ, _, hr⟩ ↦ hr ▸ empiricalReconError_nonneg D φ p
/-- `accuracyLimit D p` is bounded above by the error of any nonempty bounded decoder on `D`. -/
theorem accuracyLimit_le_empiricalReconError (D : Fin M → X × Y) (φ : Y → Set X) (p : ℝ)
    (hφ : ∀ m : Fin M, (φ (D m).2).Nonempty ∧ Bornology.IsBounded (φ (D m).2)) :
    accuracyLimit D p ≤ empiricalReconError D φ p := by
  rw [accuracyLimit_apply]
  exact csInf_le ⟨0, fun _ ⟨ψ, _, hr⟩ ↦ hr ▸ empiricalReconError_nonneg D ψ p⟩ ⟨φ, hφ, rfl⟩

/-- Empirical accuracy limit over single-valued decoders $\phi : \mathcal{Y} \to \mathcal{X}$. -/
noncomputable def singleAccuracyLimit (D : Fin M → X × Y) (p : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ φ : Y → X, r = singleEmpiricalReconError D φ p}
theorem singleAccuracyLimit_def : singleAccuracyLimit (X := X) (Y := Y) (M := M) =
    fun D p ↦ sInf {r : ℝ | ∃ φ : Y → X, r = singleEmpiricalReconError D φ p} := by rfl
theorem singleAccuracyLimit_apply (D : Fin M → X × Y) (p : ℝ) : singleAccuracyLimit D p =
    sInf {r : ℝ | ∃ φ : Y → X, r = singleEmpiricalReconError D φ p} := by rfl
theorem singleAccuracyLimit_nonneg (D : Fin M → X × Y) (p : ℝ) :
    0 ≤ singleAccuracyLimit D p := by
  rw [singleAccuracyLimit_apply]
  exact Real.sInf_nonneg fun _ ⟨φ, hr⟩ ↦ hr ▸ singleEmpiricalReconError_nonneg D φ p
theorem singleAccuracyLimit_le_singleEmpiricalReconError
    (D : Fin M → X × Y) (φ : Y → X) (p : ℝ) :
    singleAccuracyLimit D p ≤ singleEmpiricalReconError D φ p := by
  rw [singleAccuracyLimit_apply]
  exact csInf_le ⟨0, fun _ ⟨ψ, hr⟩ ↦ hr ▸ singleEmpiricalReconError_nonneg D ψ p⟩ ⟨φ, rfl⟩
/-- The set-valued accuracy limit is at most the single-valued accuracy limit when `0 < p`. -/
theorem accuracyLimit_le_singleAccuracyLimit (D : Fin M → X × Y) {p : ℝ} (hp : 0 < p) :
    accuracyLimit D p ≤ singleAccuracyLimit D p := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 : empiricalReconError D (fun _ ↦ (∅ : Set X)) p = 0 := by
      simp [empiricalReconError_apply, hp.ne']
    exact le_antisymm (h0 ▸ accuracyLimit_le_empiricalReconError D (fun _ ↦ ∅) p
      (fun m ↦ m.elim0)) (accuracyLimit_nonneg D p) ▸ singleAccuracyLimit_nonneg D p
  · rw [singleAccuracyLimit_apply]
    refine le_csInf ⟨_, fun _ ↦ (D ⟨0, hM⟩).1, rfl⟩ fun _ ⟨φ, hr⟩ ↦ ?_
    rw [hr, ← empiricalReconError_singleton_eq D φ p]
    exact accuracyLimit_le_empiricalReconError D (fun y ↦ {φ y}) p
      (fun _ ↦ ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩)
end PseudoMetric

/-- Extended-real empirical $L^p$-Hausdorff error in `ℝ≥0∞` using `Metric.hausdorffEDist`. -/
noncomputable def empiricalReconErrorEDist {X Y : Type*} [PseudoEMetricSpace X] {M : ℕ}
    (D : Fin M → X × Y) (φ : Y → Set X) (p : ℝ) : ℝ≥0∞ :=
  ((M : ℝ≥0∞)⁻¹ * ∑ m : Fin M,
    (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p) ^ (1 / p)
theorem empiricalReconErrorEDist_def {X Y : Type*} [PseudoEMetricSpace X] {M : ℕ} :
    empiricalReconErrorEDist (X := X) (Y := Y) (M := M) = fun D φ p ↦
      ((M : ℝ≥0∞)⁻¹ * ∑ m : Fin M,
        (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p) ^ (1 / p) := by rfl
theorem empiricalReconErrorEDist_apply {X Y : Type*} [PseudoEMetricSpace X] {M : ℕ}
    (D : Fin M → X × Y) (φ : Y → Set X) (p : ℝ) :
    empiricalReconErrorEDist D φ p = ((M : ℝ≥0∞)⁻¹ * ∑ m : Fin M,
      (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p) ^ (1 / p) := by rfl

/-- On decoders with nonempty bounded values on dataset measurements, `empiricalReconErrorEDist`
agrees with `ENNReal.ofReal (empiricalReconError D φ p)` for `0 < p`. -/
theorem empiricalReconErrorEDist_eq_ofReal {X Y : Type*} [PseudoMetricSpace X] {M : ℕ}
    (D : Fin M → X × Y) (φ : Y → Set X) {p : ℝ} (hp : 0 < p)
    (hφ : ∀ m : Fin M, (φ (D m).2).Nonempty ∧ Bornology.IsBounded (φ (D m).2)) :
    empiricalReconErrorEDist D φ p = ENNReal.ofReal (empiricalReconError D φ p) := by
  rw [empiricalReconErrorEDist_apply, empiricalReconError_apply]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [hp, hp.ne']
  have hterm : ∀ m : Fin M, (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p =
      ENNReal.ofReal ((Metric.hausdorffDist ({(D m).1} : Set X) (φ (D m).2)) ^ p) := fun m ↦ by
    have hfin : Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.singleton_nonempty _)
        (hφ m).1 Bornology.isBounded_singleton (hφ m).2
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_rpow_of_nonneg Metric.hausdorffDist_nonneg hp.le
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg Metric.hausdorffDist_nonneg p),
    ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hM),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg M))]
  exact ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.hausdorffDist_nonneg p))
    (one_div_pos.mpr hp).le

/-- Any decoder mapping a dataset measurement to `∅` has extended-real error `⊤` for `0 < p`. -/
theorem empiricalReconErrorEDist_eq_top_of_empty {X Y : Type*} [PseudoEMetricSpace X] {M : ℕ}
    (D : Fin M → X × Y) (φ : Y → Set X) {p : ℝ} (hp : 0 < p)
    (hm : ∃ m : Fin M, φ (D m).2 = ∅) : empiricalReconErrorEDist D φ p = ⊤ := by
  rcases hm with ⟨m₀, hm₀⟩
  have hM : 0 < M := Fin.pos m₀
  rw [empiricalReconErrorEDist_apply]
  have hterm : (Metric.hausdorffEDist ({(D m₀).1} : Set X) (φ (D m₀).2)) ^ p = ⊤ := by
    rw [hm₀, Metric.hausdorffEDist_empty (Set.singleton_nonempty _), ENNReal.top_rpow_of_pos hp]
  have hle : (Metric.hausdorffEDist ({(D m₀).1} : Set X) (φ (D m₀).2)) ^ p ≤
      ∑ m : Fin M, (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p :=
    Finset.single_le_sum (f := fun m : Fin M ↦
      (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p)
      (fun _ _ ↦ bot_le) (Finset.mem_univ m₀)
  have hsum : ∑ m : Fin M, (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p = ⊤ :=
    eq_top_iff.mpr (hterm ▸ hle)
  have hinv : (M : ℝ≥0∞)⁻¹ ≠ 0 := by simp [ENNReal.inv_eq_zero]
  rw [hsum, ENNReal.mul_top hinv, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)]

/-- Regularized variational decoder condition on `M₂` for parameter `0 < α` (`eq:regsolvers`). -/
def IsRegularizedDecoder {X Y : Type*} [PseudoMetricSpace Y]
    (M₂ : Set Y) (G : X → Y) (R : X → ℝ) (α : ℝ) (φ : Y → X) : Prop :=
  0 < α ∧ ∀ y ∈ M₂, IsMinOn (fun z ↦ dist y (G z) + α * R z) Set.univ (φ y)
theorem isRegularizedDecoder_def {X Y : Type*} [PseudoMetricSpace Y]
    (M₂ : Set Y) (G : X → Y) (R : X → ℝ) (α : ℝ) (φ : Y → X) :
    IsRegularizedDecoder M₂ G R α φ =
      (0 < α ∧ ∀ y ∈ M₂, IsMinOn (fun z ↦ dist y (G z) + α * R z) Set.univ (φ y)) := by rfl
@[simp, grind =] theorem isRegularizedDecoder_iff {X Y : Type*} [PseudoMetricSpace Y]
    (M₂ : Set Y) (G : X → Y) (R : X → ℝ) (α : ℝ) (φ : Y → X) :
    IsRegularizedDecoder M₂ G R α φ ↔
      0 < α ∧ ∀ y ∈ M₂, IsMinOn (fun z ↦ dist y (G z) + α * R z) Set.univ (φ y) := by rfl
theorem isRegularizedDecoder_iff_forall {X Y : Type*} [PseudoMetricSpace Y]
    (M₂ : Set Y) (G : X → Y) (R : X → ℝ) (α : ℝ) (φ : Y → X) :
    IsRegularizedDecoder M₂ G R α φ ↔
      0 < α ∧ ∀ y ∈ M₂, ∀ z : X, dist y (G (φ y)) + α * R (φ y) ≤ dist y (G z) + α * R z := by
  simp only [isRegularizedDecoder_iff, isMinOn_univ_iff]
theorem IsRegularizedDecoder.alpha_pos {X Y : Type*} [PseudoMetricSpace Y]
    {M₂ : Set Y} {G : X → Y} {R : X → ℝ} {α : ℝ} {φ : Y → X}
    (h : IsRegularizedDecoder M₂ G R α φ) : 0 < α := h.1
end ReconstructionError

/-! ### 3. Feasible allocations, index reassignment, Algorithm 1, and average kernel size -/

section IndexReassignment
variable {K : ℕ} (N : Fin K → ℕ)

private lemma sum_castLE_eq_sum_filter_lt (k : Fin K) :
    ∑ i : Fin k, N (Fin.castLE k.2.le i) = ∑ j ∈ Finset.univ.filter (· < k), N j := by
  have himg : Finset.univ.image (Fin.castLE k.2.le) = Finset.univ.filter (· < k) := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hjk ↦ ⟨⟨j.val, hjk⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.sum_image]
  exact fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private lemma block_bounds_of_finSigmaFinEquiv (p : (k : Fin K) × Fin (N k)) :
    ∑ j ∈ Finset.univ.filter (· < p.1), N j ≤ (finSigmaFinEquiv p : ℕ) ∧
      (finSigmaFinEquiv p : ℕ) < ∑ j ∈ Finset.univ.filter (· < p.1), N j + N p.1 := by
  rw [finSigmaFinEquiv_apply, sum_castLE_eq_sum_filter_lt]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left p.2.isLt _⟩

private lemma block_unique {m : ℕ} {k₁ k₂ : Fin K}
    (h₁ : ∑ j ∈ Finset.univ.filter (· < k₁), N j ≤ m ∧
      m < ∑ j ∈ Finset.univ.filter (· < k₁), N j + N k₁)
    (h₂ : ∑ j ∈ Finset.univ.filter (· < k₂), N j ≤ m ∧
      m < ∑ j ∈ Finset.univ.filter (· < k₂), N j + N k₂) : k₁ = k₂ := by
  have hstep : ∀ {a b : Fin K}, a < b →
      ∑ j ∈ Finset.univ.filter (· < a), N j + N a ≤
        ∑ j ∈ Finset.univ.filter (· < b), N j := fun {a b} hab ↦ by
    have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.elim (· ▸ hab) (·.trans hab)
    rw [add_comm, ← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset hsub
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := hstep hlt; omega
  · rfl
  · have := hstep hgt; omega

/-- Indicator cost minimized by `blockIndexMap` (`eq:mapindiexdown`). -/
def blockIndexCost (m : ℕ) (k : Fin K) : ℕ :=
  2 - (if ∑ j ∈ Finset.univ.filter (· < k), N j ≤ m then 1 else 0) -
    (if m < ∑ j ∈ Finset.univ.filter (· < k), N j + N k then 1 else 0)
theorem blockIndexCost_def (m : ℕ) (k : Fin K) : blockIndexCost N m k =
    2 - (if ∑ j ∈ Finset.univ.filter (· < k), N j ≤ m then 1 else 0) -
      (if m < ∑ j ∈ Finset.univ.filter (· < k), N j + N k then 1 else 0) := by rfl
theorem blockIndexCost_eq_zero_iff (m : ℕ) (k : Fin K) : blockIndexCost N m k = 0 ↔
    ∑ j ∈ Finset.univ.filter (· < k), N j ≤ m ∧
      m < ∑ j ∈ Finset.univ.filter (· < k), N j + N k := by
  rw [blockIndexCost_def]
  by_cases h1 : ∑ j ∈ Finset.univ.filter (· < k), N j ≤ m <;>
    by_cases h2 : m < ∑ j ∈ Finset.univ.filter (· < k), N j + N k <;> simp [h1, h2]
/-- Existence of a zero-cost block index for every flat sample index `m`. -/
theorem blockIndexMap_exists (m : Fin (∑ k : Fin K, N k)) :
    ∃ k : Fin K, blockIndexCost N m.val k = 0 := by
  refine ⟨(finSigmaFinEquiv.symm m).1, (blockIndexCost_eq_zero_iff N m.val _).mpr ?_⟩
  simpa [Equiv.apply_symm_apply] using block_bounds_of_finSigmaFinEquiv N (finSigmaFinEquiv.symm m)

/-- Cumulative-sum block index map $g : \{1, \dots, M\} \to \{1, \dots, K\}$
(`eq:mapindiexdown`). -/
def blockIndexMap (m : Fin (∑ k : Fin K, N k)) : Fin K :=
  Fin.find (fun k : Fin K ↦ blockIndexCost N m.val k = 0) (blockIndexMap_exists N m)
theorem blockIndexMap_def : blockIndexMap N = fun m ↦
    Fin.find (fun k : Fin K ↦ blockIndexCost N m.val k = 0) (blockIndexMap_exists N m) := by rfl
theorem blockIndexMap_spec (m : Fin (∑ k : Fin K, N k)) :
    ∑ j ∈ Finset.univ.filter (· < blockIndexMap N m), N j ≤ m.val ∧
      m.val < ∑ j ∈ Finset.univ.filter (· < blockIndexMap N m), N j + N (blockIndexMap N m) :=
  (blockIndexCost_eq_zero_iff N m.val _).mp (Fin.find_spec (blockIndexMap_exists N m))
theorem blockIndexMap_isMinOn (m : Fin (∑ k : Fin K, N k)) :
    IsMinOn (blockIndexCost N m.val) Set.univ (blockIndexMap N m) := fun _ _ ↦ by
  rw [(blockIndexCost_eq_zero_iff N m.val _).mpr (blockIndexMap_spec N m)]
  exact Nat.zero_le _
theorem blockIndexMap_eq_iff (m : Fin (∑ k : Fin K, N k)) (k : Fin K) :
    blockIndexMap N m = k ↔ ∑ j ∈ Finset.univ.filter (· < k), N j ≤ m.val ∧
      m.val < ∑ j ∈ Finset.univ.filter (· < k), N j + N k :=
  ⟨fun heq ↦ heq ▸ blockIndexMap_spec N m, fun hk ↦ block_unique N (blockIndexMap_spec N m) hk⟩
@[simp, grind =] theorem blockIndexMap_finSigmaFinEquiv (k : Fin K) (n : Fin (N k)) :
    blockIndexMap N (finSigmaFinEquiv ⟨k, n⟩) = k :=
  (blockIndexMap_eq_iff N (finSigmaFinEquiv ⟨k, n⟩) k).mpr
    (block_bounds_of_finSigmaFinEquiv N ⟨k, n⟩)
/-- Explicit formula for `finSigmaFinEquiv.symm` via `blockIndexMap` and subtraction. -/
theorem finSigmaFinEquiv_symm_eq (m : Fin (∑ k : Fin K, N k)) :
    finSigmaFinEquiv.symm m = ⟨blockIndexMap N m,
      ⟨m.val - ∑ j ∈ Finset.univ.filter (· < blockIndexMap N m), N j,
        Nat.sub_lt_left_of_lt_add (blockIndexMap_spec N m).1 (blockIndexMap_spec N m).2⟩⟩ := by
  apply finSigmaFinEquiv.injective; rw [Equiv.apply_symm_apply]
  ext; rw [finSigmaFinEquiv_apply, sum_castLE_eq_sum_filter_lt]
  exact (Nat.add_sub_of_le (blockIndexMap_spec N m).1).symm

/-- Bijective index reassignment (`eq:mapindices2`). -/
def sampleIndexEquiv : Fin (∑ k : Fin K, N k) ≃ (k : Fin K) × Fin (N k) := finSigmaFinEquiv.symm
theorem sampleIndexEquiv_def : sampleIndexEquiv N = finSigmaFinEquiv.symm := by rfl
theorem sampleIndexEquiv_apply (m : Fin (∑ k : Fin K, N k)) : sampleIndexEquiv N m =
    ⟨blockIndexMap N m, ⟨m.val - ∑ j ∈ Finset.univ.filter (· < blockIndexMap N m), N j,
      Nat.sub_lt_left_of_lt_add (blockIndexMap_spec N m).1 (blockIndexMap_spec N m).2⟩⟩ :=
  finSigmaFinEquiv_symm_eq N m
@[simp, grind =] theorem sampleIndexEquiv_finSigmaFinEquiv (p : (k : Fin K) × Fin (N k)) :
    sampleIndexEquiv N (finSigmaFinEquiv p) = p := by
  rw [sampleIndexEquiv_def, Equiv.symm_apply_apply]
@[simp, grind =] theorem sampleIndexEquiv_symm_apply (p : (k : Fin K) × Fin (N k)) :
    (sampleIndexEquiv N).symm p = finSigmaFinEquiv p := by rfl
end IndexReassignment

section FeasibleAllocation

/-- A finite collection of feasible-set samples $\{ (x_{k,n}, e_{k,n}) \}_{n=1}^{N(k)}$
allocated to measurements $\{y_k\}_{k=1}^K$ with $F(x_{k,n}, e_{k,n}) = y_k$. -/
@[ext] structure FeasibleAllocation {X Z Y : Type*}
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (K : ℕ) (N : Fin K → ℕ) where
  /-- Sampled measurements `y_k`. -/ y : Fin K → Y
  /-- Signal components `x_{k,n}`. -/ x : ∀ k, Fin (N k) → X
  /-- Noise components `e_{k,n}`. -/ e : ∀ k, Fin (N k) → Z
  /-- Each signal lies in `M₁`. -/ hx_mem : ∀ k n, x k n ∈ M₁
  /-- Each noise lies in `E`. -/ he_mem : ∀ k n, e k n ∈ E
  /-- Forward consistency. -/ hF_eq : ∀ k n, F (x k n) (e k n) = y k

section AllocationAPI
variable {X Z Y : Type*} {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}

/-- Total number of samples $M = \sum_{k=1}^K N(k)$ in a feasible allocation. -/
def FeasibleAllocation.totalSamples (_A : FeasibleAllocation F M₁ E K N) : ℕ := ∑ k : Fin K, N k
theorem FeasibleAllocation.totalSamples_def (A : FeasibleAllocation F M₁ E K N) :
    A.totalSamples = ∑ k : Fin K, N k := by rfl
@[simp, grind =] theorem FeasibleAllocation.totalSamples_eq
    (A : FeasibleAllocation F M₁ E K N) : A.totalSamples = ∑ k : Fin K, N k := by rfl
theorem FeasibleAllocation.x_mem_feasibleSet (A : FeasibleAllocation F M₁ E K N)
    (k : Fin K) (n : Fin (N k)) : A.x k n ∈ feasibleSet F M₁ E (A.y k) :=
  ⟨A.hx_mem k n, A.e k n, A.he_mem k n, A.hF_eq k n⟩
theorem FeasibleAllocation.y_mem_measurementImage (A : FeasibleAllocation F M₁ E K N)
    {k : Fin K} (hk : 0 < N k) : A.y k ∈ measurementImage F M₁ E :=
  ⟨A.x k ⟨0, hk⟩, A.hx_mem k ⟨0, hk⟩, A.e k ⟨0, hk⟩, A.he_mem k ⟨0, hk⟩, A.hF_eq k ⟨0, hk⟩⟩

/-- Finite lower approximation $F_{y_k}^{N(k)}$ to the feasible set of `A.y k`. -/
def FeasibleAllocation.feasibleApprox (A : FeasibleAllocation F M₁ E K N) (k : Fin K) : Set X :=
  Set.range (A.x k)
theorem FeasibleAllocation.feasibleApprox_def (A : FeasibleAllocation F M₁ E K N) (k : Fin K) :
    A.feasibleApprox k = Set.range (A.x k) := by rfl
theorem FeasibleAllocation.feasibleApprox_subset (A : FeasibleAllocation F M₁ E K N) (k : Fin K) :
    A.feasibleApprox k ⊆ feasibleSet F M₁ E (A.y k) := by
  rintro x ⟨n, rfl⟩; exact A.x_mem_feasibleSet k n

/-- Flattened dataset $\mathcal{D}_M = \{(x_m, y_m)\}_{m=1}^M$ via `finSigmaFinEquiv.symm`. -/
def FeasibleAllocation.dataset (A : FeasibleAllocation F M₁ E K N) : Fin A.totalSamples → X × Y :=
  fun m ↦ let p := finSigmaFinEquiv.symm (Fin.cast A.totalSamples_eq m); (A.x p.1 p.2, A.y p.1)
/-- Index equivalence between `Fin A.totalSamples` and `(k : Fin K) × Fin (N k)`. -/
def FeasibleAllocation.indexEquiv (A : FeasibleAllocation F M₁ E K N) :
    Fin A.totalSamples ≃ (k : Fin K) × Fin (N k) :=
  (finCongr A.totalSamples_eq).trans (sampleIndexEquiv N)
theorem FeasibleAllocation.indexEquiv_def (A : FeasibleAllocation F M₁ E K N) :
    A.indexEquiv = (finCongr A.totalSamples_eq).trans (sampleIndexEquiv N) := by rfl
theorem FeasibleAllocation.dataset_def (A : FeasibleAllocation F M₁ E K N)
    (m : Fin A.totalSamples) :
    A.dataset m = let p := A.indexEquiv m; (A.x p.1 p.2, A.y p.1) := by rfl
@[simp, grind =] theorem FeasibleAllocation.dataset_indexEquiv_symm
    (A : FeasibleAllocation F M₁ E K N) (k : Fin K) (n : Fin (N k)) :
    A.dataset (A.indexEquiv.symm ⟨k, n⟩) = (A.x k n, A.y k) := by
  rw [FeasibleAllocation.dataset_def, Equiv.apply_symm_apply]
theorem FeasibleAllocation.dataset_finSigmaFinEquiv (A : FeasibleAllocation F M₁ E K N)
    (k : Fin K) (n : Fin (N k)) :
    A.dataset (Fin.cast A.totalSamples_eq.symm (finSigmaFinEquiv ⟨k, n⟩)) = (A.x k n, A.y k) :=
  A.dataset_indexEquiv_symm k n
/-- Summation reindexing over `A.dataset` into double sums over blocks `k` and samples `n`. -/
theorem FeasibleAllocation.sum_dataset {β : Type*} [AddCommMonoid β]
    (A : FeasibleAllocation F M₁ E K N) (f : X × Y → β) :
    ∑ m : Fin A.totalSamples, f (A.dataset m) =
      ∑ k : Fin K, ∑ n : Fin (N k), f (A.x k n, A.y k) := by
  rw [← Fintype.sum_equiv A.indexEquiv.symm (fun p ↦ f (A.dataset (A.indexEquiv.symm p)))
    (fun m ↦ f (A.dataset m)) (fun _ ↦ rfl), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ by
    rw [A.dataset_indexEquiv_symm]
theorem FeasibleAllocation.dataset_fst_mem (A : FeasibleAllocation F M₁ E K N)
    (m : Fin A.totalSamples) : (A.dataset m).1 ∈ M₁ := by
  rw [A.dataset_def]; exact A.hx_mem _ _
theorem FeasibleAllocation.dataset_snd_mem_measurementImage (A : FeasibleAllocation F M₁ E K N)
    (m : Fin A.totalSamples) : (A.dataset m).2 ∈ measurementImage F M₁ E := by
  rw [A.dataset_def]; let p := A.indexEquiv m
  exact ⟨A.x p.1 p.2, A.hx_mem p.1 p.2, A.e p.1 p.2, A.he_mem p.1 p.2, A.hF_eq p.1 p.2⟩
end AllocationAPI

/-- Existence of a feasible allocation realizing Algorithm 1 (`alg:feasset`) with distinct
`(x, e)` pairs per measurement when each fiber has cardinality at least `Nmax`. -/
theorem feasibleSetAlgorithm_exists_injective {X Z Y : Type*}
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (K Nmax : ℕ) (y : Fin K → Y)
    (hcount : ∀ k : Fin K, (Nmax : ℕ∞) ≤ ((M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y k}).encard) :
    ∃ A : FeasibleAllocation F M₁ E K (fun _ ↦ Nmax),
      A.y = y ∧ A.totalSamples = K * Nmax ∧
        ∀ k : Fin K, Function.Injective (fun n ↦ (A.x k n, A.e k n)) := by
  choose f hf hfinj using fun k ↦ (Set.le_encard_iff_exists_fin_injective
    ((M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y k}) Nmax).mp (hcount k)
  exact ⟨⟨y, fun k n ↦ (f k n).1, fun k n ↦ (f k n).2, fun k n ↦ (hf k n).1.1,
    fun k n ↦ (hf k n).1.2, fun k n ↦ (hf k n).2⟩, rfl, by simp, hfinj⟩

/-- Existence of a feasible allocation realizing Algorithm 1 (`alg:feasset`). -/
theorem feasibleSetAlgorithm_exists {X Z Y : Type*}
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (K Nmax : ℕ) (y : Fin K → Y)
    (hcount : ∀ k : Fin K, (Nmax : ℕ∞) ≤ ((M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y k}).encard) :
    ∃ A : FeasibleAllocation F M₁ E K (fun _ ↦ Nmax), A.y = y ∧ A.totalSamples = K * Nmax :=
  let ⟨A, hy, htot, _⟩ := feasibleSetAlgorithm_exists_injective F M₁ E K Nmax y hcount
  ⟨A, hy, htot⟩

section KernelSize
variable {X Z Y : Type*} [PseudoMetricSpace X]
  {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}

/-- Average kernel size $\mathrm{Kersize}(F, \mathcal{M}_1, \mathcal{E}, p)_K$
(`eq:lowerboundogboiz0`). -/
noncomputable def averageKernelSize (A : FeasibleAllocation F M₁ E K N) (p : ℝ) : ℝ :=
  ((A.totalSamples : ℝ)⁻¹ * ∑ k : Fin K, (2 / ((N k : ℝ) - 1)) *
    ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
      (dist (A.x k q.1) (A.x k q.2)) ^ p) ^ (1 / p)
theorem averageKernelSize_def : averageKernelSize (X := X) (Z := Z) (Y := Y) (F := F)
    (M₁ := M₁) (E := E) (K := K) (N := N) = fun A p ↦ ((A.totalSamples : ℝ)⁻¹ * ∑ k : Fin K,
      (2 / ((N k : ℝ) - 1)) * ∑ q ∈ Finset.univ.filter
        (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2), (dist (A.x k q.1) (A.x k q.2)) ^ p) ^
          (1 / p) := by rfl
theorem averageKernelSize_apply (A : FeasibleAllocation F M₁ E K N) (p : ℝ) :
    averageKernelSize A p = ((A.totalSamples : ℝ)⁻¹ * ∑ k : Fin K, (2 / ((N k : ℝ) - 1)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (dist (A.x k q.1) (A.x k q.2)) ^ p) ^ (1 / p) := by rfl

private lemma block_kernel_term_nonneg (A : FeasibleAllocation F M₁ E K N) (p : ℝ) (k : Fin K) :
    0 ≤ (2 / ((N k : ℝ) - 1)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (dist (A.x k q.1) (A.x k q.2)) ^ p := by
  by_cases hk : 2 ≤ N k
  · exact mul_nonneg (div_nonneg (by norm_num)
      (by linarith [show (2 : ℝ) ≤ N k from mod_cast hk]))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)
  · have hlt : N k ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hk)
    have hemp : Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _; have h1 := q.1.isLt; have h2 := q.2.isLt; change ¬ (q.1.val < q.2.val); omega
    rw [hemp, Finset.sum_empty, mul_zero]

theorem averageKernelSize_nonneg (A : FeasibleAllocation F M₁ E K N) (p : ℝ) :
    0 ≤ averageKernelSize A p := by
  rw [averageKernelSize_apply]
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ block_kernel_term_nonneg A p k)) _

/-- $p$-th power of `averageKernelSize` for `0 < p`. -/
theorem averageKernelSize_rpow_eq (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 0 < p) :
    (averageKernelSize A p) ^ p = (A.totalSamples : ℝ)⁻¹ * ∑ k : Fin K, (2 / ((N k : ℝ) - 1)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (dist (A.x k q.1) (A.x k q.2)) ^ p := by
  rw [averageKernelSize_apply, one_div]
  exact Real.rpow_inv_rpow (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ block_kernel_term_nonneg A p k)) hp.ne'

/-- Specialization of `(averageKernelSize A p) ^ p` to constant feasible-set size `N k = N₀`
(`eq:lowerboundogboiz`). -/
theorem averageKernelSize_pow_eq_of_const {N₀ : ℕ} (hN : ∀ k : Fin K, N k = N₀)
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 0 < p) :
    (averageKernelSize A p) ^ p = (K : ℝ)⁻¹ * ∑ k : Fin K, (2 / ((N₀ : ℝ) * ((N₀ : ℝ) - 1))) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (dist (A.x k q.1) (A.x k q.2)) ^ p := by
  rw [averageKernelSize_rpow_eq A hp]
  have htot : A.totalSamples = K * N₀ := by simp [hN]
  rw [htot, Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hcoeff : (N₀ : ℝ)⁻¹ * (2 / ((N k : ℝ) - 1)) = 2 / ((N₀ : ℝ) * ((N₀ : ℝ) - 1)) := by
    rw [hN k]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [← mul_assoc, hcoeff]
end KernelSize
end FeasibleAllocation

end Papers.arxiv_2510_10229
