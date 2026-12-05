module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Patient--Provider Matching Model Primitives (`arXiv:2502.10353v3`, Section 3)

This module formalizes the core mathematical model of `arXiv:2502.10353v3` (`sections/model.tex`,
`\label{sec:model}`):

1. **Utilities, advantages, and uncertainty ball**: utility matrices
   $\boldsymbol{\theta} \in [0, 1]^{N \times (M + 1)}$ (`IsUtilityMatrix`), the exit option
   `exitOpt M`, utility advantages $\Delta_{i, j} = \theta_{i, j} - \theta_{i, M + 1}$
   (`utilityAdv`), and the $\ell_\infty$ uncertainty ball $\mathcal{B}(\hat{\boldsymbol{\theta}},
   \varepsilon)$ (`uncertBall`).
2. **Menus and capacities**: binary menus $\mathbf{X} \in \{0, 1\}^{N \times M}$ (`IsBinaryMenu`),
   menu size constraints $L_i = \sum_j X_{i, j} \le k$ (`menuSize`, `IsFeasibleMenu`,
   `feasibleMenus`), provider capacities $\bar{c}_j$ (`totalCap`), and `allMenu` ($\mathbf{1}$).
3. **Sequential response dynamics and welfare**: fixed deterministic tie-breaking rules (`TieRule`),
   greedy option selection (`availOptions`, `selectFromSet`, `selectOption`), sequential arrival
   simulation (`runList`, `finalChoice`), realized total welfare
   $V_{\boldsymbol{\theta}}(\mathbf{X}, \boldsymbol{\sigma})$ (`realizedWelfare`,
   `relRealizedWelfare`), expected welfare $V_{\boldsymbol{\theta}}(\mathbf{X})$
   (`expectedWelfareOrder`), and omniscient optimum $\mathrm{OPT}(\boldsymbol{\theta})$
   (`omniscientOpt`, `relOpt`).

## Source correspondence

* `sections/model.tex`, lines 6–100 (`\label{sec:model}`, `\label{subsec:patient_model}`) in
  `arXiv:2502.10353v3`.
-/

namespace Papers.arxiv_2502_10353

open scoped BigOperators Matrix

public noncomputable section

/-- Uniform probability mass function on a nonempty finite type `α`. -/
def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

@[simp]
theorem uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ENNReal)⁻¹ := by
  unfold uniformPMF; rw [PMF.ofFintype_apply]

theorem uniformPMF_toReal (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    (uniformPMF α a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  simp [ENNReal.toReal_inv]

/-- Sum of point masses of a `PMF` over a finite type equals $1$. -/
theorem sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (D : PMF α) :
    ∑ x : α, (D x).toReal = 1 := by
  have h2 := congrArg ENNReal.toReal ((tsum_fintype (fun x ↦ D x)).symm.trans D.tsum_coe)
  rwa [ENNReal.toReal_one, ENNReal.toReal_sum (fun x _ ↦ D.apply_ne_top x)] at h2

/-! ## Section 1: Utilities, Exit Option, and Uncertainty Ball -/

/-- Index of provider $j \in \mathrm{Fin}\,M$ inside the extended option type
$\mathrm{Fin}\,(M + 1)$. -/
def providerOpt {M : ℕ} (j : Fin M) : Fin (M + 1) := j.castSucc

theorem providerOpt_def {M : ℕ} (j : Fin M) : providerOpt j = j.castSucc := by
  unfold providerOpt; rfl

/-- Index of the exit option $M + 1$ (0-indexed as `Fin.last M`) inside
$\mathrm{Fin}\,(M + 1)$. -/
def exitOpt (M : ℕ) : Fin (M + 1) := Fin.last M

theorem exitOpt_def (M : ℕ) : exitOpt M = Fin.last M := by
  unfold exitOpt; rfl

/-- Map an option in $\mathrm{Fin}\,(M + 1)$ to `some j` for provider $j$ and `none` for the
exit option. -/
def optToOption {M : ℕ} (o : Fin (M + 1)) : Option (Fin M) :=
  Fin.lastCases none some o

@[simp]
theorem optToOption_providerOpt {M : ℕ} (j : Fin M) :
    optToOption (providerOpt j) = some j := by
  unfold optToOption providerOpt; simp

@[simp]
theorem optToOption_exitOpt (M : ℕ) : optToOption (exitOpt M) = none := by
  unfold optToOption exitOpt; simp

@[simp]
theorem providerOpt_ne_exitOpt {M : ℕ} (j : Fin M) : providerOpt j ≠ exitOpt M := by
  unfold providerOpt exitOpt; exact Fin.castSucc_ne_last j

@[simp]
theorem exitOpt_ne_providerOpt {M : ℕ} (j : Fin M) : exitOpt M ≠ providerOpt j :=
  (providerOpt_ne_exitOpt j).symm

theorem providerOpt_injective {M : ℕ} : Function.Injective (@providerOpt M) := by
  unfold providerOpt; exact Fin.castSucc_injective M

@[simp]
theorem providerOpt_inj {M : ℕ} {j₁ j₂ : Fin M} :
    providerOpt j₁ = providerOpt j₂ ↔ j₁ = j₂ :=
  providerOpt_injective.eq_iff

theorem eq_exitOpt_or_exists_providerOpt {M : ℕ} (o : Fin (M + 1)) :
    o = exitOpt M ∨ ∃ j : Fin M, o = providerOpt j := by
  induction o using Fin.lastCases with
  | last => exact Or.inl rfl
  | cast j => exact Or.inr ⟨j, rfl⟩

/-- A matrix $\boldsymbol{\theta} \in \mathbb{R}^{N \times (M + 1)}$ is a valid utility matrix if
every entry lies in $[0, 1]$. -/
def IsUtilityMatrix {N M : ℕ} (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) : Prop :=
  ∀ i j, 0 ≤ θ i j ∧ θ i j ≤ 1

@[simp, grind =]
theorem isUtilityMatrix_iff {N M : ℕ} {θ : Matrix (Fin N) (Fin (M + 1)) ℝ} :
    IsUtilityMatrix θ ↔ ∀ i j, 0 ≤ θ i j ∧ θ i j ≤ 1 := by
  unfold IsUtilityMatrix; rfl

/-- True or estimated utility advantage $\Delta_{i, j} := \theta_{i, j} - \theta_{i, M + 1}$ of
provider $j \in [M]$ over the exit option for patient $i$. -/
def utilityAdv {N M : ℕ} (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (i : Fin N) (j : Fin M) : ℝ :=
  θ i (providerOpt j) - θ i (exitOpt M)

theorem utilityAdv_def {N M : ℕ} (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (i : Fin N) (j : Fin M) :
    utilityAdv θ i j = θ i (providerOpt j) - θ i (exitOpt M) := by
  unfold utilityAdv; rfl

/-- The $N \times M$ matrix of utility advantages $\Delta_{i, j}$. -/
def utilityAdvMat {N M : ℕ} (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of (utilityAdv θ)

@[simp]
theorem utilityAdvMat_apply {N M : ℕ} (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (i : Fin N) (j : Fin M) : utilityAdvMat θ i j = utilityAdv θ i j := by
  unfold utilityAdvMat; rfl

/-- The $\varepsilon$-ball $\mathcal{B} = \{\boldsymbol{\theta} \in [0, 1]^{N \times (M + 1)} :
\lVert \boldsymbol{\theta} - \hat{\boldsymbol{\theta}} \rVert_\infty \le \varepsilon\}$ centered at
$\hat{\boldsymbol{\theta}}$. -/
def uncertBall {N M : ℕ} (θHat : Matrix (Fin N) (Fin (M + 1)) ℝ) (ε : ℝ) :
    Set (Matrix (Fin N) (Fin (M + 1)) ℝ) :=
  {θ | IsUtilityMatrix θ ∧ ∀ i j, |θ i j - θHat i j| ≤ ε}

@[simp]
theorem mem_uncertBall_iff {N M : ℕ} {θ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ} {ε : ℝ} :
    θ ∈ uncertBall θHat ε ↔ IsUtilityMatrix θ ∧ ∀ i j, |θ i j - θHat i j| ≤ ε := by
  unfold uncertBall; rfl

theorem utilityAdv_sub_abs_le {N M : ℕ} {θ₁ θ₂ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ} {ε : ℝ}
    (h₁ : θ₁ ∈ uncertBall θHat ε) (h₂ : θ₂ ∈ uncertBall θHat ε) (i : Fin N) (j : Fin M) :
    |utilityAdv θ₁ i j - utilityAdv θ₂ i j| ≤ 4 * ε := by
  have h1p := h₁.2 i (providerOpt j)
  have h1e := h₁.2 i (exitOpt M)
  have h2p := h₂.2 i (providerOpt j)
  have h2e := h₂.2 i (exitOpt M)
  rw [utilityAdv_def, utilityAdv_def]
  have htri :
      |(θ₁ i (providerOpt j) - θ₁ i (exitOpt M)) - (θ₂ i (providerOpt j) - θ₂ i (exitOpt M))| ≤
        |θ₁ i (providerOpt j) - θHat i (providerOpt j)| +
          |θ₂ i (providerOpt j) - θHat i (providerOpt j)| +
          |θ₁ i (exitOpt M) - θHat i (exitOpt M)| +
          |θ₂ i (exitOpt M) - θHat i (exitOpt M)| := by
    have hsplit :
        (θ₁ i (providerOpt j) - θ₁ i (exitOpt M)) - (θ₂ i (providerOpt j) - θ₂ i (exitOpt M)) =
          ((θ₁ i (providerOpt j) - θHat i (providerOpt j)) -
            (θ₂ i (providerOpt j) - θHat i (providerOpt j))) -
          ((θ₁ i (exitOpt M) - θHat i (exitOpt M)) -
            (θ₂ i (exitOpt M) - θHat i (exitOpt M))) := by ring
    rw [hsplit]
    calc
      |_ - _| ≤ |((θ₁ i (providerOpt j) - θHat i (providerOpt j)) -
            (θ₂ i (providerOpt j) - θHat i (providerOpt j)))| +
          |((θ₁ i (exitOpt M) - θHat i (exitOpt M)) -
            (θ₂ i (exitOpt M) - θHat i (exitOpt M)))| := abs_sub _ _
      _ ≤ (|θ₁ i (providerOpt j) - θHat i (providerOpt j)| +
            |θ₂ i (providerOpt j) - θHat i (providerOpt j)|) +
          (|θ₁ i (exitOpt M) - θHat i (exitOpt M)| +
            |θ₂ i (exitOpt M) - θHat i (exitOpt M)|) := add_le_add (abs_sub _ _) (abs_sub _ _)
      _ = _ := by ring
  linarith

/-! ## Section 2: Binary Menus, Menu Size Budgets, and Provider Capacities -/

/-- A menu $\mathbf{X} \in \mathbb{R}^{N \times M}$ is binary if every entry lies in $\{0, 1\}$. -/
def IsBinaryMenu {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  ∀ i j, X i j = 0 ∨ X i j = 1

@[simp, grind =]
theorem isBinaryMenu_iff {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ} :
    IsBinaryMenu X ↔ ∀ i j, X i j = 0 ∨ X i j = 1 := by
  unfold IsBinaryMenu; rfl

theorem IsBinaryMenu.entry_nonneg {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsBinaryMenu X) (i : Fin N) (j : Fin M) : 0 ≤ X i j := by
  rcases hX i j with h | h <;> linarith

theorem IsBinaryMenu.entry_le_one {N M : ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hX : IsBinaryMenu X) (i : Fin N) (j : Fin M) : X i j ≤ 1 := by
  rcases hX i j with h | h <;> linarith

/-- Number of offered providers $L_i = \sum_{j = 1}^M X_{i, j}$ on patient $i$'s menu. -/
def menuSize {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin M, X i j

theorem menuSize_def {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) :
    menuSize X i = ∑ j : Fin M, X i j := by
  unfold menuSize; rfl

/-- A menu $\mathbf{X}$ is $k$-feasible if it is binary and offers at most $k$ providers to every
patient: $\sum_{j = 1}^M X_{i, j} \le k$. -/
def IsFeasibleMenu {N M : ℕ} (k : ℕ) (X : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  IsBinaryMenu X ∧ ∀ i : Fin N, menuSize X i ≤ (k : ℝ)

@[simp]
theorem isFeasibleMenu_iff {N M : ℕ} {k : ℕ} {X : Matrix (Fin N) (Fin M) ℝ} :
    IsFeasibleMenu k X ↔ IsBinaryMenu X ∧ ∀ i : Fin N, menuSize X i ≤ (k : ℝ) := by
  unfold IsFeasibleMenu; rfl

/-- Total initial provider capacity $C = \sum_{j = 1}^M \bar{c}_j$. -/
def totalCap {M : ℕ} (cBar : Fin M → ℕ) : ℕ := ∑ j : Fin M, cBar j

theorem totalCap_def {M : ℕ} (cBar : Fin M → ℕ) : totalCap cBar = ∑ j : Fin M, cBar j := by
  unfold totalCap; rfl

/-- The Offer-All menu $\mathbf{X}^{\mathrm{All}} = \mathbf{1} \in \{0, 1\}^{N \times M}$. -/
def allMenu (N M : ℕ) : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun _ _ ↦ 1

@[simp]
theorem allMenu_apply (N M : ℕ) (i : Fin N) (j : Fin M) : allMenu N M i j = 1 := by
  unfold allMenu; rfl

theorem isBinaryMenu_allMenu (N M : ℕ) : IsBinaryMenu (allMenu N M) := fun _ _ ↦ Or.inr (by simp)

theorem isFeasibleMenu_allMenu {N M k : ℕ} (hk : M ≤ k) : IsFeasibleMenu k (allMenu N M) := by
  refine ⟨isBinaryMenu_allMenu N M, fun i ↦ ?_⟩
  simp only [menuSize, allMenu_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact_mod_cast hk

/-- The zero menu offering no providers (only the implicit exit option). -/
def zeroMenu (N M : ℕ) : Matrix (Fin N) (Fin M) ℝ := 0

@[simp]
theorem zeroMenu_apply (N M : ℕ) (i : Fin N) (j : Fin M) : zeroMenu N M i j = 0 := by
  unfold zeroMenu; rfl

theorem isFeasibleMenu_zeroMenu (N M k : ℕ) : IsFeasibleMenu k (zeroMenu N M) := by
  refine ⟨fun _ _ ↦ Or.inl (by simp), fun i ↦ ?_⟩
  simp [menuSize]

/-- Binary menu matrix associated with a finite set of patient--provider pairs. -/
def menuOfPairs {N M : ℕ} (S : Finset (Fin N × Fin M)) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then 1 else 0

@[simp]
theorem menuOfPairs_apply {N M : ℕ} (S : Finset (Fin N × Fin M)) (i : Fin N) (j : Fin M) :
    menuOfPairs S i j = if (i, j) ∈ S then 1 else 0 := by
  unfold menuOfPairs; rfl

theorem isBinaryMenu_menuOfPairs {N M : ℕ} (S : Finset (Fin N × Fin M)) :
    IsBinaryMenu (menuOfPairs S) := by
  intro i j; simp only [menuOfPairs_apply]; split_ifs <;> simp

/-- Finite set of all $k$-feasible binary menus $\mathbf{X} \in \{0, 1\}^{N \times M}$. -/
def feasibleMenus (N M k : ℕ) : Finset (Matrix (Fin N) (Fin M) ℝ) :=
  ((Finset.univ : Finset (Finset (Fin N × Fin M))).image menuOfPairs).filter
    (fun X ↦ ∀ i : Fin N, menuSize X i ≤ (k : ℝ))

@[simp]
theorem mem_feasibleMenus {N M k : ℕ} {X : Matrix (Fin N) (Fin M) ℝ} :
    X ∈ feasibleMenus N M k ↔ IsFeasibleMenu k X := by
  unfold feasibleMenus
  rw [Finset.mem_filter, Finset.mem_image, isFeasibleMenu_iff]
  constructor
  · rintro ⟨⟨S, _, rfl⟩, hdeg⟩
    exact ⟨isBinaryMenu_menuOfPairs S, hdeg⟩
  · rintro ⟨hbin, hdeg⟩
    refine ⟨⟨Finset.univ.filter (fun p : Fin N × Fin M ↦ X p.1 p.2 = 1), Finset.mem_univ _, ?_⟩,
      hdeg⟩
    ext i j
    simp only [menuOfPairs_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hbin i j with h0 | h1 <;> simp [*]

theorem feasibleMenus_nonempty (N M k : ℕ) : (feasibleMenus N M k).Nonempty :=
  ⟨zeroMenu N M, mem_feasibleMenus.mpr (isFeasibleMenu_zeroMenu N M k)⟩

/-! ## Section 3: Deterministic Tie-Breaking and Sequential Response Dynamics -/

/-- A fixed deterministic tie-breaking rule assigns to each patient $i$ a priority permutation on
$\mathrm{Fin}\,(M + 1)$ (smaller image wins ties). -/
abbrev TieRule (N M : ℕ) := Fin N → Equiv.Perm (Fin (M + 1))

/-- Canonical index-order tie-breaking rule. -/
def defaultTieRule (N M : ℕ) : TieRule N M := fun _ ↦ Equiv.refl (Fin (M + 1))

@[simp]
theorem defaultTieRule_apply (N M : ℕ) (i : Fin N) :
    defaultTieRule N M i = Equiv.refl (Fin (M + 1)) := by
  unfold defaultTieRule; rfl

/-- Available options in $\mathrm{Fin}\,(M + 1)$ for patient $i$ given menu $\mathbf{X}$ and
remaining capacities `cap`: the exit option plus offered providers with strictly positive remaining
capacity. -/
def availOptions {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (cap : Fin M → ℕ) (i : Fin N) :
    Finset (Fin (M + 1)) :=
  Finset.univ.filter fun o ↦
    o = exitOpt M ∨ ∃ j : Fin M, o = providerOpt j ∧ X i j = 1 ∧ 0 < cap j

@[simp]
theorem mem_availOptions {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (cap : Fin M → ℕ)
    (i : Fin N) (o : Fin (M + 1)) :
    o ∈ availOptions X cap i ↔
      o = exitOpt M ∨ ∃ j : Fin M, o = providerOpt j ∧ X i j = 1 ∧ 0 < cap j := by
  unfold availOptions; simp

theorem exitOpt_mem_availOptions {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (cap : Fin M → ℕ)
    (i : Fin N) : exitOpt M ∈ availOptions X cap i := by
  simp

theorem providerOpt_mem_availOptions {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (cap : Fin M → ℕ)
    (i : Fin N) (j : Fin M) :
    providerOpt j ∈ availOptions X cap i ↔ X i j = 1 ∧ 0 < cap j := by
  simp only [mem_availOptions, providerOpt_ne_exitOpt, false_or, providerOpt_inj]
  constructor
  · rintro ⟨j', rfl, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, rfl, h1, h2⟩

theorem availOptions_mono_cap {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    {cap₁ cap₂ : Fin M → ℕ} (hle : ∀ j, cap₁ j ≤ cap₂ j) (i : Fin N) :
    availOptions X cap₁ i ⊆ availOptions X cap₂ i := by
  intro o ho
  rw [mem_availOptions] at ho ⊢
  rcases ho with rfl | ⟨j, rfl, hX, hpos⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, rfl, hX, lt_of_lt_of_le hpos (hle j)⟩

/-- Maximum utility $\max_{o \in S} \theta_{i, o}$ over a nonempty option set $S$. -/
def maxOptionUtility {M : ℕ} (θ_i : Fin (M + 1) → ℝ) (S : Finset (Fin (M + 1)))
    (hS : S.Nonempty) : ℝ :=
  (S.image θ_i).max' (hS.image θ_i)

theorem maxOptionUtility_def {M : ℕ} (θ_i : Fin (M + 1) → ℝ) (S : Finset (Fin (M + 1)))
    (hS : S.Nonempty) : maxOptionUtility θ_i S hS = (S.image θ_i).max' (hS.image θ_i) := by
  unfold maxOptionUtility; rfl

theorem le_maxOptionUtility {M : ℕ} (θ_i : Fin (M + 1) → ℝ) (S : Finset (Fin (M + 1)))
    (hS : S.Nonempty) {o : Fin (M + 1)} (ho : o ∈ S) :
    θ_i o ≤ maxOptionUtility θ_i S hS := by
  unfold maxOptionUtility
  exact Finset.le_max' (S.image θ_i) (θ_i o) (Finset.mem_image_of_mem θ_i ho)

theorem maxOptionUtility_le_iff {M : ℕ} (θ_i : Fin (M + 1) → ℝ) (S : Finset (Fin (M + 1)))
    (hS : S.Nonempty) {c : ℝ} :
    maxOptionUtility θ_i S hS ≤ c ↔ ∀ o ∈ S, θ_i o ≤ c := by
  unfold maxOptionUtility
  rw [Finset.max'_le_iff]
  simp

theorem maxOptionUtility_mono {M : ℕ} (θ_i : Fin (M + 1) → ℝ) {S₁ S₂ : Finset (Fin (M + 1))}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) :
    maxOptionUtility θ_i S₁ hS₁ ≤ maxOptionUtility θ_i S₂ hS₂ :=
  (maxOptionUtility_le_iff θ_i S₁ hS₁).mpr fun _ ho ↦
    le_maxOptionUtility θ_i S₂ hS₂ (hsub ho)

private theorem optMaximizers_nonempty {M : ℕ} (θ_i : Fin (M + 1) → ℝ)
    (S : Finset (Fin (M + 1))) (hS : S.Nonempty) :
    (S.filter (fun o ↦ θ_i o = maxOptionUtility θ_i S hS)).Nonempty := by
  unfold maxOptionUtility
  rcases Finset.mem_image.mp (Finset.max'_mem (S.image θ_i) (hS.image θ_i)) with ⟨o, hoS, hoEq⟩
  exact ⟨o, Finset.mem_filter.mpr ⟨hoS, hoEq⟩⟩

/-- Deterministic choice from a nonempty option set $S$, maximizing $\theta_{i, o}$ and breaking
ties by minimizing `tie i o`. -/
def selectFromSet {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (i : Fin N) (S : Finset (Fin (M + 1))) (hS : S.Nonempty) : Fin (M + 1) :=
  let B := S.filter (fun o ↦ θ i o = maxOptionUtility (θ i) S hS)
  have hB : B.Nonempty := optMaximizers_nonempty (θ i) S hS
  (tie i).symm ((B.image (tie i)).min' (hB.image (tie i)))

theorem selectFromSet_mem {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (i : Fin N) (S : Finset (Fin (M + 1))) (hS : S.Nonempty) :
    selectFromSet tie θ i S hS ∈ S := by
  unfold selectFromSet
  set B := S.filter (fun o ↦ θ i o = maxOptionUtility (θ i) S hS)
  have hB : B.Nonempty := optMaximizers_nonempty (θ i) S hS
  have hmin := Finset.min'_mem (B.image (tie i)) (hB.image (tie i))
  rcases Finset.mem_image.mp hmin with ⟨o, hoB, hoEq⟩
  have hsym : (tie i).symm ((B.image (tie i)).min' (hB.image (tie i))) = o := by
    rw [← hoEq, Equiv.symm_apply_apply]
  rw [hsym]
  exact (Finset.mem_filter.mp hoB).1

theorem utility_selectFromSet_eq_max {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (i : Fin N) (S : Finset (Fin (M + 1)))
    (hS : S.Nonempty) :
    θ i (selectFromSet tie θ i S hS) = maxOptionUtility (θ i) S hS := by
  unfold selectFromSet
  set B := S.filter (fun o ↦ θ i o = maxOptionUtility (θ i) S hS)
  have hB : B.Nonempty := optMaximizers_nonempty (θ i) S hS
  have hmin := Finset.min'_mem (B.image (tie i)) (hB.image (tie i))
  rcases Finset.mem_image.mp hmin with ⟨o, hoB, hoEq⟩
  have hsym : (tie i).symm ((B.image (tie i)).min' (hB.image (tie i))) = o := by
    rw [← hoEq, Equiv.symm_apply_apply]
  rw [hsym]
  exact (Finset.mem_filter.mp hoB).2

theorem le_utility_selectFromSet {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (i : Fin N) (S : Finset (Fin (M + 1)))
    (hS : S.Nonempty) {o : Fin (M + 1)} (ho : o ∈ S) :
    θ i o ≤ θ i (selectFromSet tie θ i S hS) := by
  rw [utility_selectFromSet_eq_max tie θ i S hS]
  exact le_maxOptionUtility (θ i) S hS ho

theorem selectFromSet_eq_of_strict_max {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (i : Fin N) (S : Finset (Fin (M + 1)))
    (hS : S.Nonempty) {o : Fin (M + 1)} (ho : o ∈ S)
    (hstrict : ∀ o' ∈ S, o' ≠ o → θ i o' < θ i o) :
    selectFromSet tie θ i S hS = o := by
  by_contra hne
  have h1 := le_utility_selectFromSet tie θ i S hS ho
  have h2 := hstrict _ (selectFromSet_mem tie θ i S hS) hne
  linarith

/-- Patient $i$'s greedy selection from available offered providers and the exit option. -/
def selectOption {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cap : Fin M → ℕ) (i : Fin N) : Fin (M + 1) :=
  selectFromSet tie θ i (availOptions X cap i) ⟨exitOpt M, exitOpt_mem_availOptions X cap i⟩

theorem selectOption_mem_availOptions {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cap : Fin M → ℕ) (i : Fin N) :
    selectOption tie θ X cap i ∈ availOptions X cap i := by
  unfold selectOption; exact selectFromSet_mem tie θ i _ _

theorem le_utility_selectOption {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cap : Fin M → ℕ) (i : Fin N) {o : Fin (M + 1)} (ho : o ∈ availOptions X cap i) :
    θ i o ≤ θ i (selectOption tie θ X cap i) := by
  unfold selectOption; exact le_utility_selectFromSet tie θ i _ _ ho

theorem exit_utility_le_selectOption {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cap : Fin M → ℕ) (i : Fin N) :
    θ i (exitOpt M) ≤ θ i (selectOption tie θ X cap i) :=
  le_utility_selectOption tie θ X cap i (exitOpt_mem_availOptions X cap i)

theorem utility_selectOption_eq_max {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cap : Fin M → ℕ) (i : Fin N) :
    θ i (selectOption tie θ X cap i) =
      maxOptionUtility (θ i) (availOptions X cap i)
        ⟨exitOpt M, exitOpt_mem_availOptions X cap i⟩ := by
  unfold selectOption; exact utility_selectFromSet_eq_max tie θ i _ _

theorem selectOption_eq_of_strict_max {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cap : Fin M → ℕ) (i : Fin N) {o : Fin (M + 1)} (ho : o ∈ availOptions X cap i)
    (hstrict : ∀ o' ∈ availOptions X cap i, o' ≠ o → θ i o' < θ i o) :
    selectOption tie θ X cap i = o := by
  unfold selectOption; exact selectFromSet_eq_of_strict_max tie θ i _ _ ho hstrict

/-- Decrement provider capacity vector by $1$ at option `o` if `o = providerOpt j`, leaving the
exit option unchanged. -/
def decCap {M : ℕ} (cap : Fin M → ℕ) (o : Fin (M + 1)) : Fin M → ℕ :=
  fun j ↦ if o = providerOpt j then cap j - 1 else cap j

theorem decCap_def {M : ℕ} (cap : Fin M → ℕ) (o : Fin (M + 1)) :
    decCap cap o = fun j ↦ if o = providerOpt j then cap j - 1 else cap j := by
  unfold decCap; rfl

@[simp]
theorem decCap_apply {M : ℕ} (cap : Fin M → ℕ) (o : Fin (M + 1)) (j : Fin M) :
    decCap cap o j = if o = providerOpt j then cap j - 1 else cap j := by
  unfold decCap; rfl

@[simp]
theorem decCap_exitOpt {M : ℕ} (cap : Fin M → ℕ) : decCap cap (exitOpt M) = cap := by
  unfold decCap; ext j; simp

theorem decCap_providerOpt_self {M : ℕ} (cap : Fin M → ℕ) (j : Fin M) :
    decCap cap (providerOpt j) j = cap j - 1 := by
  unfold decCap; simp

theorem decCap_providerOpt_of_ne {M : ℕ} (cap : Fin M → ℕ) {j k : Fin M} (h : j ≠ k) :
    decCap cap (providerOpt j) k = cap k := by
  unfold decCap; simp [h]

theorem decCap_le {M : ℕ} (cap : Fin M → ℕ) (o : Fin (M + 1)) (j : Fin M) :
    decCap cap o j ≤ cap j := by
  unfold decCap; split_ifs <;> omega

/-- Simulation state recording current remaining provider capacities and assigned options. -/
structure SimState (N M : ℕ) where
  /-- Remaining capacity for each provider $j \in \mathrm{Fin}\,M$. -/
  cap : Fin M → ℕ
  /-- Assigned option in $\mathrm{Fin}\,(M + 1)$ for each patient $i \in \mathrm{Fin}\,N$. -/
  choice : Fin N → Fin (M + 1)

/-- Single arrival step in the sequential response dynamics. -/
def stepSeq {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (st : SimState N M) (i : Fin N) : SimState N M :=
  let o := selectOption tie θ X st.cap i
  ⟨decCap st.cap o, Function.update st.choice i o⟩

theorem stepSeq_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (st : SimState N M) (i : Fin N) :
    stepSeq tie θ X st i =
      ⟨decCap st.cap (selectOption tie θ X st.cap i),
        Function.update st.choice i (selectOption tie θ X st.cap i)⟩ := by
  unfold stepSeq; rfl

@[simp]
theorem stepSeq_cap {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (st : SimState N M) (i : Fin N) :
    (stepSeq tie θ X st i).cap = decCap st.cap (selectOption tie θ X st.cap i) := by
  unfold stepSeq; rfl

@[simp]
theorem stepSeq_choice {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (st : SimState N M) (i : Fin N) :
    (stepSeq tie θ X st i).choice =
      Function.update st.choice i (selectOption tie θ X st.cap i) := by
  unfold stepSeq; rfl

/-- Sequential execution along an arrival list `L` starting from initial capacities `cBar`. -/
def runList {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (L : List (Fin N)) : SimState N M :=
  L.foldl (stepSeq tie θ X) ⟨cBar, fun _ ↦ exitOpt M⟩

theorem runList_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (L : List (Fin N)) :
    runList tie θ X cBar L = L.foldl (stepSeq tie θ X) ⟨cBar, fun _ ↦ exitOpt M⟩ := by
  unfold runList; rfl

@[simp]
theorem runList_nil {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) :
    runList tie θ X cBar [] = ⟨cBar, fun _ ↦ exitOpt M⟩ := by
  unfold runList; rfl

theorem runList_append {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (L₁ L₂ : List (Fin N)) :
    runList tie θ X cBar (L₁ ++ L₂) = L₂.foldl (stepSeq tie θ X) (runList tie θ X cBar L₁) := by
  unfold runList; rw [List.foldl_append]

@[simp]
theorem runList_concat {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (L : List (Fin N)) (i : Fin N) :
    runList tie θ X cBar (L ++ [i]) = stepSeq tie θ X (runList tie θ X cBar L) i := by
  rw [runList_append]; rfl

/-- Arrival list `[σ 0, σ 1, ..., σ (N - 1)]` induced by a permutation $\sigma$ of $[N]$. -/
def permList {N : ℕ} (σ : Equiv.Perm (Fin N)) : List (Fin N) :=
  (List.finRange N).map σ

theorem permList_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permList σ = (List.finRange N).map σ := by
  unfold permList; rfl

@[simp]
theorem length_permList {N : ℕ} (σ : Equiv.Perm (Fin N)) : (permList σ).length = N := by
  unfold permList; simp

theorem nodup_permList {N : ℕ} (σ : Equiv.Perm (Fin N)) : (permList σ).Nodup := by
  unfold permList; exact (List.nodup_finRange N).map σ.injective

theorem mem_permList {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) : i ∈ permList σ := by
  unfold permList
  rw [List.mem_map]
  exact ⟨σ.symm i, List.mem_finRange _, by simp⟩

@[simp]
theorem permList_getElem {N : ℕ} (σ : Equiv.Perm (Fin N)) (t : ℕ) (ht : t < N) :
    (permList σ)[t]'(by rw [length_permList]; exact ht) = σ ⟨t, ht⟩ := by
  simp [permList]

/-- Final realized option $s_i(\mathbf{X}, \boldsymbol{\sigma}; \boldsymbol{\theta}) \in
\mathrm{Fin}\,(M + 1)$ selected by patient $i$ under response order $\boldsymbol{\sigma}$. -/
def finalChoice {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    Fin (M + 1) :=
  (runList tie θ X cBar (permList σ)).choice i

theorem finalChoice_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    finalChoice tie θ X cBar σ i = (runList tie θ X cBar (permList σ)).choice i := by
  unfold finalChoice; rfl

/-- Realized remaining capacities after all patients in $\boldsymbol{\sigma}$ respond. -/
def finalCap {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) : Fin M → ℕ :=
  (runList tie θ X cBar (permList σ)).cap

theorem finalCap_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    finalCap tie θ X cBar σ = (runList tie θ X cBar (permList σ)).cap := by
  unfold finalCap; rfl

/-- Realized total utility $V_{\boldsymbol{\theta}}(\mathbf{X}, \boldsymbol{\sigma}) =
\sum_{i = 1}^N \theta_{i, s_i(\mathbf{X}, \boldsymbol{\sigma}; \boldsymbol{\theta})}$. -/
def realizedWelfare {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, θ i (finalChoice tie θ X cBar σ i)

theorem realizedWelfare_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    realizedWelfare tie θ X cBar σ = ∑ i : Fin N, θ i (finalChoice tie θ X cBar σ i) := by
  unfold realizedWelfare; rfl

/-- Realized total welfare relative to the exit-option baseline:
$V_{\boldsymbol{\theta}}(\mathbf{X}, \boldsymbol{\sigma}) - \sum_{i = 1}^N \theta_{i, M + 1}$. -/
def relRealizedWelfare {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  realizedWelfare tie θ X cBar σ - ∑ i : Fin N, θ i (exitOpt M)

theorem relRealizedWelfare_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θ X cBar σ =
      realizedWelfare tie θ X cBar σ - ∑ i : Fin N, θ i (exitOpt M) := by
  unfold relRealizedWelfare; rfl

/-- Expected welfare $V_{\boldsymbol{\theta}}(\mathbf{X}) = \mathbb{E}_{\boldsymbol{\sigma} \sim
\mathcal{D}}[V_{\boldsymbol{\theta}}(\mathbf{X}, \boldsymbol{\sigma})]$ for fixed true
utilities $\boldsymbol{\theta}$ over permutation distribution $\mathcal{D}$. -/
def expectedWelfareOrder {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ)
    (D : PMF (Equiv.Perm (Fin N))) : ℝ :=
  ∑ σ : Equiv.Perm (Fin N), (D σ).toReal * realizedWelfare tie θ X cBar σ

theorem expectedWelfareOrder_def {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (D : PMF (Equiv.Perm (Fin N))) :
    expectedWelfareOrder tie θ X cBar D =
      ∑ σ : Equiv.Perm (Fin N), (D σ).toReal * realizedWelfare tie θ X cBar σ := by
  unfold expectedWelfareOrder; rfl

/-- Omniscient optimal expected welfare $\mathrm{OPT}(\boldsymbol{\theta}) = \max_{\mathbf{X} \in
\mathcal{F}_k} V_{\boldsymbol{\theta}}(\mathbf{X})$ with full knowledge of
$\boldsymbol{\theta}$ (but not $\boldsymbol{\sigma}$). -/
def omniscientOpt {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) (k : ℕ) (D : PMF (Equiv.Perm (Fin N))) : ℝ :=
  ((feasibleMenus N M k).image fun X ↦ expectedWelfareOrder tie θ X cBar D).max'
    ((feasibleMenus_nonempty N M k).image _)

theorem omniscientOpt_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) (k : ℕ) (D : PMF (Equiv.Perm (Fin N))) :
    omniscientOpt tie θ cBar k D =
      ((feasibleMenus N M k).image fun X ↦ expectedWelfareOrder tie θ X cBar D).max'
        ((feasibleMenus_nonempty N M k).image _) := by
  unfold omniscientOpt; rfl

/-- Omniscient optimal expected welfare relative to the exit-option baseline. -/
def relOpt {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) (k : ℕ) (D : PMF (Equiv.Perm (Fin N))) : ℝ :=
  omniscientOpt tie θ cBar k D - ∑ i : Fin N, θ i (exitOpt M)

theorem relOpt_def {N M : ℕ} (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (cBar : Fin M → ℕ) (k : ℕ) (D : PMF (Equiv.Perm (Fin N))) :
    relOpt tie θ cBar k D = omniscientOpt tie θ cBar k D - ∑ i : Fin N, θ i (exitOpt M) := by
  unfold relOpt; rfl

/-! ## Section 4: Basic Invariants of Sequential Dynamics -/

theorem foldl_stepSeq_cap_le {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (L : List (Fin N)) (st : SimState N M) (j : Fin M) :
    (L.foldl (stepSeq tie θ X) st).cap j ≤ st.cap j := by
  induction L generalizing st with
  | nil => exact le_rfl
  | cons i rest ih =>
      simp only [List.foldl_cons]
      exact (ih _).trans (decCap_le _ _ _)

theorem foldl_stepSeq_choice_of_notMem {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (L : List (Fin N)) (st : SimState N M) {i : Fin N} (hi : i ∉ L) :
    (L.foldl (stepSeq tie θ X) st).choice i = st.choice i := by
  induction L generalizing st with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.mem_cons, not_or] at hi
      rw [List.foldl_cons, ih _ hi.2]
      simp [stepSeq, Function.update_of_ne hi.1]

theorem runList_append_cap_le {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (L₁ L₂ : List (Fin N)) (j : Fin M) :
    (runList tie θ X cBar (L₁ ++ L₂)).cap j ≤ (runList tie θ X cBar L₁).cap j := by
  rw [runList_append]
  exact foldl_stepSeq_cap_le tie θ X L₂ _ j

theorem runList_cap_le {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (L : List (Fin N)) (j : Fin M) :
    (runList tie θ X cBar L).cap j ≤ cBar j := by
  have h := runList_append_cap_le tie θ X cBar [] L j
  simpa using h

theorem finalChoice_eq_selectOption_of_split {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) {i : Fin N} {pre post : List (Fin N)}
    (hsplit : permList σ = pre ++ i :: post) :
    finalChoice tie θ X cBar σ i =
      selectOption tie θ X (runList tie θ X cBar pre).cap i := by
  have hnd : (pre ++ i :: post).Nodup := hsplit ▸ nodup_permList σ
  have hi_post : i ∉ post := by
    have hnd2 := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp hnd2).1
  rw [finalChoice_def, hsplit, runList_append, List.foldl_cons,
    foldl_stepSeq_choice_of_notMem tie θ X post _ hi_post]
  simp [stepSeq]

private theorem foldl_stepSeq_inv {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (L : List (Fin N)) (st : SimState N M)
    (hcap : ∀ j, st.cap j + (Finset.univ.filter fun i ↦ st.choice i = providerOpt j).card =
      cBar j)
    (hsupp : ∀ i j, st.choice i = providerOpt j → X i j = 1)
    (hnotin : ∀ i ∈ L, st.choice i = exitOpt M) (hnd : L.Nodup) :
    (∀ j, (L.foldl (stepSeq tie θ X) st).cap j +
        (Finset.univ.filter fun i ↦ (L.foldl (stepSeq tie θ X) st).choice i =
          providerOpt j).card = cBar j) ∧
      (∀ i j, (L.foldl (stepSeq tie θ X) st).choice i = providerOpt j → X i j = 1) := by
  induction L generalizing st with
  | nil => exact ⟨hcap, hsupp⟩
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.mem_cons, forall_eq_or_imp] at hnotin
      have ha_exit : st.choice a = exitOpt M := hnotin.1
      set st' : SimState N M := stepSeq tie θ X st a
      have ho_avail := selectOption_mem_availOptions tie θ X st.cap a
      have hcap' : ∀ j, st'.cap j +
          (Finset.univ.filter fun i ↦ st'.choice i = providerOpt j).card = cBar j := by
        intro j
        have hfilt :
            Finset.univ.filter (fun i ↦ st'.choice i = providerOpt j) =
              if selectOption tie θ X st.cap a = providerOpt j then
                insert a (Finset.univ.filter fun i ↦ st.choice i = providerOpt j)
              else Finset.univ.filter fun i ↦ st.choice i = providerOpt j := by
          ext i
          by_cases hia : i = a <;>
            by_cases hoj : selectOption tie θ X st.cap a = providerOpt j <;>
            simp [st', stepSeq, Function.update, hia, hoj, ha_exit]
        rw [hfilt]
        have ha_notMem : a ∉ Finset.univ.filter (fun i ↦ st.choice i = providerOpt j) := by
          simp [ha_exit]
        by_cases hoj : selectOption tie θ X st.cap a = providerOpt j
        · simp only [hoj, ↓reduceIte, Finset.card_insert_of_notMem ha_notMem]
          have hpos : 0 < st.cap j := by
            rw [hoj, providerOpt_mem_availOptions] at ho_avail
            exact ho_avail.2
          have hdec : st'.cap j = st.cap j - 1 := by
            simp [st', stepSeq, decCap, hoj]
          have hcb := hcap j
          omega
        · simp only [hoj, ↓reduceIte]
          have hdec : st'.cap j = st.cap j := by
            simp [st', stepSeq, decCap, hoj]
          rw [hdec]
          exact hcap j
      have hsupp' : ∀ i j, st'.choice i = providerOpt j → X i j = 1 := by
        intro i j hij
        by_cases hia : i = a
        · subst hia
          have hoj : selectOption tie θ X st.cap i = providerOpt j := by
            simpa [st', stepSeq] using hij
          rw [hoj, providerOpt_mem_availOptions] at ho_avail
          exact ho_avail.1
        · exact hsupp i j (by simpa [st', stepSeq, Function.update_of_ne hia] using hij)
      have hnotin' : ∀ i ∈ rest, st'.choice i = exitOpt M := by
        intro i hi
        have hia : i ≠ a := fun h ↦ hnd.1 (h ▸ hi)
        simpa [st', stepSeq, Function.update_of_ne hia] using hnotin.2 i hi
      exact ih st' hcap' hsupp' hnotin' hnd.2

/-- Capacity conservation: for every provider $j$, the final remaining capacity plus the number of
patients assigned to $j$ equals $\bar{c}_j$. -/
theorem finalCap_add_fill_eq {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (j : Fin M) :
    finalCap tie θ X cBar σ j +
      (Finset.univ.filter fun i ↦ finalChoice tie θ X cBar σ i = providerOpt j).card = cBar j := by
  unfold finalCap finalChoice runList
  have h := foldl_stepSeq_inv tie θ X cBar (permList σ) ⟨cBar, fun _ ↦ exitOpt M⟩
    (fun j ↦ by simp) (fun i j h ↦ by simp at h) (fun _ _ ↦ rfl) (nodup_permList σ)
  exact h.1 j

/-- Every realized patient--provider match uses an offered edge $X_{i, j} = 1$. -/
theorem menu_eq_one_of_finalChoice {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) {i : Fin N} {j : Fin M}
    (hij : finalChoice tie θ X cBar σ i = providerOpt j) : X i j = 1 := by
  unfold finalChoice runList at hij
  have h := foldl_stepSeq_inv tie θ X cBar (permList σ) ⟨cBar, fun _ ↦ exitOpt M⟩
    (fun j ↦ by simp) (fun i j h ↦ by simp at h) (fun _ _ ↦ rfl) (nodup_permList σ)
  exact h.2 i j hij

/-- Total realized matches for provider $j$ never exceed $\bar{c}_j$. -/
theorem fill_le_cap {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (j : Fin M) :
    (Finset.univ.filter fun i ↦ finalChoice tie θ X cBar σ i = providerOpt j).card ≤ cBar j := by
  have h := finalCap_add_fill_eq tie θ X cBar σ j
  omega

/-- Every patient realizes utility at least as large as their exit option. -/
theorem exit_utility_le_finalChoice {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    θ i (exitOpt M) ≤ θ i (finalChoice tie θ X cBar σ i) := by
  have hmem : i ∈ permList σ := mem_permList σ i
  rcases List.append_of_mem hmem with ⟨pre, post, hsplit⟩
  have hnd : (pre ++ i :: post).Nodup := hsplit ▸ nodup_permList σ
  have hi_post : i ∉ post := by
    have hnd2 := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp hnd2).1
  unfold finalChoice
  rw [hsplit, runList_append, List.foldl_cons]
  have hfreeze :
      (post.foldl (stepSeq tie θ X)
        (stepSeq tie θ X (runList tie θ X cBar pre) i)).choice i =
      (stepSeq tie θ X (runList tie θ X cBar pre) i).choice i :=
    foldl_stepSeq_choice_of_notMem tie θ X post _ hi_post
  rw [hfreeze]
  simp only [stepSeq, Function.update_self]
  exact exit_utility_le_selectOption tie θ X (runList tie θ X cBar pre).cap i

/-- Expressing relative realized welfare directly in terms of utility advantages $\Delta_{i, j}$. -/
theorem relRealizedWelfare_eq_sum {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θ X cBar σ =
      ∑ i : Fin N,
        match optToOption (finalChoice tie θ X cBar σ i) with
        | none => 0
        | some j => utilityAdv θ i j := by
  unfold relRealizedWelfare realizedWelfare
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_exitOpt_or_exists_providerOpt (finalChoice tie θ X cBar σ i) with he | ⟨j, hj⟩
  · rw [he, optToOption_exitOpt]; simp
  · rw [hj, optToOption_providerOpt]; simp [utilityAdv_def]

theorem expectedWelfareOrder_le_omniscientOpt {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {X : Matrix (Fin N) (Fin M) ℝ}
    {cBar : Fin M → ℕ} {k : ℕ} (hX : IsFeasibleMenu k X)
    (D : PMF (Equiv.Perm (Fin N))) :
    expectedWelfareOrder tie θ X cBar D ≤ omniscientOpt tie θ cBar k D := by
  unfold omniscientOpt
  exact Finset.le_max'
    ((feasibleMenus N M k).image (fun X' ↦ expectedWelfareOrder tie θ X' cBar D)) _
    (Finset.mem_image_of_mem (fun X' ↦ expectedWelfareOrder tie θ X' cBar D)
      (mem_feasibleMenus.mpr hX))

theorem exists_feasibleMenu_eq_omniscientOpt {N M : ℕ} (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) (k : ℕ)
    (D : PMF (Equiv.Perm (Fin N))) :
    ∃ X, IsFeasibleMenu k X ∧ expectedWelfareOrder tie θ X cBar D =
      omniscientOpt tie θ cBar k D := by
  unfold omniscientOpt
  rcases Finset.mem_image.mp
      (Finset.max'_mem
        ((feasibleMenus N M k).image (fun X' ↦ expectedWelfareOrder tie θ X' cBar D))
        ((feasibleMenus_nonempty N M k).image
          (fun X' ↦ expectedWelfareOrder tie θ X' cBar D))) with
    ⟨X, hXmem, hXeq⟩
  exact ⟨X, mem_feasibleMenus.mp hXmem, hXeq⟩

end
end Papers.arxiv_2502_10353
