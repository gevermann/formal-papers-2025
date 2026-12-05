module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Pointed
public import PaperLib.Analysis.LocallyConvex.ProductBoxDual
public import PaperLib.Optimization.VariationalAnalysis.ClosednessRegarding
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Core Definitions and Dual-Space Constructions for Farkas-Type Characterizations

This module defines the shared convex-analytic predicates, primal perturbation functions, primal
epigraphical sets, dual constraint sets, and Farkas-type consequence statements studied in
Nguyen Dinh, Miguel A. Goberna, and Michel Volle, *Primal and Dual Characterizations for Farkas
type Lemmas in Terms of Closedness Criteria* (`arXiv:2503.04226v1`), stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04226.effectiveDomain`, `Papers.arxiv_2503_04226.IsProperConvex`,
  `Papers.arxiv_2503_04226.InGamma`: effective domain $\mathrm{dom}\,f$, proper convex
  extended-real functions, and the class $\Gamma(X)$ of lower semicontinuous proper convex
  functions.
- `Papers.arxiv_2503_04226.posDualCone`, `Papers.arxiv_2503_04226.negDualCone`,
  `Papers.arxiv_2503_04226.normalCone`: positive dual cone $Q^+$, negative dual cone $Q^-$, and
  convex normal cone $N(C, a) = \partial \delta_C(a)$ in `WeakDual ℝ X`.
- `Papers.arxiv_2503_04226.FarkasPrimal`, `Papers.arxiv_2503_04226.FarkasDual`,
  `Papers.arxiv_2503_04226.FarkasSimpleDual`: the primal consequence relation $(\mathcal{A})$ and
  its dual counterparts $(\mathcal{B})$ and $(\mathcal{B}_0)$.
- `Papers.arxiv_2503_04226.primalMapH`, `Papers.arxiv_2503_04226.primalSetF`,
  `Papers.arxiv_2503_04226.perturbationF`, `Papers.arxiv_2503_04226.perturbationF0`,
  `Papers.arxiv_2503_04226.primalSetF0`: primal lifting map $H$, epigraphical projection sets
  $\mathcal{F} \subseteq X \times Y \times \mathbb{R}$ and $\mathcal{F}_0 \subseteq Y \times
  \mathbb{R}$, and perturbation functions $F$ and $F_0$.
- `Papers.arxiv_2503_04226.dualSetLambda`, `Papers.arxiv_2503_04226.dualConeK`,
  `Papers.arxiv_2503_04226.conjugateGraph`: dual constraint image $\Lambda$, characteristic dual
  set $K = \Lambda + \mathrm{epi}\,\sigma_C \subseteq \mathrm{WeakDual}\,\mathbb{R}\,X \times
  \mathbb{R}$, and conjugate graph $\mathrm{gph}\,f^\star$.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`):

- Section 1 (`DGV_25_3_3.tex:1050–1105`): `posDualCone`, `negDualCone`, `effectiveDomain`,
  `IsProperConvex`, `FarkasPrimal` ($(\mathcal{A})$), `FarkasDual` ($(\mathcal{B})$).
- Section 2 (`DGV_25_3_3.tex:1165–1386`): `primalMapH` ($H$),
  `primalSetF` ($\mathcal{F}$), `perturbationF` ($F$), `perturbationF0` ($F_0$),
  `FarkasSimpleDual` ($(\mathcal{B}_0)$), `primalSetF0` ($\mathcal{F}_0$).
- Section 3 (`DGV_25_3_3.tex:1496–1653`, lines 1862–1868):
  `InGamma` ($\Gamma(X)$), `dualSetLambda` ($\Lambda$), `dualConeK` ($K$), `conjugateGraph`
  ($\mathrm{gph}\,f^\star$).
- Section 6.1 (`DGV_25_3_3.tex:2401–2414`): `normalCone` ($N(C, a) = \partial \delta_C(a)$).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Effective domain, proper convex functions, and the class $\Gamma(X)$ -/

section ProperAndGamma

/-- The effective domain $\{x \in X \mid f(x) \neq +\infty\}$ of an extended-real function
$f : X \to \overline{\mathbb{R}}$. -/
def effectiveDomain {X : Type*} (f : X → EReal) : Set X :=
  {x : X | f x ≠ ⊤}

/-- Definitional unfolding of `effectiveDomain`. -/
theorem effectiveDomain_def {X : Type*} (f : X → EReal) :
    effectiveDomain f = {x : X | f x ≠ ⊤} := by rfl

@[simp, grind =]
theorem mem_effectiveDomain_iff {X : Type*} {f : X → EReal} {x : X} :
    x ∈ effectiveDomain f ↔ f x ≠ ⊤ := by rfl

@[simp]
theorem effectiveDomain_charIndicator {X : Type*} (C : Set X) :
    effectiveDomain (charIndicator C) = C := by
  rw [effectiveDomain_def]
  exact setOf_charIndicator_ne_top C

@[simp]
theorem effectiveDomain_coe {X : Type*} (g : X → ℝ) :
    effectiveDomain (fun x ↦ (g x : EReal)) = Set.univ := by
  ext x
  simp

/-- An extended-real function $f : X \to \overline{\mathbb{R}}$ on a real module $X$ is *proper
convex* if it never takes $-\infty$, attains a value different from $+\infty$ at some point, and
has a convex real epigraph in $X \times \mathbb{R}$. -/
def IsProperConvex {X : Type*} [AddCommMonoid X] [Module ℝ X] (f : X → EReal) : Prop :=
  IsProperPotential f ∧ Convex ℝ (epigraph f)

/-- Definitional unfolding of `IsProperConvex`. -/
theorem isProperConvex_def {X : Type*} [AddCommMonoid X] [Module ℝ X] (f : X → EReal) :
    IsProperConvex f = (IsProperPotential f ∧ Convex ℝ (epigraph f)) := by rfl

@[simp, grind =]
theorem isProperConvex_iff {X : Type*} [AddCommMonoid X] [Module ℝ X] {f : X → EReal} :
    IsProperConvex f ↔ (∀ x, f x ≠ ⊥) ∧ (∃ x₀, f x₀ ≠ ⊤) ∧ Convex ℝ (epigraph f) := by
  rw [isProperConvex_def, isProperPotential_iff, and_assoc]

/-- Extraction of `IsProperPotential` from `IsProperConvex`. -/
theorem IsProperConvex.isProperPotential {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hf : IsProperConvex f) : IsProperPotential f := by
  exact hf.1

/-- Extraction of epigraphical convexity from `IsProperConvex`. -/
theorem IsProperConvex.convex_epigraph {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hf : IsProperConvex f) : Convex ℝ (epigraph f) := by
  exact hf.2

/-- A proper convex function never takes the value $-\infty$. -/
theorem IsProperConvex.ne_bot {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hf : IsProperConvex f) (x : X) : f x ≠ ⊥ :=
  hf.isProperPotential.ne_bot x

/-- A proper convex function has nonempty effective domain. -/
theorem IsProperConvex.nonempty_effectiveDomain {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hf : IsProperConvex f) : (effectiveDomain f).Nonempty := by
  rw [effectiveDomain_def]
  exact hf.isProperPotential.exists_ne_top

/-- The effective domain of a proper convex function is convex. -/
theorem IsProperConvex.convex_effectiveDomain {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → EReal} (hf : IsProperConvex f) : Convex ℝ (effectiveDomain f) := by
  rw [effectiveDomain_def]
  have hep : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    simpa [epigraph_def] using hf.convex_epigraph
  exact TauCeti.convex_setOf_ne_top hep

/-- The characteristic indicator $\delta_C$ of any nonempty convex set $C \subseteq X$ is proper
convex. -/
theorem isProperConvex_charIndicator {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {C : Set X} (hCne : C.Nonempty) (hCconv : Convex ℝ C) :
    IsProperConvex (charIndicator C) := by
  rw [isProperConvex_def]
  refine ⟨⟨charIndicator_ne_bot C, ?_⟩, ?_⟩
  · rcases hCne with ⟨x₀, hx₀⟩
    exact ⟨x₀, by simp [charIndicator_of_mem hx₀]⟩
  · rw [epigraph_def]
    exact convex_epigraph_charIndicator_iff.mpr hCconv

/-- A function $f : X \to \overline{\mathbb{R}}$ belongs to $\Gamma(X)$ if it is lower
semicontinuous, proper, and convex. -/
def InGamma {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    (f : X → EReal) : Prop :=
  LowerSemicontinuous f ∧ IsProperConvex f

/-- Definitional unfolding of `InGamma`. -/
theorem inGamma_def {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    (f : X → EReal) :
    InGamma f = (LowerSemicontinuous f ∧ IsProperConvex f) := by rfl

@[simp, grind =]
theorem inGamma_iff {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    {f : X → EReal} :
    InGamma f ↔ LowerSemicontinuous f ∧ IsProperConvex f := by rfl

/-- Lower semicontinuity projection from `InGamma`. -/
theorem InGamma.lowerSemicontinuous {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {f : X → EReal} (hf : InGamma f) : LowerSemicontinuous f := by
  exact hf.1

/-- Proper-convexity projection from `InGamma`. -/
theorem InGamma.isProperConvex {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {f : X → EReal} (hf : InGamma f) : IsProperConvex f := by
  exact hf.2

/-- A function in $\Gamma(X)$ never takes the value $-\infty$. -/
theorem InGamma.ne_bot {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {f : X → EReal} (hf : InGamma f) (x : X) : f x ≠ ⊥ :=
  hf.isProperConvex.ne_bot x

/-- A function in $\Gamma(X)$ has convex epigraph. -/
theorem InGamma.convex_epigraph {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {f : X → EReal} (hf : InGamma f) : Convex ℝ (epigraph f) :=
  hf.isProperConvex.convex_epigraph

/-- A function in $\Gamma(X)$ has nonempty effective domain. -/
theorem InGamma.nonempty_effectiveDomain {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {f : X → EReal} (hf : InGamma f) : (effectiveDomain f).Nonempty :=
  hf.isProperConvex.nonempty_effectiveDomain

/-- The characteristic indicator $\delta_C$ of any nonempty closed convex set $C \subseteq X$
belongs to $\Gamma(X)$. -/
theorem inGamma_charIndicator {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    {C : Set X} (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hCcl : IsClosed C) :
    InGamma (charIndicator C) := by
  rw [inGamma_def]
  exact ⟨lowerSemicontinuous_charIndicator_iff.mpr hCcl, isProperConvex_charIndicator hCne hCconv⟩

/-- Every continuous affine function $x \mapsto \langle x', x \rangle + c$ on a real topological
vector space belongs to $\Gamma(X)$. -/
theorem inGamma_affine {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (x' : WeakDual ℝ X) (c : ℝ) :
    InGamma (fun x : X ↦ ((x' x + c : ℝ) : EReal)) := by
  rw [inGamma_def, isProperConvex_def]
  refine ⟨?_, ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_⟩⟩
  · exact (EReal.continuous_coe_iff.mpr (x'.continuous.add continuous_const)).lowerSemicontinuous
  · rw [epigraph_def]
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have h1 : x' p₁.1 + c ≤ p₁.2 := EReal.coe_le_coe_iff.mp hp₁
    have h2 : x' p₂.1 + c ≤ p₂.2 := EReal.coe_le_coe_iff.mp hp₂
    change (((x' (a • p₁.1 + b • p₂.1) + c : ℝ) : EReal) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal))
    rw [EReal.coe_le_coe_iff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have habc : a * c + b * c = c := by linear_combination c * hab
    have ha1 : a * (x' p₁.1 + c) ≤ a * p₁.2 := mul_le_mul_of_nonneg_left h1 ha
    have hb2 : b * (x' p₂.1 + c) ≤ b * p₂.2 := mul_le_mul_of_nonneg_left h2 hb
    linarith

private lemma lowerSemicontinuous_add_coe_of_continuous {Z : Type*} [TopologicalSpace Z]
    {f : Z → EReal} (hf : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥)
    {g : Z → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun z ↦ f z + (g z : EReal)) := by
  intro z y hy
  obtain ⟨m, hym, hmlt⟩ := EReal.exists_between_coe_real hy
  dsimp only at hmlt
  have hlt_f : ((m - g z : ℝ) : EReal) < f z := by
    by_cases hfz : f z = ⊤
    · rw [hfz]
      exact EReal.coe_lt_top (m - g z)
    · rw [← EReal.coe_toReal hfz (hf_bot z)] at hmlt ⊢
      rw [← EReal.coe_add] at hmlt
      exact EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hmlt])
  obtain ⟨q, hmq, hqf⟩ := EReal.exists_between_coe_real hlt_f
  have hmq_real : m - g z < q := EReal.coe_lt_coe_iff.mp hmq
  have hg_ev : ∀ᶠ w in 𝓝 z, m - q < g w :=
    (isOpen_lt continuous_const hg).mem_nhds (by change m - q < g z; linarith)
  filter_upwards [hf z (q : EReal) hqf, hg_ev] with w hfw hgw
  refine hym.trans ?_
  by_cases hfw_top : f w = ⊤
  · rw [hfw_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact EReal.coe_lt_top m
  · rw [← EReal.coe_toReal hfw_top (hf_bot w)] at hfw ⊢
    rw [← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hfw])

/-- Perturbing $f \in \Gamma(X)$ by subtracting a continuous affine form
$x \mapsto \langle x', x \rangle + r$ preserves membership in $\Gamma(X)$. -/
theorem InGamma.sub_affine {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {f : X → EReal} (hf : InGamma f) (x' : WeakDual ℝ X) (r : ℝ) :
    InGamma (fun x : X ↦ f x + (((-x' x - r : ℝ)) : EReal)) := by
  have hcont : Continuous (fun x : X ↦ (-x' x - r : ℝ)) :=
    x'.continuous.neg.sub continuous_const
  rw [inGamma_def, isProperConvex_def]
  refine ⟨lowerSemicontinuous_add_coe_of_continuous hf.lowerSemicontinuous hf.ne_bot hcont,
    ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro x hbot
    rcases (EReal.add_eq_bot_iff.mp hbot) with h | h
    · exact hf.ne_bot x h
    · exact EReal.coe_ne_bot _ h
  · obtain ⟨x₀, hx₀⟩ := hf.nonempty_effectiveDomain
    rw [mem_effectiveDomain_iff] at hx₀
    refine ⟨x₀, ?_⟩
    dsimp only
    rw [← EReal.coe_toReal hx₀ (hf.ne_bot x₀), ← EReal.coe_add]
    exact EReal.coe_ne_top _
  · rw [epigraph_def]
    have hconv : Convex ℝ {p : X × ℝ |
        f p.1 + (((TauCeti.weakDualPairing ℝ X).flip p.1 (-x') + (-r) : ℝ) : EReal) ≤
          (p.2 : EReal)} := by
      rw [TauCeti.convex_epigraph_add_affine_iff
        ((TauCeti.weakDualPairing ℝ X).flip) (-x') (-r)]
      simpa [epigraph_def] using hf.convex_epigraph
    have heq : {p : X × ℝ | f p.1 + (((-x' p.1 - r : ℝ)) : EReal) ≤ (p.2 : EReal)} =
        {p : X × ℝ |
          f p.1 + (((TauCeti.weakDualPairing ℝ X).flip p.1 (-x') + (-r) : ℝ) : EReal) ≤
            (p.2 : EReal)} := by
      ext p
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, TauCeti.weakDualPairing_flip_apply]
      have hneg : (-x') p.1 = -(x' p.1) := rfl
      rw [hneg, sub_eq_add_neg]
    rwa [heq]

end ProperAndGamma

/-! ### Dual cones and normal cones in `WeakDual ℝ X` -/

section ConesAndNormalCone

/-- The positive dual cone $Q^+ := \{y' \in \mathrm{WeakDual}\,\mathbb{R}\,Y \mid \forall y \in Q,\,
0 \le y'(y)\}$ of a subset $Q \subseteq Y$. -/
def posDualCone {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    (Q : Set Y) : Set (WeakDual ℝ Y) :=
  {y' : WeakDual ℝ Y | ∀ y ∈ Q, 0 ≤ y' y}

/-- Definitional unfolding of `posDualCone`. -/
theorem posDualCone_def {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    (Q : Set Y) :
    posDualCone Q = {y' : WeakDual ℝ Y | ∀ y ∈ Q, 0 ≤ y' y} := by rfl

@[simp, grind =]
theorem mem_posDualCone_iff {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    {Q : Set Y} {y' : WeakDual ℝ Y} :
    y' ∈ posDualCone Q ↔ ∀ y ∈ Q, 0 ≤ y' y := by rfl

/-- The negative dual cone $Q^- := \{y' \in \mathrm{WeakDual}\,\mathbb{R}\,Y \mid \forall y \in Q,\,
y'(y) \le 0\}$ of a subset $Q \subseteq Y$. -/
def negDualCone {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    (Q : Set Y) : Set (WeakDual ℝ Y) :=
  {y' : WeakDual ℝ Y | ∀ y ∈ Q, y' y ≤ 0}

/-- Definitional unfolding of `negDualCone`. -/
theorem negDualCone_def {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    (Q : Set Y) :
    negDualCone Q = {y' : WeakDual ℝ Y | ∀ y ∈ Q, y' y ≤ 0} := by rfl

@[simp, grind =]
theorem mem_negDualCone_iff {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    {Q : Set Y} {y' : WeakDual ℝ Y} :
    y' ∈ negDualCone Q ↔ ∀ y ∈ Q, y' y ≤ 0 := by rfl

/-- A negated dual functional $-y'$ belongs to $Q^-$ if and only if $y'$ belongs to $Q^+$. -/
theorem neg_mem_negDualCone_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {Q : Set Y} {y' : WeakDual ℝ Y} :
    -y' ∈ negDualCone Q ↔ y' ∈ posDualCone Q := by
  rw [mem_negDualCone_iff, mem_posDualCone_iff]
  refine forall₂_congr fun y _ ↦ ?_
  change -(y' y) ≤ 0 ↔ 0 ≤ y' y
  exact neg_nonpos

/-- A negated dual functional $-y'$ belongs to $Q^+$ if and only if $y'$ belongs to $Q^-$. -/
theorem neg_mem_posDualCone_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {Q : Set Y} {y' : WeakDual ℝ Y} :
    -y' ∈ posDualCone Q ↔ y' ∈ negDualCone Q := by
  rw [mem_posDualCone_iff, mem_negDualCone_iff]
  refine forall₂_congr fun y _ ↦ ?_
  change 0 ≤ -(y' y) ↔ y' y ≤ 0
  exact neg_nonneg

/-- The negative dual cone $Q^-$ equals $-Q^+$. -/
theorem negDualCone_eq_neg_posDualCone {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] (Q : Set Y) :
    negDualCone Q = -posDualCone Q := by
  ext y'
  rw [Set.mem_neg, neg_mem_posDualCone_iff]

/-- For any nonempty convex cone $Q \subseteq Y$ (not necessarily containing $0$), its support
function equals the characteristic indicator $\delta_{Q^-}$ of its negative dual cone. -/
theorem supportFun_convexCone_eq_charIndicator_negDualCone
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (Q : ConvexCone ℝ Y) (hQne : (Q : Set Y).Nonempty) :
    supportFun (TauCeti.weakDualPairing ℝ Y).flip (Q : Set Y) =
      charIndicator (negDualCone (Q : Set Y)) := by
  ext y'
  by_cases hy' : y' ∈ negDualCone (Q : Set Y)
  · rw [charIndicator_of_mem hy']
    refine le_antisymm ?_ ?_
    · rw [supportFun_le_iff]
      intro y hy
      rw [TauCeti.weakDualPairing_flip_apply]
      exact EReal.coe_nonpos.mpr (hy' y hy)
    · by_contra hnot
      have hlt : supportFun (TauCeti.weakDualPairing ℝ Y).flip (Q : Set Y) y' < (0 : EReal) :=
        lt_of_not_ge hnot
      obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
      have hr : r < 0 := EReal.coe_lt_coe_iff.mp hr_lt
      rcases hQne with ⟨q₀, hq₀⟩
      by_cases hval : y' q₀ = 0
      · have hle := le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hq₀ y'
        rw [TauCeti.weakDualPairing_flip_apply, hval] at hle
        exact not_lt_of_ge hle (hr_gt.trans hr_lt)
      · have hneg : y' q₀ < 0 := lt_of_le_of_ne (hy' q₀ hq₀) hval
        let t : ℝ := (r / 2) / y' q₀
        have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hneg
        have htq₀ : t • q₀ ∈ (Q : Set Y) := Q.smul_mem ht_pos hq₀
        have hle := le_supportFun (TauCeti.weakDualPairing ℝ Y).flip htq₀ y'
        have heval : y' (t • q₀) = r / 2 := by
          simp [t, map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne]
        rw [TauCeti.weakDualPairing_flip_apply, heval] at hle
        have hlt2 : (r : EReal) < ((r / 2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
        exact not_lt_of_ge (hle.trans hr_gt.le) hlt2
  · rw [charIndicator_of_notMem hy']
    rw [mem_negDualCone_iff] at hy'
    push Not at hy'
    obtain ⟨q₀, hq₀, hpos⟩ := hy'
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    let t : ℝ := (max r 0 + 1) / y' q₀
    have ht_pos : 0 < t := div_pos (by positivity) hpos
    have htq₀ : t • q₀ ∈ (Q : Set Y) := Q.smul_mem ht_pos hq₀
    have hle := le_supportFun (TauCeti.weakDualPairing ℝ Y).flip htq₀ y'
    have heval : y' (t • q₀) = max r 0 + 1 := by
      simp [t, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
    rw [TauCeti.weakDualPairing_flip_apply, heval] at hle
    have hlt : (r : EReal) < ((max r 0 + 1 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt (le_max_left r 0) (by linarith))
    exact hlt.trans_le hle

/-- For any nonempty convex cone $Q \subseteq Y$, its barrier cone equals $Q^-$. -/
theorem barrierCone_convexCone_eq_negDualCone
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (Q : ConvexCone ℝ Y) (hQne : (Q : Set Y).Nonempty) :
    barrierCone (TauCeti.weakDualPairing ℝ Y).flip (Q : Set Y) = negDualCone (Q : Set Y) := by
  ext y'
  rw [mem_barrierCone_iff, supportFun_convexCone_eq_charIndicator_negDualCone Q hQne,
    ne_eq, charIndicator_eq_top_iff, not_not]

/-- Support function of the whole space `Set.univ` equals $\delta_{\{0\}}$. -/
@[scoped simp]
theorem supportFun_univ_eq_charIndicator_zero
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :
    supportFun (TauCeti.weakDualPairing ℝ X).flip (Set.univ : Set X) =
      charIndicator ({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) := by
  have htop : (⊤ : ConvexCone ℝ X).Pointed := trivial
  have hne : ((⊤ : ConvexCone ℝ X) : Set X).Nonempty := ⟨0, htop⟩
  have h := supportFun_convexCone_eq_charIndicator_negDualCone (⊤ : ConvexCone ℝ X) hne
  have hneg : negDualCone (Set.univ : Set X) = {(0 : WeakDual ℝ X)} := by
    ext x'
    rw [mem_negDualCone_iff, Set.mem_singleton_iff]
    refine ⟨fun hx' ↦ ?_, fun hx' x _ ↦ ?_⟩
    · apply WeakDual.toStrongDual.injective
      ext x
      have h1 : x' x ≤ 0 := hx' x trivial
      have h2 : x' (-x) ≤ 0 := hx' (-x) trivial
      rw [map_neg] at h2
      change x' x = 0
      linarith
    · rw [hx']
      change (0 : ℝ) ≤ 0
      exact le_rfl
  simpa [hneg] using h

/-- Barrier cone of the whole space `Set.univ` equals `{(0 : WeakDual ℝ X)}`. -/
@[scoped simp]
theorem barrierCone_univ_eq_singleton_zero
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :
    barrierCone (TauCeti.weakDualPairing ℝ X).flip (Set.univ : Set X) = {(0 : WeakDual ℝ X)} := by
  ext x'
  simp [mem_barrierCone_iff, charIndicator_eq_top_iff]

/-- Epigraph of the support function of `Set.univ` equals `{0} ×ˢ Set.Ici 0`. -/
theorem epigraph_supportFun_univ
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :
    epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip (Set.univ : Set X)) =
      ({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.Ici (0 : ℝ) := by
  ext ⟨x', r⟩
  rw [mem_epigraph_iff, supportFun_univ_eq_charIndicator_zero, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_Ici]
  by_cases hx' : x' = 0
  · simp [hx']
  · simp [hx', charIndicator_of_notMem]

/-- The convex normal cone $N(C, a) := \partial \delta_C(a)$ to $C \subseteq X$ at $a \in X$ in
$\mathrm{WeakDual}\,\mathbb{R}\,X$. -/
noncomputable def normalCone {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (C : Set X) (a : X) : Set (WeakDual ℝ X) :=
  subdifferential (TauCeti.weakDualPairing ℝ X).flip (charIndicator C) a

/-- Definitional unfolding of `normalCone`. -/
theorem normalCone_def {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (C : Set X) (a : X) :
    normalCone C a = subdifferential (TauCeti.weakDualPairing ℝ X).flip (charIndicator C) a := by
  rfl

@[simp, grind =]
theorem mem_normalCone_iff {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {C : Set X} {a : X} {x' : WeakDual ℝ X} :
    x' ∈ normalCone C a ↔ a ∈ C ∧ ∀ x ∈ C, x' (x - a) ≤ 0 := by
  rw [normalCone_def, mem_subdifferential_charIndicator_iff]
  simp

/-- Membership in `normalCone C a` expressed via `supportFun`: $x' \in N(C, a)$ if and only if
$a \in C$ and $\sigma_C(x') \le \langle x', a \rangle$. -/
theorem mem_normalCone_iff_supportFun_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {C : Set X} {a : X} {x' : WeakDual ℝ X} :
    x' ∈ normalCone C a ↔
      a ∈ C ∧ supportFun (TauCeti.weakDualPairing ℝ X).flip C x' ≤ (x' a : EReal) := by
  rw [mem_normalCone_iff, supportFun_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxa := h x hx
    rw [map_sub] at hxa
    rw [TauCeti.weakDualPairing_flip_apply]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  · have hle := h x hx
    rw [TauCeti.weakDualPairing_flip_apply] at hle
    have hxa : x' x ≤ x' a := EReal.coe_le_coe_iff.mp hle
    rw [map_sub]
    linarith

end ConesAndNormalCone

/-! ### Farkas consequence statements and primal/dual sets -/

section FarkasDefs

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The primal Farkas consequence statement $(\mathcal{A})$: every feasible point
$x \in C \cap \mathbb{A}^{-1}(D)$ satisfies $0 \le f(x)$. -/
def FarkasPrimal (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) : Prop :=
  ∀ x ∈ C ∩ A ⁻¹' D, (0 : EReal) ≤ f x

/-- Definitional unfolding of `FarkasPrimal`. -/
theorem farkasPrimal_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    FarkasPrimal A C D f = (∀ x ∈ C ∩ A ⁻¹' D, (0 : EReal) ≤ f x) := by rfl

@[simp, grind =]
theorem farkasPrimal_iff {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} :
    FarkasPrimal A C D f ↔ ∀ x ∈ C ∩ A ⁻¹' D, (0 : EReal) ≤ f x := by rfl

/-- The dual Farkas certificate $(\mathcal{B})$: there exist $u' \in \mathrm{dom}\,f^\star$,
$v' \in \beta(C)$, and $\lambda \in \beta(D)$ satisfying
$f^\star(u') + \sigma_C(v') + \sigma_D(\lambda) \le 0$ and $u' + v' = -\mathbb{A}^\#\lambda$. -/
def FarkasDual (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) : Prop :=
  ∃ u' ∈ effectiveDomain (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f),
  ∃ v' ∈ barrierCone (TauCeti.weakDualPairing ℝ X).flip C,
  ∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
    fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' +
      supportFun (TauCeti.weakDualPairing ℝ X).flip C v' +
      supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤ 0 ∧
    u' + v' = -A.weakDualMap y'

/-- Definitional unfolding of `FarkasDual`. -/
theorem farkasDual_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    FarkasDual A C D f =
      (∃ u' ∈ effectiveDomain (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f),
       ∃ v' ∈ barrierCone (TauCeti.weakDualPairing ℝ X).flip C,
       ∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
         fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' +
           supportFun (TauCeti.weakDualPairing ℝ X).flip C v' +
           supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤ 0 ∧
         u' + v' = -A.weakDualMap y') := by rfl

/-- The reduced dual Farkas certificate $(\mathcal{B}_0)$: there exists $\lambda \in \beta(D)$
such that $\sigma_D(\lambda) \le f(x) + \langle \lambda, \mathbb{A}x \rangle$ for all $x \in C$. -/
def FarkasSimpleDual (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) : Prop :=
  ∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
    ∀ x ∈ C,
      supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤ f x + ((y' (A x) : ℝ) : EReal)

/-- Definitional unfolding of `FarkasSimpleDual`. -/
theorem farkasSimpleDual_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    FarkasSimpleDual A C D f =
      (∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
        ∀ x ∈ C,
          supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤
            f x + ((y' (A x) : ℝ) : EReal)) := by rfl

/-- The primal lifting map $H : X \times Y \times \mathrm{dom}\,f \to X \times Y \times \mathbb{R}$
sending $(x, y, v)$ to $(x - v, \mathbb{A}x - y, f(v))$. -/
noncomputable def primalMapH (A : X →L[ℝ] Y) (f : X → EReal)
    (p : X × Y × effectiveDomain f) : X × Y × ℝ :=
  (p.1 - (p.2.2 : X), A p.1 - p.2.1, (f (p.2.2 : X)).toReal)

/-- Definitional unfolding of `primalMapH`. -/
theorem primalMapH_def (A : X →L[ℝ] Y) (f : X → EReal) (p : X × Y × effectiveDomain f) :
    primalMapH A f p = (p.1 - (p.2.2 : X), A p.1 - p.2.1, (f (p.2.2 : X)).toReal) := by rfl

@[simp, grind =]
theorem primalMapH_apply (A : X →L[ℝ] Y) (f : X → EReal)
    (x : X) (y : Y) (v : effectiveDomain f) :
    primalMapH A f (x, y, v) = (x - (v : X), A x - y, (f (v : X)).toReal) := by rfl

/-- The primal set $\mathcal{F} \subseteq X \times Y \times \mathbb{R}$ given by
$\bigcup_{x \in C} \{(x, \mathbb{A}x, 0)\} + \bigcup_{v \in \mathrm{dom}\,f} \{(-v, 0_Y, f(v))\}
+ \{0_X\} \times (-D) \times \mathbb{R}_+$ (guarding finite values via `f v = (r : EReal)`). -/
def primalSetF (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    Set (X × Y × ℝ) :=
  {p | ∃ x ∈ C, ∃ d ∈ D, ∃ v : X, ∃ r : ℝ, ∃ η : ℝ,
    f v = (r : EReal) ∧ 0 ≤ η ∧ p = (x - v, A x - d, r + η)}

/-- Definitional unfolding of `primalSetF`. -/
theorem primalSetF_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    primalSetF A C D f =
      {p | ∃ x ∈ C, ∃ d ∈ D, ∃ v : X, ∃ r : ℝ, ∃ η : ℝ,
        f v = (r : EReal) ∧ 0 ≤ η ∧ p = (x - v, A x - d, r + η)} := by rfl

/-- For a function avoiding $-\infty$, membership in `primalSetF` coincides with the image of
`primalMapH` plus $\{0_X\} \times \{0_Y\} \times \mathbb{R}_+$. -/
theorem mem_primalSetF_iff_of_ne_bot {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_bot : ∀ v, f v ≠ ⊥) {p : X × Y × ℝ} :
    p ∈ primalSetF A C D f ↔
      ∃ x ∈ C, ∃ d ∈ D, ∃ v ∈ effectiveDomain f, ∃ η : ℝ,
        0 ≤ η ∧ p = (x - v, A x - d, (f v).toReal + η) := by
  rw [primalSetF_def]
  constructor
  · rintro ⟨x, hx, d, hd, v, r, η, hfv, hη, rfl⟩
    refine ⟨x, hx, d, hd, v, ?_, η, hη, ?_⟩
    · rw [mem_effectiveDomain_iff, hfv]
      exact EReal.coe_ne_top r
    · simp [hfv]
  · rintro ⟨x, hx, d, hd, v, hv, η, hη, rfl⟩
    rw [mem_effectiveDomain_iff] at hv
    exact ⟨x, hx, d, hd, v, (f v).toReal, η, (EReal.coe_toReal hv (hf_bot v)).symm, hη, rfl⟩

/-- The full perturbation function $F : X \times (X \times Y) \to \overline{\mathbb{R}}$, equal to
$f(x - u)$ when $x \in C$ and $\mathbb{A}x \in y + D$ and $+\infty$ otherwise. -/
noncomputable def perturbationF (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x : X) (uy : X × Y) : EReal := by
  classical
  exact if x ∈ C ∧ A x - uy.2 ∈ D then f (x - uy.1) else ⊤

/-- Definitional unfolding of `perturbationF`. -/
theorem perturbationF_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x : X) (uy : X × Y) :
    perturbationF A C D f x uy =
      (by classical exact if x ∈ C ∧ A x - uy.2 ∈ D then f (x - uy.1) else ⊤) := by rfl

@[simp]
theorem perturbationF_of_mem {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    {x : X} {uy : X × Y} (hx : x ∈ C) (hd : A x - uy.2 ∈ D) :
    perturbationF A C D f x uy = f (x - uy.1) := by
  rw [perturbationF_def]
  simp [hx, hd]

@[simp]
theorem perturbationF_zero_right (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x : X) :
    perturbationF A C D f x (0, 0) =
      (by classical exact if x ∈ C ∩ A ⁻¹' D then f x else ⊤) := by
  classical
  rw [perturbationF_def]
  by_cases hx : x ∈ C <;> by_cases hd : A x ∈ D <;> simp [hx, hd]

/-- The reduced perturbation function $F_0 : X \times Y \to \overline{\mathbb{R}}$, equal to $f(x)$
when $x \in C$ and $\mathbb{A}x \in y + D$ and $+\infty$ otherwise. -/
noncomputable def perturbationF0 (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x : X) (y : Y) : EReal := by
  classical
  exact if x ∈ C ∧ A x - y ∈ D then f x else ⊤

/-- Definitional unfolding of `perturbationF0`. -/
theorem perturbationF0_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x : X) (y : Y) :
    perturbationF0 A C D f x y =
      (by classical exact if x ∈ C ∧ A x - y ∈ D then f x else ⊤) := by rfl

@[simp]
theorem perturbationF0_zero_right (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x : X) :
    perturbationF0 A C D f x 0 =
      (by classical exact if x ∈ C ∩ A ⁻¹' D then f x else ⊤) := by
  classical
  rw [perturbationF0_def]
  by_cases hx : x ∈ C <;> by_cases hd : A x ∈ D <;> simp [hx, hd]

/-- The reduced primal set $\mathcal{F}_0 := \bigcup_{x \in C \cap \mathrm{dom}\,f}
\{(\mathbb{A}x, f(x))\} + (-D) \times \mathbb{R}_+ \subseteq Y \times \mathbb{R}$. -/
def primalSetF0 (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    Set (Y × ℝ) :=
  {p | ∃ x ∈ C, ∃ d ∈ D, ∃ r : ℝ, ∃ η : ℝ,
    f x = (r : EReal) ∧ 0 ≤ η ∧ p = (A x - d, r + η)}

/-- Definitional unfolding of `primalSetF0`. -/
theorem primalSetF0_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    primalSetF0 A C D f =
      {p | ∃ x ∈ C, ∃ d ∈ D, ∃ r : ℝ, ∃ η : ℝ,
        f x = (r : EReal) ∧ 0 ≤ η ∧ p = (A x - d, r + η)} := by rfl

/-- Characterization of `primalSetF0` via `effectiveDomain f` when $f$ avoids $-\infty$. -/
theorem mem_primalSetF0_iff_of_ne_bot {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) {p : Y × ℝ} :
    p ∈ primalSetF0 A C D f ↔
      ∃ x ∈ C ∩ effectiveDomain f, ∃ d ∈ D, ∃ η : ℝ,
        0 ≤ η ∧ p = (A x - d, (f x).toReal + η) := by
  rw [primalSetF0_def]
  constructor
  · rintro ⟨x, hx, d, hd, r, η, hfx, hη, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, d, hd, η, hη, ?_⟩
    · rw [mem_effectiveDomain_iff, hfx]
      exact EReal.coe_ne_top r
    · simp [hfx]
  · rintro ⟨x, ⟨hxC, hxdom⟩, d, hd, η, hη, rfl⟩
    rw [mem_effectiveDomain_iff] at hxdom
    exact ⟨x, hxC, d, hd, (f x).toReal, η, (EReal.coe_toReal hxdom (hf_bot x)).symm, hη, rfl⟩

/-- The dual constraint set $\Lambda := \{(\mathbb{A}^\#\lambda, \sigma_D(\lambda)) \mid
\lambda \in \beta(D)\} \subseteq \mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$. -/
def dualSetLambda (A : X →L[ℝ] Y) (D : Set Y) : Set (WeakDual ℝ X × ℝ) :=
  {p | ∃ y' : WeakDual ℝ Y, p.1 = A.weakDualMap y' ∧
    supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' = (p.2 : EReal)}

/-- Definitional unfolding of `dualSetLambda`. -/
theorem dualSetLambda_def (A : X →L[ℝ] Y) (D : Set Y) :
    dualSetLambda A D =
      {p | ∃ y' : WeakDual ℝ Y, p.1 = A.weakDualMap y' ∧
        supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' = (p.2 : EReal)} := by rfl

@[simp, grind =]
theorem mem_dualSetLambda_iff {A : X →L[ℝ] Y} {D : Set Y} {p : WeakDual ℝ X × ℝ} :
    p ∈ dualSetLambda A D ↔
      ∃ y' : WeakDual ℝ Y, p.1 = A.weakDualMap y' ∧
        supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' = (p.2 : EReal) := by rfl

/-- For nonempty $D$, `dualSetLambda A D` coincides with the image of `barrierCone D` under
$\lambda \mapsto (\mathbb{A}^\#\lambda, (\sigma_D(\lambda)).\mathrm{toReal})$. -/
theorem mem_dualSetLambda_iff_barrierCone {A : X →L[ℝ] Y} {D : Set Y} (hDne : D.Nonempty)
    {p : WeakDual ℝ X × ℝ} :
    p ∈ dualSetLambda A D ↔
      ∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
        p = (A.weakDualMap y',
          (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal) := by
  rw [mem_dualSetLambda_iff]
  constructor
  · rintro ⟨y', hp1, hp2⟩
    refine ⟨y', ?_, ?_⟩
    · rw [mem_barrierCone_iff, hp2]
      exact EReal.coe_ne_top p.2
    · ext
      · exact hp1
      · simp [hp2]
  · rintro ⟨y', hy', rfl⟩
    rw [mem_barrierCone_iff] at hy'
    exact ⟨y', rfl,
      (EReal.coe_toReal hy'
        (supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip hDne y')).symm⟩

/-- For nonempty $D$, the origin $(0, 0)$ belongs to `dualSetLambda A D`. -/
theorem zero_mem_dualSetLambda {A : X →L[ℝ] Y} {D : Set Y} (hDne : D.Nonempty) :
    ((0 : WeakDual ℝ X), (0 : ℝ)) ∈ dualSetLambda A D := by
  rw [mem_dualSetLambda_iff]
  exact ⟨0, by simp, supportFun_zero_right (TauCeti.weakDualPairing ℝ Y).flip hDne⟩

/-- The characteristic dual set $K := \Lambda + \mathrm{epi}\,\sigma_C \subseteq
\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ associated with the constraint system
$x \in C,\, \mathbb{A}x \in D$. -/
noncomputable def dualConeK (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) : Set (WeakDual ℝ X × ℝ) :=
  dualSetLambda A D + epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C)

/-- Definitional unfolding of `dualConeK`. -/
theorem dualConeK_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    dualConeK A C D =
      dualSetLambda A D + epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) := by rfl

/-- Symmetric Minkowski-sum expression for `dualConeK`. -/
theorem dualConeK_eq_epigraph_add_dualSetLambda (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) :
    dualConeK A C D =
      epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) + dualSetLambda A D := by
  rw [dualConeK_def, add_comm]

/-- For nonempty $C$ and $D$, the origin $(0, 0)$ belongs to `dualConeK A C D`. -/
theorem zero_mem_dualConeK {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    ((0 : WeakDual ℝ X), (0 : ℝ)) ∈ dualConeK A C D := by
  have h0C : ((0 : WeakDual ℝ X), (0 : ℝ)) ∈
      epigraph (supportFun (TauCeti.weakDualPairing ℝ X).flip C) := by
    rw [mem_epigraph_iff, supportFun_zero_right (TauCeti.weakDualPairing ℝ X).flip hCne]
    exact le_rfl
  rw [dualConeK_def]
  simpa using Set.add_mem_add (zero_mem_dualSetLambda hDne) h0C

/-- The graph $\mathrm{gph}\,f^\star := \{(x', r) \in \mathrm{WeakDual}\,\mathbb{R}\,X \times
\mathbb{R} \mid f^\star(x') = r\}$ of the Legendre–Fenchel conjugate of $f$. -/
def conjugateGraph (f : X → EReal) : Set (WeakDual ℝ X × ℝ) :=
  {p | fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f p.1 = (p.2 : EReal)}

/-- Definitional unfolding of `conjugateGraph`. -/
theorem conjugateGraph_def (f : X → EReal) :
    conjugateGraph f =
      {p | fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f p.1 = (p.2 : EReal)} := by rfl

@[simp, grind =]
theorem mem_conjugateGraph_iff {f : X → EReal} {p : WeakDual ℝ X × ℝ} :
    p ∈ conjugateGraph f ↔
      fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f p.1 = (p.2 : EReal) := by rfl

end FarkasDefs

end Papers.arxiv_2503_04226
