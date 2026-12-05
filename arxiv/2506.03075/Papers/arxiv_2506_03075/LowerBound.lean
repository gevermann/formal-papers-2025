module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chornomaz, Yonatan Koren, Shay
   Moran, Tom Waknine, "Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role
   of Randomness", arXiv:2506.03075 (v1), https://arxiv.org/abs/2506.03075. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03075.Preliminaries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Oblivious Adversaries, $d$-Coin Distributions, and 1D Lower Bound

Oblivious adversarial loss, its reduction to instance-targeted adversarial loss via coupling and
multiplicative Chernoff bounds, the $d$-coin hypercube representation on shattered sets, and the
one-dimensional universal hard bias distribution for agnostic learning under targeted poisoning,
proved under standard Lean axioms:
- Discrete couplings `IsPMFCoupling`, coupling disagreement `couplingDisagree`, coupling-based
  total variation distance `pmfDist` ($\mathtt{d}(\mathcal{D}_1, \mathcal{D}_2)$), distributional
  balls `pmfBall` ($B_\eta(\mathcal{D})$), $\eta$-oblivious adversarial loss `oblAdvLoss`
  ($L_{\mathcal{D}, \eta}^{\mathtt{obl}}(\mathcal{A}, n)$), and $\eta$-oblivious excess error
  `oblExcessError`.
- Comparison inequality `oblAdvLoss_le_advLoss_two_mul_add_exp`:
  $L_{\mathcal{D}, \eta}^{\mathtt{obl}}(\mathcal{A}, n) \le L_{\mathcal{D}, 2\eta}(\mathcal{A}, n)
  + e^{-n\eta / 3}$ for $\eta \in (0, 1)$ and $n > 0$.
- Bias interval $I = [-1/2, 1/2]$ (`BiasInterval`), bias hypercube $I^d$ (`BiasCube`), normalized
  $\ell_1$ distance `biasCubeDist`, $d$-coin product distributions `coinPMF` ($\mathcal{D}_u$),
  learner bias representation `learnerBiasMap` ($F(\mathcal{A}, n)$), functional oblivious excess
  `funcOblExcess`, poisoning schemes `PoisoningScheme`, and `schemeOblExcess`.
- One-dimensional functional lower bound `exists_oneDim_poisoningScheme_expected_excess_ge`
  ($\mathbb{E}_{u \sim \mathcal{U}}[\mathtt{excess}_{u, \xi}^{\mathtt{obl}}(F)] \ge
  \sqrt{\eta}/16$).

## Main declarations

- `Papers.arxiv-2506.03075.IsPMFCoupling`, `Papers.arxiv-2506.03075.couplingDisagree`,
  `Papers.arxiv-2506.03075.pmfDist`, `Papers.arxiv-2506.03075.pmfBall`,
  `Papers.arxiv-2506.03075.oblAdvLoss`, `Papers.arxiv-2506.03075.oblExcessError`:
  couplings, total variation distance, and $\eta$-oblivious adversarial loss and excess error.
- `Papers.arxiv-2506.03075.oblAdvLoss_le_advLoss_two_mul_add_exp`,
  `Papers.arxiv-2506.03075.oblExcessError_le_excessError_two_mul_add_exp`:
  reduction from oblivious adversarial loss to sample-corrupting adversarial loss.
- `Papers.arxiv-2506.03075.BiasInterval`, `Papers.arxiv-2506.03075.BiasCube`,
  `Papers.arxiv-2506.03075.biasCubeDist`, `Papers.arxiv-2506.03075.coinPMF`,
  `Papers.arxiv-2506.03075.learnerBiasMap`, `Papers.arxiv-2506.03075.funcOblLoss`,
  `Papers.arxiv-2506.03075.funcOblExcess`, `Papers.arxiv-2506.03075.PoisoningScheme`,
  `Papers.arxiv-2506.03075.HasPoisoningBudget`, `Papers.arxiv-2506.03075.schemeOblLoss`,
  `Papers.arxiv-2506.03075.schemeOblExcess`,
  `Papers.arxiv-2506.03075.funcOblExcess_learnerBiasMap_le_oblExcessError`:
  $d$-coin distributions, functional oblivious excess, and poisoning schemes.
- `Papers.arxiv-2506.03075.oneDimSchemeOblLoss`,
  `Papers.arxiv-2506.03075.oneDimSchemeOblExcess`,
  `Papers.arxiv-2506.03075.exists_oneDim_poisoningScheme_expected_excess_ge`:
  one-dimensional functional oblivious lower bound.

## Source correspondence

Corresponds to `arXiv-version.tex` (`arXiv:2506.03075v1`)
Section 5.1.2 (lines 1163–1389):
- Definition 10 (lines 1178–1183): `oblAdvLoss`, `oblExcessError`.
- Proposition 11 (`\label{Prop:Equiv-setup}`, lines 1186–1237):
  `oblAdvLoss_le_advLoss_two_mul_add_exp`, `oblExcessError_le_excessError_two_mul_add_exp`.
- Equation `\eqref{eq-excess}` (lines 1249–1305): `coinPMF`, `learnerBiasMap`, `funcOblExcess`,
  `schemeOblExcess`, `funcOblExcess_learnerBiasMap_le_oblExcessError`.
- Lemma 12 (`\label{Lem:1dim-Uni}`, `\eqref{eq-exc-1}`, `\eqref{eq-exc-2}`, lines 1306–1389):
  `exists_oneDim_poisoningScheme_expected_excess_ge`.

## Formalization Notes

In `\eqref{eq-excess}` (lines 1278–1295 of `arXiv:2506.03075v1`), restricting the distributional
ball $B_\eta(\mathcal{D}_u)$ to uniform-marginal $d$-coin distributions $\{\mathcal{D}_{u'} :
u' \in B_\eta(u)\}$ yields the one-sided lower bound
$\mathtt{excess}_{u, \eta}^{\mathtt{obl}}(F(\mathcal{A}, n)) \le
\mathtt{excess}_{\mathcal{H}, \mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n)$
(`funcOblExcess_learnerBiasMap_le_oblExcessError`, which is the direction used in
`\label{Lem:Lower}`) rather than equality in general; see `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2506_03075

/-! ### 1. Couplings, Total Variation Distance, and $\eta$-Oblivious Adversarial Loss -/

/-- A discrete distribution `D₁₂ : PMF (Z × Z)` is a coupling of `D₁ : PMF Z` and `D₂ : PMF Z` if
its first and second marginals equal `D₁` and `D₂` respectively. -/
def IsPMFCoupling {Z : Type*} (D₁ D₂ : PMF Z) (D₁₂ : PMF (Z × Z)) : Prop :=
  D₁₂.map Prod.fst = D₁ ∧ D₁₂.map Prod.snd = D₂

/-- Definitional expansion of `IsPMFCoupling`. -/
lemma isPMFCoupling_def {Z : Type*} (D₁ D₂ : PMF Z) (D₁₂ : PMF (Z × Z)) :
    IsPMFCoupling D₁ D₂ D₁₂ = (D₁₂.map Prod.fst = D₁ ∧ D₁₂.map Prod.snd = D₂) := rfl

/-- The diagonal pushforward `D.map (fun z ↦ (z, z))` is a coupling of `D` with itself. -/
theorem isPMFCoupling_self {Z : Type*} (D : PMF Z) :
    IsPMFCoupling D D (D.map (fun z ↦ (z, z))) := by
  refine ⟨?_, ?_⟩ <;> rw [PMF.map_comp] <;> exact PMF.map_id D

/-- The independent product `D₁.bind (fun z₁ ↦ D₂.map (Prod.mk z₁))` is a coupling of `D₁` and
`D₂`. -/
theorem isPMFCoupling_indep {Z : Type*} (D₁ D₂ : PMF Z) :
    IsPMFCoupling D₁ D₂ (D₁.bind (fun z₁ ↦ D₂.map (Prod.mk z₁))) := by
  refine ⟨?_, ?_⟩
  · rw [PMF.map_bind]
    have h1 : ∀ z₁ : Z, (D₂.map (Prod.mk z₁)).map Prod.fst = PMF.pure z₁ := fun z₁ ↦ by
      rw [PMF.map_comp]; exact PMF.map_const D₂ z₁
    simp_rw [h1, PMF.bind_pure]
  · rw [PMF.map_bind]
    have h2 : ∀ z₁ : Z, (D₂.map (Prod.mk z₁)).map Prod.snd = D₂ := fun z₁ ↦ by
      rw [PMF.map_comp]; exact PMF.map_id D₂
    simp_rw [h2, PMF.bind_const]

/-- The set of couplings of `D₁` and `D₂` is always nonempty. -/
theorem couplings_nonempty {Z : Type*} (D₁ D₂ : PMF Z) :
    {D₁₂ : PMF (Z × Z) | IsPMFCoupling D₁ D₂ D₁₂}.Nonempty :=
  ⟨D₁.bind (fun z₁ ↦ D₂.map (Prod.mk z₁)), isPMFCoupling_indep D₁ D₂⟩

/-- Swapping coordinates in a coupling of `D₁` and `D₂` yields a coupling of `D₂` and `D₁`. -/
theorem IsPMFCoupling.symm {Z : Type*} {D₁ D₂ : PMF Z} {D₁₂ : PMF (Z × Z)}
    (h : IsPMFCoupling D₁ D₂ D₁₂) : IsPMFCoupling D₂ D₁ (D₁₂.map Prod.swap) := by
  refine ⟨by rw [PMF.map_comp]; exact h.2, by rw [PMF.map_comp]; exact h.1⟩

/-- Disagreement probability $\Pr_{(z_1, z_2) \sim D_{12}}[z_1 \ne z_2]$ under a joint distribution
`D₁₂ : PMF (Z × Z)`. -/
def couplingDisagree {Z : Type*} (D₁₂ : PMF (Z × Z)) : ℝ :=
  let _ := Classical.propDecidable
  pmfExpect D₁₂ (fun p ↦ if ¬(p.1 = p.2) then 1 else 0)

/-- Definitional expansion of `couplingDisagree`. -/
lemma couplingDisagree_def {Z : Type*} (D₁₂ : PMF (Z × Z)) :
    let _ := Classical.propDecidable
    couplingDisagree D₁₂ = pmfExpect D₁₂ (fun p ↦ if ¬(p.1 = p.2) then 1 else 0) := rfl

/-- Non-negativity of `couplingDisagree`. -/
theorem couplingDisagree_nonneg {Z : Type*} (D₁₂ : PMF (Z × Z)) : 0 ≤ couplingDisagree D₁₂ := by
  let _ := Classical.propDecidable
  exact pmfExpect_nonneg fun _ ↦ by split_ifs <;> norm_num

/-- Upper bound `couplingDisagree D₁₂ ≤ 1`. -/
theorem couplingDisagree_le_one {Z : Type*} (D₁₂ : PMF (Z × Z)) : couplingDisagree D₁₂ ≤ 1 := by
  let _ := Classical.propDecidable
  exact pmfExpect_le_of_le_const
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)

/-- The diagonal coupling `D.map (fun z ↦ (z, z))` has zero disagreement. -/
@[simp] theorem couplingDisagree_self {Z : Type*} (D : PMF Z) :
    couplingDisagree (D.map (fun z ↦ (z, z))) = 0 := by
  let _ := Classical.propDecidable
  rw [couplingDisagree_def, pmfExpect_map D (fun z ↦ (z, z)) zero_le_one
    (fun _ ↦ by split_ifs <;> norm_num)]
  have hzero : ((fun p : Z × Z ↦ if ¬(p.1 = p.2) then (1 : ℝ) else 0) ∘ fun z ↦ (z, z)) =
      fun _ ↦ 0 := by ext z; simp
  rw [hzero, pmfExpect_const]

/-- Swapping coordinates preserves `couplingDisagree`. -/
theorem couplingDisagree_swap {Z : Type*} (D₁₂ : PMF (Z × Z)) :
    couplingDisagree (D₁₂.map Prod.swap) = couplingDisagree D₁₂ := by
  let _ := Classical.propDecidable
  rw [couplingDisagree_def, pmfExpect_map D₁₂ Prod.swap zero_le_one
    (fun _ ↦ by split_ifs <;> norm_num), couplingDisagree_def]
  congr 1; ext p; simp [eq_comm]

/-- Coupling-based total variation distance
$\mathtt{d}(\mathcal{D}_1, \mathcal{D}_2) :=
\inf_{D_{12}} \Pr_{(z_1, z_2) \sim D_{12}}[z_1 \ne z_2]$
over all couplings $D_{12}$ of $\mathcal{D}_1$ and $\mathcal{D}_2$. -/
def pmfDist {Z : Type*} (D₁ D₂ : PMF Z) : ℝ :=
  sInf (couplingDisagree '' {D₁₂ | IsPMFCoupling D₁ D₂ D₁₂})

/-- Definitional expansion of `pmfDist`. -/
lemma pmfDist_def {Z : Type*} (D₁ D₂ : PMF Z) :
    pmfDist D₁ D₂ = sInf (couplingDisagree '' {D₁₂ | IsPMFCoupling D₁ D₂ D₁₂}) := rfl

/-- Any coupling `D₁₂` of `D₁` and `D₂` gives `pmfDist D₁ D₂ ≤ couplingDisagree D₁₂`. -/
theorem pmfDist_le_of_isPMFCoupling {Z : Type*} {D₁ D₂ : PMF Z} {D₁₂ : PMF (Z × Z)}
    (h : IsPMFCoupling D₁ D₂ D₁₂) : pmfDist D₁ D₂ ≤ couplingDisagree D₁₂ :=
  csInf_le ⟨0, by rintro _ ⟨C, _, rfl⟩; exact couplingDisagree_nonneg C⟩ ⟨D₁₂, h, rfl⟩

/-- Non-negativity of `pmfDist`. -/
theorem pmfDist_nonneg {Z : Type*} (D₁ D₂ : PMF Z) : 0 ≤ pmfDist D₁ D₂ := by
  rw [pmfDist_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨C, _, rfl⟩
  exact couplingDisagree_nonneg C

/-- Upper bound `pmfDist D₁ D₂ ≤ 1`. -/
theorem pmfDist_le_one {Z : Type*} (D₁ D₂ : PMF Z) : pmfDist D₁ D₂ ≤ 1 :=
  (pmfDist_le_of_isPMFCoupling (isPMFCoupling_indep D₁ D₂)).trans (couplingDisagree_le_one _)

/-- The distance from any distribution `D` to itself is $0$. -/
@[simp] theorem pmfDist_self {Z : Type*} (D : PMF Z) : pmfDist D D = 0 :=
  le_antisymm
    ((pmfDist_le_of_isPMFCoupling (isPMFCoupling_self D)).trans_eq (couplingDisagree_self D))
    (pmfDist_nonneg D D)

/-- Symmetry of `pmfDist`. -/
theorem pmfDist_comm {Z : Type*} (D₁ D₂ : PMF Z) : pmfDist D₁ D₂ = pmfDist D₂ D₁ := by
  have haux : ∀ A B : PMF Z, pmfDist A B ≤ pmfDist B A := fun A B ↦ by
    refine le_csInf ((couplings_nonempty B A).image _) ?_
    rintro _ ⟨D₂₁, hD₂₁, rfl⟩
    exact (pmfDist_le_of_isPMFCoupling hD₂₁.symm).trans_eq (couplingDisagree_swap D₂₁)
  exact le_antisymm (haux D₁ D₂) (haux D₂ D₁)

/-- Closed $\eta$-ball of distributions
$B_\eta(\mathcal{D}) := \{\mathcal{D}' : \mathtt{d}(\mathcal{D}, \mathcal{D}') \le \eta\}$. -/
def pmfBall {Z : Type*} (η : ℝ) (D : PMF Z) : Set (PMF Z) := {D' | pmfDist D D' ≤ η}

/-- Definitional expansion of `pmfBall`. -/
lemma pmfBall_def {Z : Type*} (η : ℝ) (D : PMF Z) : pmfBall η D = {D' | pmfDist D D' ≤ η} := rfl

/-- Membership characterization for `pmfBall`. -/
@[simp, grind =] theorem mem_pmfBall_iff {Z : Type*} {η : ℝ} {D D' : PMF Z} :
    D' ∈ pmfBall η D ↔ pmfDist D D' ≤ η := Iff.rfl

/-- The center distribution `D` belongs to `pmfBall η D` whenever $\eta \ge 0$. -/
theorem self_mem_pmfBall {Z : Type*} {η : ℝ} (hη : 0 ≤ η) (D : PMF Z) :
    D ∈ pmfBall η D := by simpa using hη

/-- `pmfBall η D` is nonempty whenever $\eta \ge 0$. -/
theorem pmfBall_nonempty {Z : Type*} {η : ℝ} (hη : 0 ≤ η) (D : PMF Z) :
    (pmfBall η D).Nonempty := ⟨D, self_mem_pmfBall hη D⟩

/-- Monotonicity of `pmfBall` in the radius $\eta$. -/
theorem pmfBall_mono {Z : Type*} {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) (D : PMF Z) :
    pmfBall η₁ D ⊆ pmfBall η₂ D := fun _ hD' ↦ hD'.trans h

/-- $\eta$-oblivious adversarial loss
$L_{\mathcal{D}, \eta}^{\mathtt{obl}}(\mathcal{A}, n) :=
\mathbb{E}_{(x, y) \sim \mathcal{D}}\big[\sup_{\mathcal{D}' \in B_\eta(\mathcal{D})}
\mathbb{E}_{S' \sim (\mathcal{D}')^n} \mathbb{E}_r |\mathcal{A}_r(S')(x) - y|\big]$. -/
def oblAdvLoss {X : Type*} (D : PMF (X × Bool)) (η : ℝ) (A : RandomizedLearner X) (n : ℕ) : ℝ :=
  pmfExpect D (fun z ↦ sSup ((fun D' : PMF (X × Bool) ↦
    pmfExpect (samplePMF D' n) (fun S' ↦
      seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2))) '' pmfBall η D))

/-- Definitional expansion of `oblAdvLoss`. -/
lemma oblAdvLoss_def {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) :
    oblAdvLoss D η A n = pmfExpect D (fun z ↦ sSup ((fun D' : PMF (X × Bool) ↦
      pmfExpect (samplePMF D' n) (fun S' ↦
        seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2))) '' pmfBall η D)) := rfl

private lemma sSup_pmfBall_nonneg {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) (z : X × Bool) :
    0 ≤ sSup ((fun D' : PMF (X × Bool) ↦ pmfExpect (samplePMF D' n) (fun S' ↦
      seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2))) '' pmfBall η D) := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨D', _, rfl⟩
  exact pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _

private lemma sSup_pmfBall_le_one {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) (z : X × Bool) :
    sSup ((fun D' : PMF (X × Bool) ↦ pmfExpect (samplePMF D' n) (fun S' ↦
      seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2))) '' pmfBall η D) ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one; rintro _ ⟨D', _, rfl⟩
  exact pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _)
    (fun _ ↦ seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _)

/-- Non-negativity of `oblAdvLoss`. -/
theorem oblAdvLoss_nonneg {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : 0 ≤ oblAdvLoss D η A n :=
  pmfExpect_nonneg (sSup_pmfBall_nonneg D η A n)

/-- Upper bound `oblAdvLoss D η A n ≤ 1`. -/
theorem oblAdvLoss_le_one {X : Type*} (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : oblAdvLoss D η A n ≤ 1 :=
  pmfExpect_le_of_le_const (sSup_pmfBall_nonneg D η A n) (sSup_pmfBall_le_one D η A n)

/-- $\eta$-oblivious excess error
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}^{\mathtt{obl}}(\mathcal{A}, n) :=
L_{\mathcal{D}, \eta}^{\mathtt{obl}}(\mathcal{A}, n) -
\inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h)$. -/
def oblExcessError {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) : ℝ := oblAdvLoss D η A n - optLoss H D

/-- Definitional expansion of `oblExcessError`. -/
lemma oblExcessError_def {X : Type*} (H : Set (X → Bool)) (D : PMF (X × Bool)) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) :
    oblExcessError H D η A n = oblAdvLoss D η A n - optLoss H D := rfl

/-! ### 2. Oblivious vs. Regular Adversarial Loss via Multiplicative Chernoff Bound -/

/-- Coordinatewise pushforward of `samplePMF D n` along `g : α → β` yields
`samplePMF (D.map g) n`. -/
theorem samplePMF_map_pi {α β : Type*} (D : PMF α) (g : α → β) (n : ℕ) :
    (samplePMF D n).map (fun W i ↦ g (W i)) = samplePMF (D.map g) n := by
  induction n with
  | zero =>
    have hfun : (fun W : Fin 0 → α ↦ fun i : Fin 0 ↦ g (W i)) = fun _ ↦ Fin.elim0 := by
      ext _ i; exact Fin.elim0 i
    rw [hfun, samplePMF_zero]; exact PMF.map_const (samplePMF D 0) Fin.elim0
  | succ n ih =>
    rw [samplePMF_succ, samplePMF_succ, PMF.map_bind, PMF.bind_map]
    congr 1; ext a
    have hcomp : ((fun W : Fin (n + 1) → α ↦ fun i : Fin (n + 1) ↦ g (W i)) ∘ Fin.cons a) =
        Fin.cons (g a) ∘ (fun W' : Fin n → α ↦ fun i : Fin n ↦ g (W' i)) := by
      ext W' i; exact i.cases rfl (fun _ ↦ rfl)
    rw [PMF.map_comp, hcomp, ← PMF.map_comp, ih]; rfl

/-- Exact moment generating function of the total disagreement count under `samplePMF D₁₂ n`. -/
theorem pmfExpect_samplePMF_exp_sum_disagree {Z : Type*} (D₁₂ : PMF (Z × Z)) (t : ℝ) (n : ℕ) :
    let _ := Classical.propDecidable
    pmfExpect (samplePMF D₁₂ n)
      (fun W ↦ Real.exp (t * ∑ i : Fin n, if ¬((W i).1 = (W i).2) then (1 : ℝ) else 0)) =
      (1 + couplingDisagree D₁₂ * (Real.exp t - 1)) ^ n := by
  let _ := Classical.propDecidable
  let ind : Z × Z → ℝ := fun w ↦ if ¬(w.1 = w.2) then 1 else 0
  have h1 : pmfExpect D₁₂ (fun w ↦ Real.exp (t * ind w)) =
      1 + couplingDisagree D₁₂ * (Real.exp t - 1) := by
    have hpt : (fun w : Z × Z ↦ Real.exp (t * ind w)) =
        fun w : Z × Z ↦ 1 + ind w * (Real.exp t - 1) := by
      ext w; dsimp [ind]; split_ifs <;> simp
    have hC : 0 ≤ max (1 : ℝ) |Real.exp t - 1| := le_max_of_le_left zero_le_one
    rw [hpt, pmfExpect_add hC (fun _ ↦ by rw [abs_one]; exact le_max_left _ _)
      (fun w ↦ by dsimp [ind]; split_ifs <;> simp [hC]), pmfExpect_const, pmfExpect_mul_const]
    rfl
  induction n with
  | zero => simp [samplePMF_zero]
  | succ n ih =>
    let f_n : (Fin n → Z × Z) → ℝ := fun W ↦ Real.exp (t * ∑ i : Fin n, ind (W i))
    have hf_bdd : ∀ W : Fin n → Z × Z, |f_n W| ≤ Real.exp (|t| * (n : ℝ)) := fun W ↦ by
      dsimp [f_n]; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hsum : |∑ i : Fin n, ind (W i)| ≤ (n : ℝ) := by
        calc |∑ i : Fin n, ind (W i)|
          _ ≤ ∑ i : Fin n, |ind (W i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              dsimp [ind]; split_ifs <;> norm_num
          _ = (n : ℝ) := by simp
      calc t * ∑ i : Fin n, ind (W i)
        _ ≤ |t * ∑ i : Fin n, ind (W i)| := le_abs_self _
        _ = |t| * |∑ i : Fin n, ind (W i)| := abs_mul _ _
        _ ≤ |t| * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (abs_nonneg t)
    let f_succ : (Fin (n + 1) → Z × Z) → ℝ :=
      fun W ↦ Real.exp (t * ∑ i : Fin (n + 1), ind (W i))
    have hf_succ_bdd : ∀ W : Fin (n + 1) → Z × Z,
        |f_succ W| ≤ Real.exp |t| * Real.exp (|t| * (n : ℝ)) := fun W ↦ by
      dsimp [f_succ]; rw [Fin.sum_univ_succ, mul_add, Real.exp_add, abs_mul]
      refine mul_le_mul ?_ (hf_bdd (Fin.tail W)) (abs_nonneg _) (by positivity)
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      dsimp [ind]; split_ifs <;> simp [le_abs_self]
    rw [samplePMF_succ]
    change pmfExpect (D₁₂.bind (fun w ↦ (samplePMF D₁₂ n).map (Fin.cons w))) f_succ = _
    rw [pmfExpect_bind D₁₂ _ (by positivity) hf_succ_bdd]
    have h_inner : ∀ w : Z × Z, pmfExpect ((samplePMF D₁₂ n).map (Fin.cons w)) f_succ =
        Real.exp (t * ind w) * pmfExpect (samplePMF D₁₂ n) f_n := fun w ↦ by
      refine (pmfExpect_map (samplePMF D₁₂ n) _ (by positivity) hf_succ_bdd).trans ?_
      have hfactor : (f_succ ∘ @Fin.cons n (fun _ ↦ Z × Z) w) =
          fun W' : Fin n → Z × Z ↦ Real.exp (t * ind w) * f_n W' := by
        ext W'; dsimp [Function.comp, f_succ, f_n]
        rw [Fin.sum_univ_succ, mul_add, Real.exp_add]; rfl
      rw [hfactor, pmfExpect_const_mul]
    simp_rw [h_inner, pmfExpect_mul_const, h1]; rw [ih, pow_succ']

/-- Exponential tail bound on the probability that coupled $n$-samples lie at normalized Hamming
distance exceeding $2\eta$. -/
theorem pmfExpect_samplePMF_not_hammingBall_le_exp {Z : Type*} (D₁₂ : PMF (Z × Z))
    (η : ℝ) {n : ℕ} (hn : 0 < n) :
    let _ := Classical.propDecidable
    pmfExpect (samplePMF D₁₂ n) (fun W ↦
      if ¬(normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) ≤ 2 * η) then (1 : ℝ) else 0) ≤
      Real.exp ((n : ℝ) * (couplingDisagree D₁₂ - 2 * Real.log 2 * η)) := by
  let _ := Classical.propDecidable
  let ind : Z × Z → ℝ := fun w ↦ if ¬(w.1 = w.2) then 1 else 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpt : ∀ W : Fin n → Z × Z,
      (if ¬(normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) ≤ 2 * η) then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * Real.log 2 * η * (n : ℝ))) *
          Real.exp (Real.log 2 * ∑ i : Fin n, ind (W i)) := fun W ↦ by
    by_cases hle : normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) ≤ 2 * η
    · simp only [hle, not_true_eq_false, ↓reduceIte]; positivity
    · simp only [hle, not_false_eq_true, ↓reduceIte]
      have hnot : 2 * η < normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) := lt_of_not_ge hle
      rw [normHammingDist_def] at hnot
      have hsum_eq : ((Finset.univ.filter fun i : Fin n ↦ ¬((W i).1 = (W i).2)).card : ℝ) =
          ∑ i : Fin n, ind (W i) := by dsimp [ind]; simp only [Finset.sum_boole]
      have hgt : 2 * η * (n : ℝ) < ∑ i : Fin n, ind (W i) := by
        have h1 : (n : ℝ) * (2 * η) < (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ind (W i)) := by
          rw [← hsum_eq]; exact mul_lt_mul_of_pos_left hnot hn_pos
        rw [mul_inv_cancel_left₀ hn_pos.ne'] at h1; linarith
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have h2 := mul_le_mul_of_nonneg_left hgt.le hlog2_pos.le; linarith
  have hmgf_bdd : ∀ W : Fin n → Z × Z,
      Real.exp (-(2 * Real.log 2 * η * (n : ℝ))) * Real.exp (Real.log 2 * ∑ i : Fin n, ind (W i)) ≤
        Real.exp (-(2 * Real.log 2 * η * (n : ℝ))) * Real.exp (Real.log 2 * (n : ℝ)) := fun W ↦ by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_left ?_ hlog2_pos.le
    calc ∑ i : Fin n, ind (W i)
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          dsimp [ind]; split_ifs <;> norm_num
      _ = (n : ℝ) := by simp
  calc pmfExpect (samplePMF D₁₂ n) (fun W ↦
      if ¬(normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) ≤ 2 * η) then (1 : ℝ) else 0)
    _ ≤ pmfExpect (samplePMF D₁₂ n) (fun W ↦ Real.exp (-(2 * Real.log 2 * η * (n : ℝ))) *
          Real.exp (Real.log 2 * ∑ i : Fin n, ind (W i))) :=
        pmfExpect_mono_of_nonneg_le (fun _ ↦ by split_ifs <;> norm_num) hmgf_bdd hpt
    _ = Real.exp (-(2 * Real.log 2 * η * (n : ℝ))) *
          (1 + couplingDisagree D₁₂ * (Real.exp (Real.log 2) - 1)) ^ n := by
        rw [pmfExpect_const_mul, pmfExpect_samplePMF_exp_sum_disagree]
    _ ≤ Real.exp (-(2 * Real.log 2 * η * (n : ℝ))) * (Real.exp (couplingDisagree D₁₂)) ^ n := by
        have hexp2 : 1 + couplingDisagree D₁₂ * (Real.exp (Real.log 2) - 1) =
            1 + couplingDisagree D₁₂ := by rw [Real.exp_log zero_lt_two]; ring
        rw [hexp2]; gcongr
        · linarith [couplingDisagree_nonneg D₁₂]
        · linarith [Real.add_one_le_exp (couplingDisagree D₁₂)]
    _ = Real.exp ((n : ℝ) * (couplingDisagree D₁₂ - 2 * Real.log 2 * η)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- Comparison between $\eta$-oblivious adversarial loss and $2\eta$-regular adversarial loss:
for any $\eta > 0$, $n > 0$, learner $\mathcal{A}$, and distribution $\mathcal{D}$,
$L_{\mathcal{D}, \eta}^{\mathtt{obl}}(\mathcal{A}, n) \le
L_{\mathcal{D}, 2\eta}(\mathcal{A}, n) + e^{-n\eta / 3}$. -/
theorem oblAdvLoss_le_advLoss_two_mul_add_exp {X : Type*} (D : PMF (X × Bool))
    {η : ℝ} (hη₀ : 0 < η) (A : RandomizedLearner X) {n : ℕ} (hn : 0 < n) :
    oblAdvLoss D η A n ≤ advLoss D (2 * η) A n + Real.exp (-(n : ℝ) * η / 3) := by
  let _ := Classical.propDecidable
  let L (z : X × Bool) (S' : Fin n → X × Bool) : ℝ :=
    seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2)
  have hL_nn : ∀ z S', 0 ≤ L z S' := fun _ _ ↦ seedExpect_nonneg _
  have hL_le : ∀ z S', L z S' ≤ 1 := fun _ _ ↦ seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _
  let supBall (z : X × Bool) (S : Fin n → X × Bool) : ℝ := sSup (L z '' hammingBall (2 * η) S)
  have hsup_nn : ∀ z S, 0 ≤ supBall z S := fun z S ↦ by
    refine Real.sSup_nonneg ?_; rintro _ ⟨S', _, rfl⟩; exact hL_nn z S'
  have hsup_le : ∀ z S, supBall z S ≤ 1 := fun z S ↦ by
    refine Real.sSup_le ?_ zero_le_one; rintro _ ⟨S', _, rfl⟩; exact hL_le z S'
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h_pt : ∀ z : X × Bool,
      sSup ((fun D' : PMF (X × Bool) ↦ pmfExpect (samplePMF D' n) (L z)) '' pmfBall η D) ≤
        pmfExpect (samplePMF D n) (supBall z) + Real.exp (-(n : ℝ) * η / 3) := fun z ↦ by
    refine csSup_le ((pmfBall_nonempty hη₀.le D).image _) ?_
    rintro _ ⟨D', hD', rfl⟩
    change pmfExpect (samplePMF D' n) (L z) ≤
      pmfExpect (samplePMF D n) (supBall z) + Real.exp (-(n : ℝ) * η / 3)
    rw [mem_pmfBall_iff] at hD'
    have hlt_thresh : pmfDist D D' < (2 * Real.log 2 - 1 / 3) * η :=
      lt_of_le_of_lt hD' (by nlinarith)
    obtain ⟨_, ⟨D₁₂, hD₁₂, rfl⟩, hdis_lt⟩ :=
      exists_lt_of_csInf_lt ((couplings_nonempty D D').image _) hlt_thresh
    have hproj₁ : (samplePMF D₁₂ n).map (fun W i ↦ (W i).1) = samplePMF D n := by
      rw [samplePMF_map_pi, hD₁₂.1]
    have hproj₂ : (samplePMF D₁₂ n).map (fun W i ↦ (W i).2) = samplePMF D' n := by
      rw [samplePMF_map_pi, hD₁₂.2]
    have hE₂ : pmfExpect (samplePMF D' n) (L z) =
        pmfExpect (samplePMF D₁₂ n) (fun W ↦ L z (fun i ↦ (W i).2)) := by
      rw [← hproj₂, pmfExpect_map (samplePMF D₁₂ n) (fun W i ↦ (W i).2) zero_le_one
        (fun S' ↦ by rw [abs_of_nonneg (hL_nn z S')]; exact hL_le z S')]; rfl
    have hE₁ : pmfExpect (samplePMF D n) (supBall z) =
        pmfExpect (samplePMF D₁₂ n) (fun W ↦ supBall z (fun i ↦ (W i).1)) := by
      rw [← hproj₁, pmfExpect_map (samplePMF D₁₂ n) (fun W i ↦ (W i).1) zero_le_one
        (fun S ↦ by rw [abs_of_nonneg (hsup_nn z S)]; exact hsup_le z S)]; rfl
    have hW_le : ∀ W : Fin n → (X × Bool) × (X × Bool), L z (fun i ↦ (W i).2) ≤
        supBall z (fun i ↦ (W i).1) +
          (if ¬(normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) ≤ 2 * η)
            then (1 : ℝ) else 0) := fun W ↦ by
      by_cases hle : normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) ≤ 2 * η
      · simp only [hle, not_true_eq_false, ↓reduceIte, add_zero]
        exact le_csSup ⟨1, by rintro _ ⟨S'', _, rfl⟩; exact hL_le z S''⟩
          ⟨fun i ↦ (W i).2, hle, rfl⟩
      · simp only [hle, not_false_eq_true, ↓reduceIte]
        linarith [hL_le z (fun i ↦ (W i).2), hsup_nn z (fun i ↦ (W i).1)]
    rw [hE₂, hE₁]
    calc pmfExpect (samplePMF D₁₂ n) (fun W ↦ L z (fun i ↦ (W i).2))
      _ ≤ pmfExpect (samplePMF D₁₂ n) (fun W ↦ supBall z (fun i ↦ (W i).1) +
            (if ¬(normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) ≤ 2 * η)
              then (1 : ℝ) else 0)) :=
          pmfExpect_mono_of_nonneg_le (C := 1 + 1) (fun W ↦ hL_nn z (fun i ↦ (W i).2))
            (fun W ↦ add_le_add (hsup_le z (fun i ↦ (W i).1)) (by split_ifs <;> norm_num)) hW_le
      _ = pmfExpect (samplePMF D₁₂ n) (fun W ↦ supBall z (fun i ↦ (W i).1)) +
            pmfExpect (samplePMF D₁₂ n) (fun W ↦
              if ¬(normHammingDist (fun i ↦ (W i).1) (fun i ↦ (W i).2) ≤ 2 * η)
                then (1 : ℝ) else 0) :=
          pmfExpect_add zero_le_one
            (fun W ↦ by
              rw [abs_of_nonneg (hsup_nn z (fun i ↦ (W i).1))]
              exact hsup_le z (fun i ↦ (W i).1))
            (fun _ ↦ by split_ifs <;> norm_num)
      _ ≤ pmfExpect (samplePMF D₁₂ n) (fun W ↦ supBall z (fun i ↦ (W i).1)) +
            Real.exp (-(n : ℝ) * η / 3) := by
          gcongr
          refine (pmfExpect_samplePMF_not_hammingBall_le_exp D₁₂ η hn).trans ?_
          rw [Real.exp_le_exp]; have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have hadv_comm : advLoss D (2 * η) A n =
      pmfExpect D (fun z ↦ pmfExpect (samplePMF D n) (supBall z)) :=
    pmfExpect_comm (samplePMF D n) D zero_le_one fun S z ↦ by
      rw [abs_of_nonneg (hsup_nn z S)]; exact hsup_le z S
  have hC : 0 ≤ max (1 : ℝ) (Real.exp (-(n : ℝ) * η / 3)) := le_max_of_le_left zero_le_one
  rw [oblAdvLoss_def, hadv_comm, ← pmfExpect_const D (Real.exp (-(n : ℝ) * η / 3)),
    ← pmfExpect_add hC
      (fun z ↦ by
        rw [abs_of_nonneg (pmfExpect_nonneg (hsup_nn z))]
        exact (pmfExpect_le_of_le_const (hsup_nn z) (hsup_le z)).trans (le_max_left _ _))
      (fun _ ↦ by rw [abs_of_pos (Real.exp_pos _)]; exact le_max_right _ _)]
  exact pmfExpect_mono_of_nonneg_le (sSup_pmfBall_nonneg D η A n)
    (fun z ↦ add_le_add (pmfExpect_le_of_le_const (hsup_nn z) (hsup_le z)) le_rfl) h_pt

/-- Excess-error comparison between $\eta$-oblivious excess error and $2\eta$-regular excess error:
for any $\eta > 0$, $n > 0$, learner $\mathcal{A}$, and distribution $\mathcal{D}$,
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}^{\mathtt{obl}}(\mathcal{A}, n) \le
\mathtt{excess}_{\mathcal{H}, \mathcal{D}, 2\eta}(\mathcal{A}, n) + e^{-n\eta / 3}$. -/
theorem oblExcessError_le_excessError_two_mul_add_exp {X : Type*} (H : Set (X → Bool))
    (D : PMF (X × Bool)) {η : ℝ} (hη₀ : 0 < η)
    (A : RandomizedLearner X) {n : ℕ} (hn : 0 < n) :
    oblExcessError H D η A n ≤ excessError H D (2 * η) A n + Real.exp (-(n : ℝ) * η / 3) := by
  have h := oblAdvLoss_le_advLoss_two_mul_add_exp D hη₀ A hn
  simp only [oblExcessError_def, excessError_def]; linarith

/-! ### 3. $d$-Coin Setup, Functional Oblivious Excess, and Poisoning Schemes -/

/-- Closed coin-bias interval $I := [-1/2, 1/2]$. -/
def BiasInterval : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)

/-- Definitional expansion of `BiasInterval`. -/
lemma biasInterval_def : BiasInterval = Set.Icc (-1 / 2 : ℝ) (1 / 2) := rfl

/-- Membership characterization for `BiasInterval`. -/
@[simp, grind =] theorem mem_biasInterval_iff {t : ℝ} :
    t ∈ BiasInterval ↔ -1 / 2 ≤ t ∧ t ≤ 1 / 2 := Iff.rfl

/-- Projection of a real number onto `BiasInterval` ($[-1/2, 1/2]$). -/
def clampBias (t : ℝ) : ℝ := max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) t)

/-- Definitional expansion of `clampBias`. -/
lemma clampBias_def (t : ℝ) : clampBias t = max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) t) := rfl

/-- `clampBias t` always lies in `BiasInterval`. -/
theorem clampBias_mem_biasInterval (t : ℝ) : clampBias t ∈ BiasInterval :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `clampBias` is the identity on `BiasInterval`. -/
@[simp] theorem clampBias_eq_self {t : ℝ} (ht : t ∈ BiasInterval) : clampBias t = t := by
  rw [clampBias_def, min_eq_right ht.2, max_eq_right ht.1]

/-- Absolute-value bound `|clampBias t| ≤ 1 / 2`. -/
theorem abs_clampBias_le (t : ℝ) : |clampBias t| ≤ 1 / 2 := by
  have h := clampBias_mem_biasInterval t; exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- $d$-dimensional coin-bias hypercube $I^d := \{u : \mathrm{Fin}\,d \to \mathbb{R} \mid
\forall i, u_i \in [-1/2, 1/2]\}$. -/
def BiasCube (d : ℕ) : Set (Fin d → ℝ) := {u | ∀ i : Fin d, u i ∈ BiasInterval}

/-- Definitional expansion of `BiasCube`. -/
lemma biasCube_def (d : ℕ) : BiasCube d = {u | ∀ i : Fin d, u i ∈ BiasInterval} := rfl

/-- Membership characterization for `BiasCube`. -/
@[simp, grind =] theorem mem_biasCube_iff {d : ℕ} {u : Fin d → ℝ} :
    u ∈ BiasCube d ↔ ∀ i : Fin d, u i ∈ BiasInterval := Iff.rfl

/-- Coordinatewise projection of a vector $u : \mathrm{Fin}\,d \to \mathbb{R}$ onto `BiasCube d`. -/
theorem clampBias_comp_mem_biasCube {d : ℕ} (u : Fin d → ℝ) :
    (fun i : Fin d ↦ clampBias (u i)) ∈ BiasCube d := fun i ↦ clampBias_mem_biasInterval (u i)

/-- Normalized $\ell_1$ distance $\mathtt{d}(u, u') := \frac{1}{d} \sum_{i=1}^d |u_i - u'_i|$ on
$\mathrm{Fin}\,d \to \mathbb{R}$. -/
def biasCubeDist {d : ℕ} (u u' : Fin d → ℝ) : ℝ := (d : ℝ)⁻¹ * ∑ i : Fin d, |u i - u' i|

/-- Definitional expansion of `biasCubeDist`. -/
lemma biasCubeDist_def {d : ℕ} (u u' : Fin d → ℝ) :
    biasCubeDist u u' = (d : ℝ)⁻¹ * ∑ i : Fin d, |u i - u' i| := rfl

/-- The normalized $\ell_1$ distance from a bias vector to itself is $0$. -/
@[simp] theorem biasCubeDist_self {d : ℕ} (u : Fin d → ℝ) : biasCubeDist u u = 0 := by
  simp [biasCubeDist]

/-- Symmetry of `biasCubeDist`. -/
theorem biasCubeDist_comm {d : ℕ} (u u' : Fin d → ℝ) :
    biasCubeDist u u' = biasCubeDist u' u := by
  simp only [biasCubeDist]; congr 2; ext i; exact abs_sub_comm (u i) (u' i)

/-- Non-negativity of `biasCubeDist`. -/
theorem biasCubeDist_nonneg {d : ℕ} (u u' : Fin d → ℝ) : 0 ≤ biasCubeDist u u' :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i - u' i))

/-- Closed $\eta$-ball $B_\eta(u) := \{u' \in I^d : \mathtt{d}(u, u') \le \eta\}$ in
`BiasCube d`. -/
def biasCubeBall {d : ℕ} (η : ℝ) (u : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {u' | u' ∈ BiasCube d ∧ biasCubeDist u u' ≤ η}

/-- Definitional expansion of `biasCubeBall`. -/
lemma biasCubeBall_def {d : ℕ} (η : ℝ) (u : Fin d → ℝ) :
    biasCubeBall η u = {u' | u' ∈ BiasCube d ∧ biasCubeDist u u' ≤ η} := rfl

/-- Membership characterization for `biasCubeBall`. -/
@[simp, grind =] theorem mem_biasCubeBall_iff {d : ℕ} {η : ℝ} {u u' : Fin d → ℝ} :
    u' ∈ biasCubeBall η u ↔ u' ∈ BiasCube d ∧ biasCubeDist u u' ≤ η := Iff.rfl

/-- Every $u \in I^d$ belongs to `biasCubeBall η u` when $\eta \ge 0$. -/
theorem self_mem_biasCubeBall {d : ℕ} {η : ℝ} (hη : 0 ≤ η) {u : Fin d → ℝ}
    (hu : u ∈ BiasCube d) : u ∈ biasCubeBall η u := by simp [hu, hη]

/-- `biasCubeBall η u` is nonempty whenever $\eta \ge 0$ and $u \in I^d$. -/
theorem biasCubeBall_nonempty {d : ℕ} {η : ℝ} (hη : 0 ≤ η) {u : Fin d → ℝ}
    (hu : u ∈ BiasCube d) : (biasCubeBall η u).Nonempty := ⟨u, self_mem_biasCubeBall hη hu⟩

/-- Uniform discrete probability distribution on `Fin d` for $d \ge 1$. -/
def uniformFinPMF {d : ℕ} (hd : 1 ≤ d) : PMF (Fin d) :=
  PMF.ofFintype (fun _ : Fin d ↦ (d : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d)])

/-- Pointwise mass `(d : ℝ≥0∞)⁻¹` of `uniformFinPMF hd`. -/
@[simp] theorem uniformFinPMF_apply {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    uniformFinPMF hd i = (d : ℝ≥0∞)⁻¹ := rfl

/-- Expectation under `uniformFinPMF hd` is the arithmetic mean over `Fin d`. -/
theorem pmfExpect_uniformFinPMF {d : ℕ} (hd : 1 ≤ d) (f : Fin d → ℝ) :
    pmfExpect (uniformFinPMF hd) f = (d : ℝ)⁻¹ * ∑ i : Fin d, f i := by
  rw [pmfExpect_def, tsum_fintype]
  simp only [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]

lemma bernoulliPMF_sum_eq_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∑ y : Bool, (if y then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one]

/-- Bernoulli `PMF Bool` with success probability $p \in [0, 1]$. -/
def bernoulliPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun y : Bool ↦ if y then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (bernoulliPMF_sum_eq_one hp₀ hp₁)

/-- Pointwise evaluation of `bernoulliPMF`. -/
@[simp] theorem bernoulliPMF_apply (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (y : Bool) :
    bernoulliPMF p hp₀ hp₁ y = if y then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl

/-- Expectation formula for `bernoulliPMF p hp₀ hp₁`. -/
theorem pmfExpect_bernoulliPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : Bool → ℝ) :
    pmfExpect (bernoulliPMF p hp₀ hp₁) f = p * f true + (1 - p) * f false := by
  rw [pmfExpect_def, tsum_fintype, Fintype.sum_bool]
  simp [ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]

lemma half_add_clampBias_nonneg (b : ℝ) : 0 ≤ 1 / 2 + clampBias b := by
  linarith [(clampBias_mem_biasInterval b).1]

lemma half_add_clampBias_le_one (b : ℝ) : 1 / 2 + clampBias b ≤ 1 := by
  linarith [(clampBias_mem_biasInterval b).2]

/-- Single-point biased coin distribution on $X \times \mathrm{Bool}$ supported on $\{x_0\} \times
\mathrm{Bool}$ with positive-label probability $1/2 + \mathrm{clampBias}(b)$. -/
def singleCoinPMF {X : Type*} (x₀ : X) (b : ℝ) : PMF (X × Bool) :=
  (bernoulliPMF (1 / 2 + clampBias b)
    (half_add_clampBias_nonneg b) (half_add_clampBias_le_one b)).map (fun y ↦ (x₀, y))

/-- Expectation under `singleCoinPMF x₀ b` for bounded functions. -/
theorem pmfExpect_singleCoinPMF {X : Type*} (x₀ : X) (b : ℝ) {f : X × Bool → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ z, |f z| ≤ C) :
    pmfExpect (singleCoinPMF x₀ b) f =
      (1 / 2 + clampBias b) * f (x₀, true) + (1 / 2 - clampBias b) * f (x₀, false) := by
  rw [singleCoinPMF, pmfExpect_map _ _ hC hf, pmfExpect_bernoulliPMF]; dsimp [Function.comp]; ring

/-- The $d$-coin distribution $\mathcal{D}_u$ associated with a $d$-element embedding
$x : \mathrm{Fin}\,d \hookrightarrow X$ and bias vector $u : \mathrm{Fin}\,d \to \mathbb{R}$,
assigning mass $\frac{1}{d}(\frac{1}{2} + u_i)$ to $(x_i, \mathrm{true})$ and
$\frac{1}{d}(\frac{1}{2} - u_i)$ to $(x_i, \mathrm{false})$ for $u \in I^d$. -/
def coinPMF {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X) (u : Fin d → ℝ) :
    PMF (X × Bool) := (uniformFinPMF hd).bind (fun i ↦ singleCoinPMF (x i) (u i))

/-- Definitional expansion of `coinPMF`. -/
lemma coinPMF_def {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X) (u : Fin d → ℝ) :
    coinPMF hd x u = (uniformFinPMF hd).bind (fun i ↦ singleCoinPMF (x i) (u i)) := rfl

/-- Expectation under `coinPMF hd x u` for any bounded function $f : X \times \mathrm{Bool} \to
\mathbb{R}$. -/
theorem pmfExpect_coinPMF_clamp {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    (u : Fin d → ℝ) {f : X × Bool → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ z, |f z| ≤ C) :
    pmfExpect (coinPMF hd x u) f =
      (d : ℝ)⁻¹ * ∑ i : Fin d,
        ((1 / 2 + clampBias (u i)) * f (x i, true) +
          (1 / 2 - clampBias (u i)) * f (x i, false)) := by
  rw [coinPMF_def, pmfExpect_bind (uniformFinPMF hd) _ hC hf, pmfExpect_uniformFinPMF]
  congr 2; ext i; exact pmfExpect_singleCoinPMF (x i) (u i) hC hf

/-- Expectation under `coinPMF hd x u` for $u \in I^d$ (`BiasCube d`). -/
theorem pmfExpect_coinPMF {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    {u : Fin d → ℝ} (hu : u ∈ BiasCube d) {f : X × Bool → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ z, |f z| ≤ C) :
    pmfExpect (coinPMF hd x u) f =
      (d : ℝ)⁻¹ * ∑ i : Fin d,
        ((1 / 2 + u i) * f (x i, true) + (1 / 2 - u i) * f (x i, false)) := by
  rw [pmfExpect_coinPMF_clamp hd x u hC hf]
  congr 2; ext i; rw [clampBias_eq_self (hu i)]

/-- `coinPMF hd x` depends only on `fun i ↦ clampBias (u i)`. -/
@[simp] theorem coinPMF_clampBias {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    (u : Fin d → ℝ) :
    coinPMF hd x (fun i ↦ clampBias (u i)) = coinPMF hd x u := by
  simp only [coinPMF_def, singleCoinPMF]
  congr 1; funext i
  simp only [clampBias_eq_self (clampBias_mem_biasInterval (u i))]

private lemma exists_coupling_bernoulliPMF_of_le {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hle : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    ∃ D₁₂ : PMF (Bool × Bool),
      IsPMFCoupling (bernoulliPMF p₁ hp₁ (hle.trans hp₂))
        (bernoulliPMF p₂ (hp₁.trans hle) hp₂) D₁₂ ∧
      couplingDisagree D₁₂ = p₂ - p₁ := by
  let w : Bool × Bool → ℝ≥0∞
    | (true, true) => ENNReal.ofReal p₁
    | (true, false) => 0
    | (false, true) => ENNReal.ofReal (p₂ - p₁)
    | (false, false) => ENNReal.ofReal (1 - p₂)
  have hw_sum : ∑ pair : Bool × Bool, w pair = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w, add_zero]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (sub_nonneg.mpr hp₂),
      ← ENNReal.ofReal_add hp₁ (by linarith)]
    ring_nf; exact ENNReal.ofReal_one
  let D₁₂ : PMF (Bool × Bool) := PMF.ofFintype w hw_sum
  refine ⟨D₁₂, ⟨?_, ?_⟩, ?_⟩
  · ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    cases b <;> simp [D₁₂, w, ← ENNReal.ofReal_add (sub_nonneg.mpr hle) (sub_nonneg.mpr hp₂)]
  · ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    cases b
    · simp [D₁₂, w]
    · simp only [D₁₂, w, Fintype.sum_bool, PMF.ofFintype_apply, bernoulliPMF_apply,
        ↓reduceIte, Bool.true_eq_false, add_zero]
      rw [← ENNReal.ofReal_add hp₁ (sub_nonneg.mpr hle), add_sub_cancel]
  · let _ := Classical.propDecidable
    rw [couplingDisagree_def, pmfExpect_def, tsum_fintype, Fintype.sum_prod_type]
    simp [D₁₂, w, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

private lemma exists_coupling_singleCoinPMF {X : Type*} (x₀ : X) (b₁ b₂ : ℝ) :
    ∃ D₁₂ : PMF ((X × Bool) × (X × Bool)),
      IsPMFCoupling (singleCoinPMF x₀ b₁) (singleCoinPMF x₀ b₂) D₁₂ ∧
      couplingDisagree D₁₂ = |clampBias b₁ - clampBias b₂| := by
  let _ := Classical.propDecidable
  let p₁ : ℝ := 1 / 2 + clampBias b₁
  let p₂ : ℝ := 1 / 2 + clampBias b₂
  have hp₁₀ : 0 ≤ p₁ := half_add_clampBias_nonneg b₁
  have hp₁₁ : p₁ ≤ 1 := half_add_clampBias_le_one b₁
  have hp₂₀ : 0 ≤ p₂ := half_add_clampBias_nonneg b₂
  have hp₂₁ : p₂ ≤ 1 := half_add_clampBias_le_one b₂
  have hber : ∃ C : PMF (Bool × Bool),
      IsPMFCoupling (bernoulliPMF p₁ hp₁₀ hp₁₁) (bernoulliPMF p₂ hp₂₀ hp₂₁) C ∧
      couplingDisagree C = |p₁ - p₂| := by
    rcases le_total p₁ p₂ with hle | hle
    · obtain ⟨C, hC, hdis⟩ := exists_coupling_bernoulliPMF_of_le hp₁₀ hle hp₂₁
      refine ⟨C, hC, ?_⟩
      rw [hdis, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    · obtain ⟨C, hC, hdis⟩ := exists_coupling_bernoulliPMF_of_le hp₂₀ hle hp₁₁
      refine ⟨C.map Prod.swap, hC.symm, ?_⟩
      rw [couplingDisagree_swap, hdis, abs_of_nonneg (sub_nonneg.mpr hle)]
  obtain ⟨C, hC, hdis⟩ := hber
  let g : Bool × Bool → (X × Bool) × (X × Bool) := fun pair ↦ ((x₀, pair.1), (x₀, pair.2))
  refine ⟨C.map g, ⟨?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp]
    have hcomp : Prod.fst ∘ g = (fun y ↦ (x₀, y)) ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp, hC.1]; rfl
  · rw [PMF.map_comp]
    have hcomp : Prod.snd ∘ g = (fun y ↦ (x₀, y)) ∘ Prod.snd := rfl
    rw [hcomp, ← PMF.map_comp, hC.2]; rfl
  · rw [couplingDisagree_def, pmfExpect_map C g zero_le_one (fun _ ↦ by split_ifs <;> norm_num)]
    have hEq : ((fun p : (X × Bool) × (X × Bool) ↦ if ¬(p.1 = p.2) then (1 : ℝ) else 0) ∘ g) =
        fun pair : Bool × Bool ↦ if ¬(pair.1 = pair.2) then (1 : ℝ) else 0 := by
      ext ⟨y₁, y₂⟩; simp [g]
    rw [hEq, ← couplingDisagree_def, hdis]
    dsimp [p₁, p₂]; congr 1; ring

/-- Upper bound `pmfDist (coinPMF hd x u) (coinPMF hd x u') ≤ biasCubeDist u u'` for
$u, u' \in I^d$. -/
theorem pmfDist_coinPMF_le_biasCubeDist {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    {u u' : Fin d → ℝ} (hu : u ∈ BiasCube d) (hu' : u' ∈ BiasCube d) :
    pmfDist (coinPMF hd x u) (coinPMF hd x u') ≤ biasCubeDist u u' := by
  let _ := Classical.propDecidable
  choose K hK_coup hK_dis using fun i : Fin d ↦
    exists_coupling_singleCoinPMF (x i) (u i) (u' i)
  let D₁₂ : PMF ((X × Bool) × (X × Bool)) := (uniformFinPMF hd).bind K
  have hD₁₂ : IsPMFCoupling (coinPMF hd x u) (coinPMF hd x u') D₁₂ := by
    refine ⟨?_, ?_⟩
    · dsimp [D₁₂, coinPMF]
      rw [PMF.map_bind]
      simp_rw [(hK_coup _).1]
    · dsimp [D₁₂, coinPMF]
      rw [PMF.map_bind]
      simp_rw [(hK_coup _).2]
  refine (pmfDist_le_of_isPMFCoupling hD₁₂).trans_eq ?_
  rw [couplingDisagree_def]
  dsimp [D₁₂]
  rw [pmfExpect_bind (uniformFinPMF hd) K zero_le_one (fun _ ↦ by split_ifs <;> norm_num),
    pmfExpect_uniformFinPMF, biasCubeDist_def]
  congr 2; ext i
  rw [← couplingDisagree_def, hK_dis i, clampBias_eq_self (hu i), clampBias_eq_self (hu' i)]

/-- Isometric embedding of `(BiasCube d, biasCubeDist)` into `(PMF (X × Bool), pmfDist)`:
$\mathtt{d}(\mathcal{D}_u, \mathcal{D}_{u'}) = \mathtt{d}(u, u')$ for all $u, u' \in I^d$. -/
theorem pmfDist_coinPMF_eq_biasCubeDist {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    {u u' : Fin d → ℝ} (hu : u ∈ BiasCube d) (hu' : u' ∈ BiasCube d) :
    pmfDist (coinPMF hd x u) (coinPMF hd x u') = biasCubeDist u u' := by
  let _ := Classical.propDecidable
  refine le_antisymm (pmfDist_coinPMF_le_biasCubeDist hd x hu hu') ?_
  refine le_csInf ((couplings_nonempty (coinPMF hd x u) (coinPMF hd x u')).image _) ?_
  rintro _ ⟨D₁₂, hD₁₂, rfl⟩
  let indE : X × Bool → ℝ := fun z ↦
    if ∃ i : Fin d, z = (x i, decide (u' i ≤ u i)) then 1 else 0
  have hindE_bdd : ∀ z, |indE z| ≤ 1 := fun z ↦ by dsimp [indE]; split_ifs <;> norm_num
  have h_eval : ∀ (i : Fin d) (y : Bool),
      indE (x i, y) = if y = decide (u' i ≤ u i) then 1 else 0 := fun i y ↦ by
    dsimp [indE]
    by_cases hy : y = decide (u' i ≤ u i) <;> simp [hy]
  have hdiff_i : ∀ i : Fin d,
      ((1 / 2 + u i) * indE (x i, true) + (1 / 2 - u i) * indE (x i, false)) -
        ((1 / 2 + u' i) * indE (x i, true) + (1 / 2 - u' i) * indE (x i, false)) =
        |u i - u' i| := fun i ↦ by
    rw [h_eval i true, h_eval i false]
    by_cases hle : u' i ≤ u i
    · simp only [hle, decide_true, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · simp only [hle, decide_false, Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one, zero_add]
      have hlt : u i ≤ u' i := le_of_not_ge hle
      rw [abs_of_nonpos (sub_nonpos.mpr hlt)]; ring
  have hE_diff : pmfExpect (coinPMF hd x u) indE - pmfExpect (coinPMF hd x u') indE =
      biasCubeDist u u' := by
    rw [pmfExpect_coinPMF hd x hu zero_le_one hindE_bdd,
      pmfExpect_coinPMF hd x hu' zero_le_one hindE_bdd, ← mul_sub, ← Finset.sum_sub_distrib,
      biasCubeDist_def]
    congr 2; ext i; exact hdiff_i i
  have h1 : pmfExpect (coinPMF hd x u) indE =
      pmfExpect D₁₂ (fun w ↦ indE w.1) := by
    rw [← hD₁₂.1, pmfExpect_map D₁₂ Prod.fst zero_le_one hindE_bdd]; rfl
  have h2 : pmfExpect (coinPMF hd x u') indE =
      pmfExpect D₁₂ (fun w ↦ indE w.2) := by
    rw [← hD₁₂.2, pmfExpect_map D₁₂ Prod.snd zero_le_one hindE_bdd]; rfl
  have hsub : pmfExpect D₁₂ (fun w ↦ indE w.1) - pmfExpect D₁₂ (fun w ↦ indE w.2) =
      pmfExpect D₁₂ (fun w ↦ indE w.1 - indE w.2) :=
    (pmfExpect_sub (D := D₁₂) (f := fun w ↦ indE w.1) (g := fun w ↦ indE w.2)
      zero_le_one (fun w ↦ hindE_bdd w.1) (fun w ↦ hindE_bdd w.2)).symm
  rw [← hE_diff, h1, h2, hsub, couplingDisagree_def]
  refine pmfExpect_mono (C := 1) zero_le_one
    (fun w ↦ by
      dsimp [indE]
      split_ifs <;> norm_num)
    (fun _ ↦ by split_ifs <;> norm_num)
    fun w ↦ by
      by_cases hw : w.1 = w.2
      · simp [hw]
      · simp only [hw, not_false_eq_true, ↓reduceIte]
        dsimp [indE]; split_ifs <;> norm_num

/-- Population loss of any hypothesis $h : X \to \mathrm{Bool}$ under `coinPMF hd x u` for
$u \in I^d$. -/
theorem popLoss_coinPMF_eq {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    {u : Fin d → ℝ} (hu : u ∈ BiasCube d) (h : X → Bool) :
    popLoss (coinPMF hd x u) h =
      (d : ℝ)⁻¹ * ∑ i : Fin d, (if h (x i) then 1 / 2 - u i else 1 / 2 + u i) := by
  rw [popLoss_def, pmfExpect_coinPMF hd x hu zero_le_one (fun z ↦ by
    rw [abs_of_nonneg (labelLoss_nonneg _ _)]; exact labelLoss_le_one _ _)]
  congr 2; ext i
  cases h (x i) <;> simp

/-- When $\mathcal{H}$ shatters the range of $x : \mathrm{Fin}\,d \hookrightarrow X$, the optimal
loss over $\mathcal{H}$ under $\mathcal{D}_u$ ($u \in I^d$) equals
$\frac{1}{d} \sum_{i=1}^d \min(1/2 - u_i, 1/2 + u_i)$. -/
theorem optLoss_coinPMF_eq {X : Type*} {H : Set (X → Bool)} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d ↪ X) (hshat : Shatters H (Set.range x)) {u : Fin d → ℝ} (hu : u ∈ BiasCube d) :
    optLoss H (coinPMF hd x u) =
      (d : ℝ)⁻¹ * ∑ i : Fin d, min (1 / 2 - u i) (1 / 2 + u i) := by
  have hH_ne : H.Nonempty := by
    obtain ⟨h₀, hh₀, _⟩ := hshat (fun _ ↦ false); exact ⟨h₀, hh₀⟩
  refine le_antisymm ?_ ?_
  · let _ := Classical.propDecidable
    let f : Set.range x → Bool := fun z ↦ decide (0 ≤ u (Classical.choose z.2))
    obtain ⟨h_opt, hh_opt, hEq⟩ := hshat f
    refine (optLoss_le_popLoss (coinPMF hd x u) hh_opt).trans_eq ?_
    rw [popLoss_coinPMF_eq hd x hu h_opt]
    congr 2; ext i
    have hi_mem : x i ∈ Set.range x := ⟨i, rfl⟩
    have hhi := hEq ⟨x i, hi_mem⟩
    have hchoose : Classical.choose hi_mem = i :=
      x.injective (Classical.choose_spec hi_mem)
    have hf_val : f ⟨x i, hi_mem⟩ = decide (0 ≤ u i) := by
      dsimp [f]; rw [hchoose]
    rw [hhi, hf_val]
    by_cases hui : 0 ≤ u i
    · simp only [hui, decide_true, ↓reduceIte]
      exact (min_eq_left (by linarith)).symm
    · simp only [hui, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (min_eq_right (by linarith)).symm
  · rw [le_optLoss_iff hH_ne]
    intro h _hh
    rw [popLoss_coinPMF_eq hd x hu h]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg d))
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Learner bias map $F(\mathcal{A}, n) : (\mathrm{Fin}\,d \to \mathbb{R}) \to
(\mathrm{Fin}\,d \to \mathbb{R})$ defined by
$F_i(u) := \mathbb{E}_{S \sim \mathcal{D}_u^n}[\mathcal{A}(S)(x_i)] - 1/2$. -/
def learnerBiasMap {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    (A : RandomizedLearner X) (n : ℕ) (u : Fin d → ℝ) (i : Fin d) : ℝ :=
  pmfExpect (samplePMF (coinPMF hd x u) n) (fun S ↦ A.marginal S (x i)) - 1 / 2

/-- Definitional expansion of `learnerBiasMap`. -/
lemma learnerBiasMap_def {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    (A : RandomizedLearner X) (n : ℕ) (u : Fin d → ℝ) (i : Fin d) :
    learnerBiasMap hd x A n u i =
      pmfExpect (samplePMF (coinPMF hd x u) n) (fun S ↦ A.marginal S (x i)) - 1 / 2 := rfl

/-- `learnerBiasMap hd x A n u` always lies in `BiasCube d` ($[-1/2, 1/2]^d$). -/
theorem learnerBiasMap_mem_biasCube {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    (A : RandomizedLearner X) (n : ℕ) (u : Fin d → ℝ) :
    learnerBiasMap hd x A n u ∈ BiasCube d := fun i ↦ by
  have h0 : 0 ≤ pmfExpect (samplePMF (coinPMF hd x u) n) (fun S ↦ A.marginal S (x i)) :=
    pmfExpect_nonneg fun S ↦ (marginal_mem_Icc A S (x i)).1
  have h1 : pmfExpect (samplePMF (coinPMF hd x u) n) (fun S ↦ A.marginal S (x i)) ≤ 1 :=
    pmfExpect_le_of_le_const (fun S ↦ (marginal_mem_Icc A S (x i)).1)
      (fun S ↦ (marginal_mem_Icc A S (x i)).2)
  rw [mem_biasInterval_iff, learnerBiasMap_def]
  exact ⟨by linarith, by linarith⟩

/-- Expected pointwise loss of learner $\mathcal{A}$ at $(x_i, y)$ under samples drawn from
$\mathcal{D}_{u'}$ expressed in terms of `learnerBiasMap`. -/
theorem pmfExpect_samplePMF_coinPMF_seedExpect_labelLoss {X : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d ↪ X) (A : RandomizedLearner X) (n : ℕ) (u' : Fin d → ℝ) (i : Fin d) (y : Bool) :
    pmfExpect (samplePMF (coinPMF hd x u') n)
      (fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' (x i)) y)) =
      if y then 1 / 2 - learnerBiasMap hd x A n u' i
      else 1 / 2 + learnerBiasMap hd x A n u' i := by
  simp_rw [seedExpect_labelLoss_eq_abs_marginal_sub]
  cases y with
  | false =>
    have hpt : (fun S' : Fin n → X × Bool ↦ |A.marginal S' (x i) - labelToReal false|) =
        fun S' ↦ A.marginal S' (x i) := by
      ext S'
      simp [abs_of_nonneg (marginal_mem_Icc A S' (x i)).1]
    simp only [hpt, Bool.false_eq_true, ↓reduceIte, learnerBiasMap_def]
    ring
  | true =>
    have hpt : (fun S' : Fin n → X × Bool ↦ |A.marginal S' (x i) - labelToReal true|) =
        fun S' ↦ 1 - A.marginal S' (x i) := by
      ext S'
      have h1 := (marginal_mem_Icc A S' (x i)).2
      rw [labelToReal_true, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    simp only [hpt, ↓reduceIte]
    rw [pmfExpect_sub zero_le_one (fun _ ↦ by norm_num) (fun S' ↦ by
        rw [abs_of_nonneg (marginal_mem_Icc A S' (x i)).1]
        exact (marginal_mem_Icc A S' (x i)).2),
      pmfExpect_const, learnerBiasMap_def]
    ring

/-- Functional $\eta$-oblivious adversarial loss $L_{u, \eta}^{\mathtt{obl}}(F)$ of a map
$F : (\mathrm{Fin}\,d \to \mathbb{R}) \to (\mathrm{Fin}\,d \to \mathbb{R})$ at $u \in I^d$. -/
def funcOblLoss {d : ℕ} (u : Fin d → ℝ) (η : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d,
    (sSup ((fun u' : Fin d → ℝ ↦ (1 / 2 + u i) * (1 / 2 - F u' i)) '' biasCubeBall η u) +
      sSup ((fun u' : Fin d → ℝ ↦ (1 / 2 - u i) * (1 / 2 + F u' i)) '' biasCubeBall η u))

/-- Definitional expansion of `funcOblLoss`. -/
lemma funcOblLoss_def {d : ℕ} (u : Fin d → ℝ) (η : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ)) :
    funcOblLoss u η F = (d : ℝ)⁻¹ * ∑ i : Fin d,
      (sSup ((fun u' : Fin d → ℝ ↦ (1 / 2 + u i) * (1 / 2 - F u' i)) '' biasCubeBall η u) +
        sSup ((fun u' : Fin d → ℝ ↦ (1 / 2 - u i) * (1 / 2 + F u' i)) '' biasCubeBall η u)) := rfl

/-- Functional $\eta$-oblivious excess error $\mathtt{excess}_{u, \eta}^{\mathtt{obl}}(F)$ of a map
$F : (\mathrm{Fin}\,d \to \mathbb{R}) \to (\mathrm{Fin}\,d \to \mathbb{R})$ at $u \in I^d$. -/
def funcOblExcess {d : ℕ} (u : Fin d → ℝ) (η : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) : ℝ :=
  funcOblLoss u η F - (d : ℝ)⁻¹ * ∑ i : Fin d, min (1 / 2 - u i) (1 / 2 + u i)

/-- Definitional expansion of `funcOblExcess`. -/
lemma funcOblExcess_def {d : ℕ} (u : Fin d → ℝ) (η : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ)) :
    funcOblExcess u η F =
      funcOblLoss u η F - (d : ℝ)⁻¹ * ∑ i : Fin d, min (1 / 2 - u i) (1 / 2 + u i) := rfl

/-- A $d$-dimensional poisoning scheme $\xi = \{\xi_{i, y}\}_{i \in [d], y \in \mathrm{Bool}}$ is a
family of maps from $(\mathrm{Fin}\,d \to \mathbb{R})$ to itself. -/
abbrev PoisoningScheme (d : ℕ) : Type :=
  Fin d → Bool → (Fin d → ℝ) → (Fin d → ℝ)

/-- Predicate stating that a $d$-dimensional poisoning scheme $\xi$ maps `BiasCube d` into itself
and has normalized $\ell_1$ poisoning budget $\eta$ ($\mathtt{d}(\xi_{i, y}(u), u) \le \eta$ for all
$u \in I^d$). -/
def HasPoisoningBudget {d : ℕ} (η : ℝ) (ξ : PoisoningScheme d) : Prop :=
  (∀ (i : Fin d) (y : Bool) {u : Fin d → ℝ}, u ∈ BiasCube d → ξ i y u ∈ BiasCube d) ∧
    ∀ (i : Fin d) (y : Bool) {u : Fin d → ℝ}, u ∈ BiasCube d → biasCubeDist (ξ i y u) u ≤ η

/-- Definitional expansion of `HasPoisoningBudget`. -/
lemma hasPoisoningBudget_def {d : ℕ} (η : ℝ) (ξ : PoisoningScheme d) :
    HasPoisoningBudget η ξ =
      ((∀ (i : Fin d) (y : Bool) {u : Fin d → ℝ}, u ∈ BiasCube d → ξ i y u ∈ BiasCube d) ∧
        ∀ (i : Fin d) (y : Bool) {u : Fin d → ℝ},
          u ∈ BiasCube d → biasCubeDist (ξ i y u) u ≤ η) := rfl

/-- Functional oblivious loss $L_{u, \xi}^{\mathtt{obl}}(F)$ under a specific poisoning scheme
$\xi$. -/
def schemeOblLoss {d : ℕ} (u : Fin d → ℝ) (ξ : PoisoningScheme d)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d,
    ((1 / 2 + u i) * (1 / 2 - F (ξ i true u) i) +
      (1 / 2 - u i) * (1 / 2 + F (ξ i false u) i))

/-- Definitional expansion of `schemeOblLoss`. -/
lemma schemeOblLoss_def {d : ℕ} (u : Fin d → ℝ) (ξ : PoisoningScheme d)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) :
    schemeOblLoss u ξ F = (d : ℝ)⁻¹ * ∑ i : Fin d,
      ((1 / 2 + u i) * (1 / 2 - F (ξ i true u) i) +
        (1 / 2 - u i) * (1 / 2 + F (ξ i false u) i)) := rfl

/-- Functional oblivious excess $\mathtt{excess}_{u, \xi}^{\mathtt{obl}}(F)$ under a specific
poisoning scheme $\xi$. -/
def schemeOblExcess {d : ℕ} (u : Fin d → ℝ) (ξ : PoisoningScheme d)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) : ℝ :=
  schemeOblLoss u ξ F - (d : ℝ)⁻¹ * ∑ i : Fin d, min (1 / 2 - u i) (1 / 2 + u i)

/-- Definitional expansion of `schemeOblExcess`. -/
lemma schemeOblExcess_def {d : ℕ} (u : Fin d → ℝ) (ξ : PoisoningScheme d)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) :
    schemeOblExcess u ξ F =
      schemeOblLoss u ξ F - (d : ℝ)⁻¹ * ∑ i : Fin d, min (1 / 2 - u i) (1 / 2 + u i) := rfl

/-- For any poisoning scheme $\xi$ with budget $\eta$, $u \in I^d$, and $F : I^d \to I^d$,
$\mathtt{excess}_{u, \xi}^{\mathtt{obl}}(F) \le \mathtt{excess}_{u, \eta}^{\mathtt{obl}}(F)$. -/
theorem schemeOblExcess_le_funcOblExcess {d : ℕ} {u : Fin d → ℝ} (hu : u ∈ BiasCube d)
    {η : ℝ} {ξ : PoisoningScheme d} (hξ : HasPoisoningBudget η ξ)
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : ∀ u' ∈ BiasCube d, F u' ∈ BiasCube d) :
    schemeOblExcess u ξ F ≤ funcOblExcess u η F := by
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg d))) _
  have hui := hu i
  have hmem_true : ξ i true u ∈ biasCubeBall η u :=
    ⟨hξ.1 i true hu, by rw [biasCubeDist_comm]; exact hξ.2 i true hu⟩
  have hmem_false : ξ i false u ∈ biasCubeBall η u :=
    ⟨hξ.1 i false hu, by rw [biasCubeDist_comm]; exact hξ.2 i false hu⟩
  refine add_le_add ?_ ?_
  · refine le_csSup ⟨1, ?_⟩ ⟨ξ i true u, hmem_true, rfl⟩
    rintro _ ⟨u', hu', rfl⟩
    have hFu' := hF u' hu'.1 i
    nlinarith [hui.1, hui.2, hFu'.1, hFu'.2]
  · refine le_csSup ⟨1, ?_⟩ ⟨ξ i false u, hmem_false, rfl⟩
    rintro _ ⟨u', hu', rfl⟩
    have hFu' := hF u' hu'.1 i
    nlinarith [hui.1, hui.2, hFu'.1, hFu'.2]

/-- The functional oblivious loss $L_{u, \eta}^{\mathtt{obl}}(F(\mathcal{A}, n))$ is a lower bound
on the learner's $\eta$-oblivious adversarial loss
$L_{\mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n)$ for every $u \in I^d$. -/
theorem funcOblLoss_learnerBiasMap_le_oblAdvLoss {X : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d ↪ X) {u : Fin d → ℝ} (hu : u ∈ BiasCube d) (η : ℝ)
    (A : RandomizedLearner X) (n : ℕ) :
    funcOblLoss u η (learnerBiasMap hd x A n) ≤ oblAdvLoss (coinPMF hd x u) η A n := by
  let D_u := coinPMF hd x u
  let g (z : X × Bool) : ℝ :=
    sSup ((fun D' : PMF (X × Bool) ↦
      pmfExpect (samplePMF D' n) (fun S' ↦
        seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2))) '' pmfBall η D_u)
  have hg_bdd : ∀ z : X × Bool, |g z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (sSup_pmfBall_nonneg D_u η A n z)]
    exact sSup_pmfBall_le_one D_u η A n z
  rw [oblAdvLoss_def]
  change funcOblLoss u η (learnerBiasMap hd x A n) ≤ pmfExpect D_u g
  rw [pmfExpect_coinPMF hd x hu zero_le_one hg_bdd, funcOblLoss]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg d))
  have hui := hu i
  by_cases hη : 0 ≤ η
  · refine add_le_add ?_ ?_
    · refine csSup_le ((biasCubeBall_nonempty hη hu).image _) ?_
      rintro _ ⟨u', hu', rfl⟩
      have hD' : coinPMF hd x u' ∈ pmfBall η D_u := by
        rw [mem_pmfBall_iff]
        exact (pmfDist_coinPMF_le_biasCubeDist hd x hu hu'.1).trans hu'.2
      have hle_g : pmfExpect (samplePMF (coinPMF hd x u') n)
          (fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' (x i)) true)) ≤
          g (x i, true) :=
        le_csSup ⟨1, by
          rintro _ ⟨D'', _, rfl⟩
          exact pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _)
            (fun _ ↦ seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _)⟩
          ⟨coinPMF hd x u', hD', rfl⟩
      rw [pmfExpect_samplePMF_coinPMF_seedExpect_labelLoss] at hle_g
      simp only [↓reduceIte] at hle_g
      exact mul_le_mul_of_nonneg_left hle_g (by linarith [hui.1])
    · refine csSup_le ((biasCubeBall_nonempty hη hu).image _) ?_
      rintro _ ⟨u', hu', rfl⟩
      have hD' : coinPMF hd x u' ∈ pmfBall η D_u := by
        rw [mem_pmfBall_iff]
        exact (pmfDist_coinPMF_le_biasCubeDist hd x hu hu'.1).trans hu'.2
      have hle_g : pmfExpect (samplePMF (coinPMF hd x u') n)
          (fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' (x i)) false)) ≤
          g (x i, false) :=
        le_csSup ⟨1, by
          rintro _ ⟨D'', _, rfl⟩
          exact pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _)
            (fun _ ↦ seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _)⟩
          ⟨coinPMF hd x u', hD', rfl⟩
      rw [pmfExpect_samplePMF_coinPMF_seedExpect_labelLoss] at hle_g
      simp only [Bool.false_eq_true, ↓reduceIte] at hle_g
      exact mul_le_mul_of_nonneg_left hle_g (by linarith [hui.2])
  · have hemp : biasCubeBall η u = ∅ := by
      ext u'
      simp only [mem_biasCubeBall_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _hu' hdist
      exact hη ((biasCubeDist_nonneg u u').trans hdist)
    simp only [hemp, Set.image_empty, Real.sSup_empty, add_zero]
    have hg1 : 0 ≤ g (x i, true) := sSup_pmfBall_nonneg D_u η A n (x i, true)
    have hg2 : 0 ≤ g (x i, false) := sSup_pmfBall_nonneg D_u η A n (x i, false)
    nlinarith [hui.1, hui.2]

/-- When $\mathcal{H}$ shatters the range of $x : \mathrm{Fin}\,d \hookrightarrow X$, the functional
oblivious excess $\mathtt{excess}_{u, \eta}^{\mathtt{obl}}(F(\mathcal{A}, n))$ is a lower bound on
the learner's $\eta$-oblivious excess error
$\mathtt{excess}_{\mathcal{H}, \mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n)$. -/
theorem funcOblExcess_learnerBiasMap_le_oblExcessError {X : Type*} {H : Set (X → Bool)}
    {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X) (hshat : Shatters H (Set.range x))
    {u : Fin d → ℝ} (hu : u ∈ BiasCube d) (η : ℝ) (A : RandomizedLearner X) (n : ℕ) :
    funcOblExcess u η (learnerBiasMap hd x A n) ≤
      oblExcessError H (coinPMF hd x u) η A n := by
  rw [funcOblExcess, oblExcessError_def, optLoss_coinPMF_eq hd x hshat hu]
  exact sub_le_sub_right (funcOblLoss_learnerBiasMap_le_oblAdvLoss hd x hu η A n) _

/-- For any poisoning scheme $\xi$ with budget $\eta$, when $\mathcal{H}$ shatters the range of
$x : \mathrm{Fin}\,d \hookrightarrow X$ and $u \in I^d$,
$\mathtt{excess}_{u, \xi}^{\mathtt{obl}}(F(\mathcal{A}, n)) \le
\mathtt{excess}_{\mathcal{H}, \mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n)$. -/
theorem schemeOblExcess_learnerBiasMap_le_oblExcessError {X : Type*} {H : Set (X → Bool)}
    {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X) (hshat : Shatters H (Set.range x))
    {u : Fin d → ℝ} (hu : u ∈ BiasCube d) {η : ℝ} {ξ : PoisoningScheme d}
    (hξ : HasPoisoningBudget η ξ) (A : RandomizedLearner X) (n : ℕ) :
    schemeOblExcess u ξ (learnerBiasMap hd x A n) ≤
      oblExcessError H (coinPMF hd x u) η A n :=
  (schemeOblExcess_le_funcOblExcess hu hξ
    (fun u' _ ↦ learnerBiasMap_mem_biasCube hd x A n u')).trans
    (funcOblExcess_learnerBiasMap_le_oblExcessError hd x hshat hu η A n)

/-! ### 4. One-Dimensional Functional Lower Bound -/

/-- When `D : PMF α` vanishes outside a finite set `S : Finset α`, `pmfExpect D f` reduces to a
finite sum over `S`. -/
theorem pmfExpect_eq_sum_of_support_subset {α : Type*} (D : PMF α) (S : Finset α)
    (hD : ∀ a ∉ S, D a = 0) (f : α → ℝ) :
    pmfExpect D f = ∑ a ∈ S, (D a).toReal * f a := by
  rw [pmfExpect_def]
  exact tsum_eq_sum fun a ha ↦ by simp [hD a ha]

/-- Congruence of `pmfExpect` on a finite support `S : Finset α`. -/
theorem pmfExpect_congr_of_support_subset {α : Type*} {D : PMF α} {S : Finset α}
    (hD : ∀ a ∉ S, D a = 0) {f₁ f₂ : α → ℝ} (hEq : ∀ a ∈ S, f₁ a = f₂ a) :
    pmfExpect D f₁ = pmfExpect D f₂ := by
  rw [pmfExpect_eq_sum_of_support_subset D S hD, pmfExpect_eq_sum_of_support_subset D S hD]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [hEq a ha]

/-- Finite-support probabilistic method: if `D` is supported on `S : Finset α` and
`c ≤ pmfExpect D f`, then `∃ a ∈ S, c ≤ f a`. -/
theorem exists_mem_of_pmfExpect_ge {α : Type*} {D : PMF α} {S : Finset α}
    (hD : ∀ a ∉ S, D a = 0) {f : α → ℝ} {c : ℝ} (hge : c ≤ pmfExpect D f) :
    ∃ a ∈ S, c ≤ f a := by
  by_contra hlt
  push Not at hlt
  have hsum_one : ∑ a ∈ S, (D a).toReal = 1 := by
    rw [← tsum_pmf_toReal D]
    exact (tsum_eq_sum fun a ha ↦ by simp [hD a ha]).symm
  have hex_pos : ∃ a₀ ∈ S, 0 < (D a₀).toReal := by
    by_contra hzero
    push Not at hzero
    have h0 : ∑ a ∈ S, (D a).toReal = 0 :=
      Finset.sum_eq_zero fun a ha ↦ le_antisymm (hzero a ha) ENNReal.toReal_nonneg
    linarith
  have hstrict : ∑ a ∈ S, (D a).toReal * f a < ∑ a ∈ S, (D a).toReal * c :=
    Finset.sum_lt_sum
      (fun a ha ↦ mul_le_mul_of_nonneg_left (hlt a ha).le ENNReal.toReal_nonneg)
      (by
        obtain ⟨a₀, ha₀, hpos⟩ := hex_pos
        exact ⟨a₀, ha₀, mul_lt_mul_of_pos_left (hlt a₀ ha₀) hpos⟩)
  rw [← Finset.sum_mul, hsum_one, one_mul, ← pmfExpect_eq_sum_of_support_subset D S hD f]
    at hstrict
  linarith

/-- One-dimensional functional oblivious loss under a 1D poisoning scheme
$(\xi_{\mathrm{false}}, \xi_{\mathrm{true}})$. -/
def oneDimSchemeOblLoss (u : ℝ) (ξ_false ξ_true F : ℝ → ℝ) : ℝ :=
  (1 / 2 + u) * (1 / 2 - F (ξ_true u)) + (1 / 2 - u) * (1 / 2 + F (ξ_false u))

/-- Definitional expansion of `oneDimSchemeOblLoss`. -/
lemma oneDimSchemeOblLoss_def (u : ℝ) (ξ_false ξ_true F : ℝ → ℝ) :
    oneDimSchemeOblLoss u ξ_false ξ_true F =
      (1 / 2 + u) * (1 / 2 - F (ξ_true u)) + (1 / 2 - u) * (1 / 2 + F (ξ_false u)) := rfl

/-- One-dimensional functional oblivious excess under a 1D poisoning scheme
$(\xi_{\mathrm{false}}, \xi_{\mathrm{true}})$. -/
def oneDimSchemeOblExcess (u : ℝ) (ξ_false ξ_true F : ℝ → ℝ) : ℝ :=
  oneDimSchemeOblLoss u ξ_false ξ_true F - min (1 / 2 - u) (1 / 2 + u)

/-- Definitional expansion of `oneDimSchemeOblExcess`. -/
lemma oneDimSchemeOblExcess_def (u : ℝ) (ξ_false ξ_true F : ℝ → ℝ) :
    oneDimSchemeOblExcess u ξ_false ξ_true F =
      oneDimSchemeOblLoss u ξ_false ξ_true F - min (1 / 2 - u) (1 / 2 + u) := rfl

/-- Lower bound
$\mathtt{excess}_{u, \xi}^{\mathtt{obl}}(F) \ge \frac{F(u + \eta) - F(u - \eta)}{2}$
at any point $u$ where $\xi_{\mathrm{false}}(u) = u + \eta$ and
$\xi_{\mathrm{true}}(u) = u - \eta$. -/
theorem oneDimSchemeOblExcess_ge_sub_div_two {u η : ℝ} {ξ_false ξ_true F : ℝ → ℝ}
    (hfalse : ξ_false u = u + η) (htrue : ξ_true u = u - η)
    (hF_sub : F (u - η) ∈ BiasInterval) (hF_add : F (u + η) ∈ BiasInterval) :
    (F (u + η) - F (u - η)) / 2 ≤ oneDimSchemeOblExcess u ξ_false ξ_true F := by
  rw [oneDimSchemeOblExcess, oneDimSchemeOblLoss, hfalse, htrue]
  rcases le_total 0 u with hu | hu
  · rw [min_eq_left (by linarith)]; nlinarith [hF_sub.2, hF_add.2]
  · rw [min_eq_right (by linarith)]; nlinarith [hF_sub.1, hF_add.1]

/-- Exact 1D functional excess $t(1 - 2 F(t))$ at a positive fixed point $t \ge 0$ of $\xi$. -/
theorem oneDimSchemeOblExcess_pos_fixed {t : ℝ} (ht : 0 ≤ t) {ξ_false ξ_true F : ℝ → ℝ}
    (hfalse : ξ_false t = t) (htrue : ξ_true t = t) :
    oneDimSchemeOblExcess t ξ_false ξ_true F = t * (1 - 2 * F t) := by
  rw [oneDimSchemeOblExcess, oneDimSchemeOblLoss, hfalse, htrue, min_eq_left (by linarith)]
  ring

/-- Exact 1D functional excess $t(1 + 2 F(-t))$ at a negative fixed point $-t$ ($t \ge 0$) of
$\xi$. -/
theorem oneDimSchemeOblExcess_neg_fixed {t : ℝ} (ht : 0 ≤ t) {ξ_false ξ_true F : ℝ → ℝ}
    (hfalse : ξ_false (-t) = -t) (htrue : ξ_true (-t) = -t) :
    oneDimSchemeOblExcess (-t) ξ_false ξ_true F = t * (1 + 2 * F (-t)) := by
  rw [oneDimSchemeOblExcess, oneDimSchemeOblLoss, hfalse, htrue, min_eq_right (by linarith)]
  ring

private lemma exists_oneDim_poisoningScheme_of_le_inv_16 {η : ℝ}
    (hη₀ : 0 < η) (hη_le : η ≤ 1 / 16) :
    ∃ (U : PMF ℝ) (S_U : Finset ℝ) (ξ_false ξ_true : ℝ → ℝ),
      (S_U : Set ℝ) ⊆ BiasInterval ∧ (∀ u ∉ S_U, U u = 0) ∧
      (∀ u ∈ BiasInterval, ξ_false u ∈ BiasInterval ∧ ξ_true u ∈ BiasInterval) ∧
      (∀ u ∈ BiasInterval, |ξ_false u - u| ≤ η ∧ |ξ_true u - u| ≤ η) ∧
      ∀ F : ℝ → ℝ, (∀ u ∈ BiasInterval, F u ∈ BiasInterval) →
        √η / 4 ≤ pmfExpect U (fun u ↦ oneDimSchemeOblExcess u ξ_false ξ_true F) := by
  classical
  have hsqrt_pos : 0 < √η := Real.sqrt_pos.mpr hη₀
  have hsqrt_sq : √η * √η = η := Real.mul_self_sqrt hη₀.le
  have hsqrt_le : √η ≤ 1 / 4 := by
    have h1 := Real.sqrt_le_sqrt hη_le
    have h16 : √(1 / 16 : ℝ) = 1 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
    linarith
  have hη_le_quarter_sqrt : η ≤ √η / 4 := by nlinarith
  let q : ℝ := √η / η
  have hq_mul : q * η = √η := div_mul_cancel₀ √η hη₀.ne'
  have hq_ge : 4 ≤ q := by
    rw [le_div_iff₀ hη₀]; linarith
  let m : ℕ := ⌊(q - 1) / 2⌋₊
  have hm_le : (m : ℝ) ≤ (q - 1) / 2 := Nat.floor_le (by linarith)
  have hm_gt : (q - 1) / 2 - 1 < (m : ℝ) := by
    linarith [Nat.lt_floor_add_one ((q - 1) / 2)]
  let t : ℝ := (2 * (m : ℝ) + 1) * η
  have ht_le : t ≤ √η := by
    have h2m1 : 2 * (m : ℝ) + 1 ≤ q := by linarith
    calc t = (2 * (m : ℝ) + 1) * η := rfl
      _ ≤ q * η := mul_le_mul_of_nonneg_right h2m1 hη₀.le
      _ = √η := hq_mul
  have ht_ge : √η / 2 ≤ t := by
    have h2m1 : q - 2 ≤ 2 * (m : ℝ) + 1 := by linarith
    have hmul : (q - 2) * η ≤ t := mul_le_mul_of_nonneg_right h2m1 hη₀.le
    nlinarith
  have ht_pos : 0 < t := by linarith
  let ξ_false : ℝ → ℝ := fun u ↦ if |u| ≤ 2 * (m : ℝ) * η then u + η else u
  let ξ_true : ℝ → ℝ := fun u ↦ if |u| ≤ 2 * (m : ℝ) * η then u - η else u
  have hξ_mem : ∀ u ∈ BiasInterval, ξ_false u ∈ BiasInterval ∧ ξ_true u ∈ BiasInterval :=
    fun u hu ↦ by
      dsimp [ξ_false, ξ_true]
      by_cases hle : |u| ≤ 2 * (m : ℝ) * η
      · simp only [hle, ↓reduceIte, mem_biasInterval_iff]
        have hu_abs := abs_le.mp hle
        have ht_quarter : t ≤ 1 / 4 := ht_le.trans hsqrt_le
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · simp [hle, hu]
  have hξ_dist : ∀ u ∈ BiasInterval, |ξ_false u - u| ≤ η ∧ |ξ_true u - u| ≤ η :=
    fun u _hu ↦ by
      dsimp [ξ_false, ξ_true]
      by_cases hle : |u| ≤ 2 * (m : ℝ) * η <;> simp [hle, abs_of_pos hη₀, hη₀.le]
  let gridPt (k : Fin (2 * m + 1)) : ℝ := (2 * ((k : ℕ) : ℝ) - 2 * (m : ℝ)) * η
  let U₁ : PMF ℝ := (uniformFinPMF (by omega : 1 ≤ 2 * m + 1)).map gridPt
  let U₂ : PMF ℝ :=
    (bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map (fun b : Bool ↦ if b then t else -t)
  have hden_pos : 0 < 2 * t ^ 2 + η := by positivity
  let p : ℝ := 2 * t ^ 2 / (2 * t ^ 2 + η)
  have hp₀ : 0 ≤ p := by positivity
  have hp₁ : p ≤ 1 := div_le_one_of_le₀ (by linarith) hden_pos.le
  let U : PMF ℝ := (bernoulliPMF p hp₀ hp₁).bind (fun b : Bool ↦ if b then U₁ else U₂)
  let S_U : Finset ℝ := Finset.univ.image gridPt ∪ {t, -t}
  have hgrid_abs : ∀ k : Fin (2 * m + 1), |gridPt k| ≤ 2 * (m : ℝ) * η := fun k ↦ by
    have hk_le : ((k : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have hk_lt : (k : ℕ) ≤ 2 * m := Nat.le_of_lt_succ k.2
      exact_mod_cast hk_lt
    have hk_nn : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg k
    dsimp [gridPt]
    rw [abs_mul, abs_of_pos hη₀]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hη₀.le
  have hS_sub : (S_U : Set ℝ) ⊆ BiasInterval := by
    intro u hu
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h1 | h2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      have habs := abs_le.mp (hgrid_abs k)
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [mem_biasInterval_iff]
      exact ⟨by linarith, by linarith⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rw [mem_biasInterval_iff]
      rcases h2 with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hU_supp : ∀ u ∉ S_U, U u = 0 := fun u hu ↦ by
    have hnot1 : ∀ k : Fin (2 * m + 1), u ≠ gridPt k := fun k hEq ↦
      hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hEq.symm⟩))
    have hnot_t : u ≠ t := fun hEq ↦
      hu (Finset.mem_union_right _ (by simp [hEq]))
    have hnot_nt : u ≠ -t := fun hEq ↦
      hu (Finset.mem_union_right _ (by simp [hEq]))
    have hU₁ : U₁ u = 0 := by
      dsimp [U₁]; rw [PMF.map_apply]; simp [hnot1]
    have hU₂ : U₂ u = 0 := by
      dsimp [U₂]; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp [hnot_t, hnot_nt]
    change (PMF.bind (bernoulliPMF p hp₀ hp₁) (fun b : Bool ↦ if b then U₁ else U₂)) u = 0
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp [hU₁, hU₂]
  refine ⟨U, S_U, ξ_false, ξ_true, hS_sub, hU_supp, hξ_mem, hξ_dist, fun F hF ↦ ?_⟩
  let F' : ℝ → ℝ := fun u ↦ clampBias (F (clampBias u))
  have hF'_eq : ∀ u ∈ BiasInterval, F' u = F u := fun u hu ↦ by
    dsimp [F']; rw [clampBias_eq_self hu, clampBias_eq_self (hF u hu)]
  have hF'_mem : ∀ u : ℝ, F' u ∈ BiasInterval := fun u ↦ clampBias_mem_biasInterval _
  let exc' : ℝ → ℝ := fun u ↦ oneDimSchemeOblExcess (clampBias u) ξ_false ξ_true F'
  have hexc'_bdd : ∀ u : ℝ, |exc' u| ≤ 2 := fun u ↦ by
    dsimp [exc', oneDimSchemeOblExcess, oneDimSchemeOblLoss]
    have hu := clampBias_mem_biasInterval u
    have h1 := hF'_mem (ξ_true (clampBias u))
    have h2 := hF'_mem (ξ_false (clampBias u))
    have hmin_ge : 0 ≤ min (1 / 2 - clampBias u) (1 / 2 + clampBias u) :=
      le_min (by linarith [hu.2]) (by linarith [hu.1])
    have hmin_le : min (1 / 2 - clampBias u) (1 / 2 + clampBias u) ≤ 1 :=
      (min_le_left _ _).trans (by linarith [hu.1])
    exact abs_le.mpr ⟨by nlinarith [hu.1, hu.2, h1.1, h1.2, h2.1, h2.2],
      by nlinarith [hu.1, hu.2, h1.1, h1.2, h2.1, h2.2]⟩
  have hexc_congr : pmfExpect U (fun u ↦ oneDimSchemeOblExcess u ξ_false ξ_true F) =
      pmfExpect U exc' := by
    refine pmfExpect_congr_of_support_subset hU_supp fun u hu ↦ ?_
    have hu_mem : u ∈ BiasInterval := hS_sub hu
    dsimp [exc', oneDimSchemeOblExcess, oneDimSchemeOblLoss]
    rw [clampBias_eq_self hu_mem, hF'_eq _ (hξ_mem u hu_mem).2, hF'_eq _ (hξ_mem u hu_mem).1]
  rw [hexc_congr]
  have hU_bind : pmfExpect U exc' = p * pmfExpect U₁ exc' + (1 - p) * pmfExpect U₂ exc' := by
    dsimp [U]
    rw [pmfExpect_bind _ _ (by norm_num : (0 : ℝ) ≤ 2) hexc'_bdd, pmfExpect_bernoulliPMF]
    simp
  have hU₁_ge : η * (F' t - F' (-t)) / (2 * t) ≤ pmfExpect U₁ exc' := by
    dsimp [U₁]
    rw [pmfExpect_map _ _ (by norm_num : (0 : ℝ) ≤ 2) hexc'_bdd, pmfExpect_uniformFinPMF]
    let a (k : ℕ) : ℝ := (2 * (k : ℝ) - 2 * (m : ℝ) - 1) * η
    have hpt : ∀ k : Fin (2 * m + 1),
        (F' (a ((k : ℕ) + 1)) - F' (a (k : ℕ))) / 2 ≤ (exc' ∘ gridPt) k := fun k ↦ by
      have hk_mem : gridPt k ∈ BiasInterval :=
        hS_sub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
      dsimp [Function.comp, exc']
      rw [clampBias_eq_self hk_mem]
      have hfalse_k : ξ_false (gridPt k) = gridPt k + η := by
        dsimp [ξ_false]; simp [hgrid_abs k]
      have htrue_k : ξ_true (gridPt k) = gridPt k - η := by
        dsimp [ξ_true]; simp [hgrid_abs k]
      have hadd_eq : gridPt k + η = a ((k : ℕ) + 1) := by
        dsimp [gridPt, a]; push_cast; ring
      have hsub_eq : gridPt k - η = a (k : ℕ) := by
        dsimp [gridPt, a]; ring
      have hge := oneDimSchemeOblExcess_ge_sub_div_two hfalse_k htrue_k
        (hF'_mem (gridPt k - η)) (hF'_mem (gridPt k + η))
      rwa [hadd_eq, hsub_eq] at hge
    have hsum_ge : ((2 * m + 1 : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin (2 * m + 1), (F' (a ((k : ℕ) + 1)) - F' (a (k : ℕ))) / 2 ≤
        ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (2 * m + 1), (exc' ∘ gridPt) k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k) (by positivity)
    refine le_trans ?_ hsum_ge
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (F' (a (k + 1)) - F' (a k)) / 2),
      ← Finset.sum_div, Finset.sum_range_sub (fun k ↦ F' (a k)) (2 * m + 1)]
    have ha_top : a (2 * m + 1) = t := by dsimp [a, t]; push_cast; ring
    have ha_bot : a 0 = -t := by dsimp [a, t]; push_cast; ring
    have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hcast_eq : ((2 * m + 1 : ℕ) : ℝ) * η = t := by dsimp [t]; push_cast; ring
    rw [ha_top, ha_bot, ← hcast_eq]
    field_simp
    exact le_rfl
  have hU₂_eq : pmfExpect U₂ exc' = t * (1 - (F' t - F' (-t))) := by
    dsimp [U₂]
    rw [pmfExpect_map _ _ (by norm_num : (0 : ℝ) ≤ 2) hexc'_bdd, pmfExpect_bernoulliPMF]
    dsimp [Function.comp, exc']
    have ht_mem : t ∈ BiasInterval :=
      hS_sub (Finset.mem_union_right _ (by simp))
    have hnt_mem : -t ∈ BiasInterval :=
      hS_sub (Finset.mem_union_right _ (by simp))
    have hnot_le_t : ¬(|t| ≤ 2 * (m : ℝ) * η) := by
      rw [abs_of_pos ht_pos]; dsimp [t]; linarith
    rw [clampBias_eq_self ht_mem, clampBias_eq_self hnt_mem,
      oneDimSchemeOblExcess_pos_fixed ht_pos.le
        (by dsimp [ξ_false]; simp [hnot_le_t])
        (by dsimp [ξ_true]; simp [hnot_le_t]),
      oneDimSchemeOblExcess_neg_fixed ht_pos.le
        (by dsimp [ξ_false]; simp [hnot_le_t])
        (by dsimp [ξ_true]; simp [hnot_le_t])]
    ring
  have hcomb : p * (η * (F' t - F' (-t)) / (2 * t)) +
      (1 - p) * (t * (1 - (F' t - F' (-t)))) = η * t / (2 * t ^ 2 + η) := by
    dsimp [p]
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hden_ne : 2 * t ^ 2 + η ≠ 0 := hden_pos.ne'
    field_simp
    ring
  have hbound : √η / 4 ≤ η * t / (2 * t ^ 2 + η) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have h1 : 2 * t ^ 2 ≤ 2 * t * √η := by nlinarith
    have h2 : η ≤ 2 * t * √η := by nlinarith
    nlinarith
  calc √η / 4
    _ ≤ η * t / (2 * t ^ 2 + η) := hbound
    _ = p * (η * (F' t - F' (-t)) / (2 * t)) + (1 - p) * pmfExpect U₂ exc' := by
        rw [hU₂_eq, hcomb]
    _ ≤ p * pmfExpect U₁ exc' + (1 - p) * pmfExpect U₂ exc' :=
        add_le_add (mul_le_mul_of_nonneg_left hU₁_ge hp₀) le_rfl
    _ = pmfExpect U exc' := hU_bind.symm

/-- **One-dimensional lower bound**: for any poisoning budget $\eta \in (0, 1)$, there exist a
finite-support distribution $\mathcal{U}$ on `BiasInterval` ($[-1/2, 1/2]$) and a 1D poisoning
scheme $(\xi_{\mathrm{false}}, \xi_{\mathrm{true}})$ mapping `BiasInterval` to itself with budget
$\eta$ such that for every function $F : \mathbb{R} \to \mathbb{R}$ mapping `BiasInterval` to
`BiasInterval`,
$\mathbb{E}_{u \sim \mathcal{U}}[\mathtt{excess}_{u, \xi}^{\mathtt{obl}}(F)] \ge
\frac{\sqrt{\eta}}{16}$. -/
theorem exists_oneDim_poisoningScheme_expected_excess_ge {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ (U : PMF ℝ) (S_U : Finset ℝ) (ξ_false ξ_true : ℝ → ℝ),
      (S_U : Set ℝ) ⊆ BiasInterval ∧ (∀ u ∉ S_U, U u = 0) ∧
      (∀ u ∈ BiasInterval, ξ_false u ∈ BiasInterval ∧ ξ_true u ∈ BiasInterval) ∧
      (∀ u ∈ BiasInterval, |ξ_false u - u| ≤ η ∧ |ξ_true u - u| ≤ η) ∧
      ∀ F : ℝ → ℝ, (∀ u ∈ BiasInterval, F u ∈ BiasInterval) →
        √η / 16 ≤ pmfExpect U (fun u ↦ oneDimSchemeOblExcess u ξ_false ξ_true F) := by
  by_cases hle : η ≤ 1 / 16
  · obtain ⟨U, S_U, ξ_false, ξ_true, hS, hsupp, hmem, hdist, hge⟩ :=
      exists_oneDim_poisoningScheme_of_le_inv_16 hη₀ hle
    refine ⟨U, S_U, ξ_false, ξ_true, hS, hsupp, hmem, hdist, fun F hF ↦ ?_⟩
    have hsqrt_pos : 0 < √η := Real.sqrt_pos.mpr hη₀
    exact (by linarith : √η / 16 ≤ √η / 4).trans (hge F hF)
  · obtain ⟨U, S_U, ξ_false, ξ_true, hS, hsupp, hmem, hdist, hge⟩ :=
      exists_oneDim_poisoningScheme_of_le_inv_16 (η := 1 / 16) (by norm_num) le_rfl
    refine ⟨U, S_U, ξ_false, ξ_true, hS, hsupp, hmem,
      fun u hu ↦ ⟨(hdist u hu).1.trans (by linarith), (hdist u hu).2.trans (by linarith)⟩,
      fun F hF ↦ ?_⟩
    have h16 : √(1 / 16 : ℝ) / 4 = 1 / 16 := by
      have hsq : √(1 / 16 : ℝ) = 1 / 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
      linarith
    have hsqrt_le_one : √η ≤ 1 := by
      have h := Real.sqrt_le_sqrt hη₁.le
      rwa [Real.sqrt_one] at h
    exact (by linarith : √η / 16 ≤ √(1 / 16 : ℝ) / 4).trans (hge F hF)

end Papers.arxiv_2506_03075
