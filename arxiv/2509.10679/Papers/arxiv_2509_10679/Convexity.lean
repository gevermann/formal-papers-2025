module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2509_10679.CliqueCone

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible Region Convexity and Asymptotic Inverse Problem Curves

This module formalizes Section 4 (admissible parameter regions, monotonicity of
$\varphi_{\ell,n}(x,y)$, discrete and piecewise-linear convexity of $g(\kappa)$, and endpoint
maximization) and Section 5 ($\nu_q(G)$, $\mathfrak{s}_q(\alpha)$, $\mathfrak{d}_q(\alpha)$,
$M(q)$, and the algebraic reduction for Theorem 5.1) from Peter Keevash and Peleg Michaeli,
*"A generalised Ramsey–Turán problem for matchings"* (`arXiv:2509.10679v1`), under standard
Lean axioms.

## Source correspondence

* `monomatch.tex:2535-2625` (`\label{cl:A}`, `\label{cl:g:convex}`): Section 4 admissible sets
  `Papers.«arxiv-2509.10679».admissibleRegion`, `Papers.«arxiv-2509.10679».admissibleUpperRegion`,
  `Papers.«arxiv-2509.10679».boundaryG`, and `Papers.«arxiv-2509.10679».claim_boundaryG_convexOn`.
* `monomatch.tex:2628-2664` (`\label{thm:l=2:asymp}`): Section 5 inverse problem curves
  `Papers.«arxiv-2509.10679».guaranteedMonoMatching`, `Papers.«arxiv-2509.10679».sparseAsymp`,
  `Papers.«arxiv-2509.10679».denseAsymp`, `Papers.«arxiv-2509.10679».crossoverDensity`, and
  `Papers.«arxiv-2509.10679».asymp_lower_bound_of_phi_two_bound`.
* Claim 4.1 (`monomatch.tex:2547-2562`): `counterexample_claim_A_five` and the general/repaired
  bounds `min_le_matchingTargetExcess_of_mem_admissibleRegion`,
  `claim_admissible_subset_of_two_mul_le`, and `claim_admissible_subset` document the small-$n$
  boundary; see `Papers/arxiv-2509.10679/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph Filter
open scoped BigOperators Topology

/-! ### Section 4: Admissible Parameter Regions and Claim 4.1 -/

/-- The admissible clique-cone parameter set $\mathcal{A}$ (`monomatch.tex:2540-2541`). -/
def admissibleRegion (n : ℕ) {q : ℕ} (t : Fin q → ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 + p.2 ≤ n ∧ 1 ≤ p.1 ∧ p.1 ≤ 2 * matchingTargetMax t - 1 ∧
    ¬ (cliqueConeGraph n p.1 p.2).IsEdgeRamsey (matchingTargetFam t)}
theorem admissibleRegion_def (n : ℕ) {q : ℕ} (t : Fin q → ℕ) :
    admissibleRegion n t = {p | p.1 + p.2 ≤ n ∧ 1 ≤ p.1 ∧ p.1 ≤ 2 * matchingTargetMax t - 1 ∧
      ¬ (cliqueConeGraph n p.1 p.2).IsEdgeRamsey (matchingTargetFam t)} := by
  rw [admissibleRegion]
@[simp, grind =] theorem mem_admissibleRegion {n q : ℕ} {t : Fin q → ℕ} {p : ℕ × ℕ} :
    p ∈ admissibleRegion n t ↔ p.1 + p.2 ≤ n ∧ 1 ≤ p.1 ∧ p.1 ≤ 2 * matchingTargetMax t - 1 ∧
      ¬ (cliqueConeGraph n p.1 p.2).IsEdgeRamsey (matchingTargetFam t) := by
  rw [admissibleRegion]; rfl

/-- The upper-region superset $\mathcal{A}_0$ (`monomatch.tex:2550-2552`). -/
def admissibleUpperRegion {q : ℕ} (t : Fin q → ℕ) : Set (ℕ × ℕ) :=
  {p | p.2 + p.1 / 2 ≤ matchingTargetExcess t}
theorem admissibleUpperRegion_def {q : ℕ} (t : Fin q → ℕ) :
    admissibleUpperRegion t = {p | p.2 + p.1 / 2 ≤ matchingTargetExcess t} := by
  rw [admissibleUpperRegion]
@[simp, grind =] theorem mem_admissibleUpperRegion {q : ℕ} {t : Fin q → ℕ} {p : ℕ × ℕ} :
    p ∈ admissibleUpperRegion t ↔ p.2 + p.1 / 2 ≤ matchingTargetExcess t := by
  rw [admissibleUpperRegion]; rfl

theorem mem_admissibleUpperRegion_iff_int {q : ℕ} {t : Fin q → ℕ} {p : ℕ × ℕ} :
    p ∈ admissibleUpperRegion t ↔
      (p.2 : ℤ) ≤ (matchingTargetExcess t : ℤ) - ((p.1 / 2 : ℕ) : ℤ) := by
  rw [mem_admissibleUpperRegion]; omega

theorem sparse_mem_admissibleUpperRegion {q : ℕ} (t : Fin q → ℕ) :
    (1, matchingTargetExcess t) ∈ admissibleUpperRegion t := by
  rw [mem_admissibleUpperRegion]; omega

theorem sparse_mem_admissibleRegion {q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hn : matchingTargetMax t + matchingTargetExcess t ≤ n) :
    (1, matchingTargetExcess t) ∈ admissibleRegion n t := by
  have := one_le_matchingTargetMax hq ht
  exact mem_admissibleRegion.mpr
    ⟨by omega, le_rfl, by omega, not_isEdgeRamsey_cliqueConeGraph_sparse hq ht (by omega)⟩

theorem dense_mem_admissibleUpperRegion {q : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i) :
    (2 * matchingTargetMax t - 1, matchingTargetExcess t + 1 - matchingTargetMax t) ∈
      admissibleUpperRegion t := by
  have := one_le_matchingTargetMax hq ht
  have := matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  rw [mem_admissibleUpperRegion]; omega

theorem dense_mem_admissibleRegion {q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hn : matchingTargetMax t + matchingTargetExcess t ≤ n) :
    (2 * matchingTargetMax t - 1, matchingTargetExcess t + 1 - matchingTargetMax t) ∈
      admissibleRegion n t := by
  have := one_le_matchingTargetMax hq ht
  have := matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  exact mem_admissibleRegion.mpr
    ⟨by omega, by omega, le_rfl, not_isEdgeRamsey_cliqueConeGraph_dense hq ht hn⟩

/-- Subadditivity of $\nu(G)$ under a finite multi-colouring $G = \bigsqcup_i c_i$. -/
theorem IsMultiColoring.maxMatchingSize_le_sum {V κ : Type*} [Fintype V] [Fintype κ]
    {G : SimpleGraph V} {c : κ → SimpleGraph V} (hc : IsMultiColoring G c) :
    G.maxMatchingSize ≤ ∑ i : κ, (c i).maxMatchingSize := by
  classical
  rw [maxMatchingSize_le_iff]; intro M hM
  by_cases hMe : M = ∅; · subst hMe; simp
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hMe
  have hex : ∀ e ∈ M, ∃ i : κ, e ∈ (c i).edgeSet := fun e he ↦ by
    have heG : e ∈ G.edgeSet := hM.1 he
    induction e using Sym2.ind with
    | _ u v => exact ((isMultiColoring_iff_adj.mp hc) u v).mp heG
  obtain ⟨i₀, _⟩ := hex e₀ he₀
  let col : Sym2 V → κ := fun e ↦
    if h : ∃ i : κ, e ∈ (c i).edgeSet then Classical.choose h else i₀
  rw [show M.card = ∑ i : κ, (M.filter fun e ↦ col e = i).card by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := col) (s := M) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun i _ ↦ IsMatchingSet.card_le_maxMatchingSize ?_
  rw [isMatchingSet_iff]; refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦
    hM.2 (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1 hne⟩
  obtain ⟨heM, hcol⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
  have hspec : e ∈ (c (col e)).edgeSet := by
    dsimp only [col]; split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd (hex e heM) h
  rwa [hcol] at hspec

/-- Exact general Claim 4.1 bound: $(x, y) \in \mathcal{A} \implies
\min(y + \lfloor x / 2 \rfloor, \lfloor n / 2 \rfloor) \le \Lambda_{\mathbf{t}}$. -/
theorem min_le_matchingTargetExcess_of_mem_admissibleRegion {q n : ℕ} (hq : 1 ≤ q)
    {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i) {p : ℕ × ℕ} (hp : p ∈ admissibleRegion n t) :
    min (p.2 + p.1 / 2) (n / 2) ≤ matchingTargetExcess t := by
  obtain ⟨hxy, _, _, hnotR⟩ := mem_admissibleRegion.mp hp
  obtain ⟨c, hc, hle⟩ := (not_isEdgeRamsey_matchingTargetFam_iff hq ht).mp hnotR
  rw [← maxMatchingSize_cliqueConeGraph hxy, matchingTargetExcess_def]
  exact hc.maxMatchingSize_le_sum.trans (Finset.sum_le_sum fun i _ ↦ hle i)

/-- Repaired Claim 4.1 (pointwise): $2(y + \lfloor x/2 \rfloor) \le n$ gives $\mathcal{A}_0$. -/
theorem claim_admissible_subset_of_two_mul_le {q n : ℕ} (hq : 1 ≤ q)
    {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i) {p : ℕ × ℕ} (hp : p ∈ admissibleRegion n t)
    (h2 : 2 * (p.2 + p.1 / 2) ≤ n) : p ∈ admissibleUpperRegion t := by
  have := min_le_matchingTargetExcess_of_mem_admissibleRegion hq ht hp
  rw [mem_admissibleUpperRegion]; omega

/-- Repaired Claim 4.1 (uniform): $n \ge 2\Lambda_{\mathbf{t}} + 2 \implies
\mathcal{A} \subseteq \mathcal{A}_0$. -/
theorem claim_admissible_subset {q n : ℕ} (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hn : 2 * matchingTargetExcess t + 2 ≤ n) :
    admissibleRegion n t ⊆ admissibleUpperRegion t := fun _ hp ↦ by
  have := min_le_matchingTargetExcess_of_mem_admissibleRegion hq ht hp
  rw [mem_admissibleUpperRegion]; omega

/-- Counterexample to unguarded Claim 4.1 (`monomatch.tex:2547-2562`) at $q = 1, n = 5$. -/
theorem counterexample_claim_A_five :
    let t : Fin 1 → ℕ := fun _ ↦ 3
    max 2 (matchingTargetMax t + matchingTargetExcess t) ≤ 5 ∧
      (2, 2) ∈ admissibleRegion 5 t ∧ (2, 2) ∉ admissibleUpperRegion t := by
  dsimp only
  have hmax : matchingTargetMax (fun _ : Fin 1 ↦ 3) = 3 := matchingTargetMax_fin_one 3
  have hexcess : matchingTargetExcess (fun _ : Fin 1 ↦ 3) = 2 := matchingTargetExcess_fin_one 3
  refine ⟨by omega, ?_, by rw [mem_admissibleUpperRegion, hexcess]; omega⟩
  rw [mem_admissibleRegion, hmax]; refine ⟨by omega, by omega, by omega,
    (not_isEdgeRamsey_matchingTargetFam_iff (le_refl 1) (fun _ ↦ by omega)).mpr
      ⟨fun _ ↦ cliqueConeGraph 5 2 2, by simp [isMultiColoring_iff], fun _ ↦ ?_⟩⟩
  rw [maxMatchingSize_cliqueConeGraph (by omega)]; omega

/-! ### Monotonicity of $\varphi_{\ell,n}$, Boundary Function $g(\kappa)$, and Claim 4.2 -/

private lemma cliqueConePhi_le_succ_left {ℓ n x y : ℕ} (hℓ : 1 ≤ ℓ) (hxy : x + 1 + y ≤ n) :
    cliqueConePhi ℓ n x y ≤ cliqueConePhi ℓ n (x + 1) y := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [cliqueConePhi_def, cliqueConePhi_def, show x + 1 + y = (x + y) + 1 by omega,
    Nat.choose_succ_succ, show n - x - y = (n - (x + 1) - y) + 1 by omega]
  simp only [Nat.add_sub_cancel]; linarith [Nat.choose_le_choose m (by omega : y ≤ x + y)]

private lemma cliqueConePhi_le_succ_right {ℓ n x y : ℕ} (hℓ : 1 ≤ ℓ) (hxy : x + (y + 1) ≤ n) :
    cliqueConePhi ℓ n x y ≤ cliqueConePhi ℓ n x (y + 1) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · rw [cliqueConePhi_def, cliqueConePhi_def]
    simp only [Nat.sub_self, Nat.choose_one_right, Nat.choose_zero_right, one_mul]; omega
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    rw [cliqueConePhi_def, cliqueConePhi_def, show x + (y + 1) = (x + y) + 1 by omega,
      show m + 2 - 1 = m + 1 from rfl, Nat.choose_succ_succ, Nat.choose_succ_succ,
      show n - x - y = (n - x - (y + 1)) + 1 by omega]
    nlinarith [Nat.choose_le_choose (m + 1) (by omega : y ≤ x + y)]

/-- Monotonicity of $\varphi_{\ell,n}(x, y)$ in both $x$ and $y$ for $\ell \ge 1$. -/
theorem cliqueConePhi_mono {ℓ n x₁ x₂ y₁ y₂ : ℕ} (hℓ : 1 ≤ ℓ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hxy₂ : x₂ + y₂ ≤ n) :
    cliqueConePhi ℓ n x₁ y₁ ≤ cliqueConePhi ℓ n x₂ y₂ := by
  have hx_step : ∀ {b : ℕ}, x₁ ≤ b → b + y₁ ≤ n →
      cliqueConePhi ℓ n x₁ y₁ ≤ cliqueConePhi ℓ n b y₁ := fun hb hbn ↦ by
    induction hb with
    | refl => exact le_rfl
    | @step k _ ih => exact (ih (by omega)).trans (cliqueConePhi_le_succ_left hℓ (by omega))
  have hy_step : ∀ {b : ℕ}, y₁ ≤ b → x₂ + b ≤ n →
      cliqueConePhi ℓ n x₂ y₁ ≤ cliqueConePhi ℓ n x₂ b := fun hb hbn ↦ by
    induction hb with
    | refl => exact le_rfl
    | @step k _ ih => exact (ih (by omega)).trans (cliqueConePhi_le_succ_right hℓ (by omega))
  exact (hx_step hx (by omega)).trans (hy_step hy hxy₂)

/-- Odd-clique boundary function $g(\kappa) = \varphi_{\ell,n}(2\kappa + 1, \Lambda - \kappa)$. -/
def boundaryG (ℓ n Λ κ : ℕ) : ℕ := cliqueConePhi ℓ n (2 * κ + 1) (Λ - κ)
theorem boundaryG_def (ℓ n Λ κ : ℕ) :
    boundaryG ℓ n Λ κ = cliqueConePhi ℓ n (2 * κ + 1) (Λ - κ) := by rw [boundaryG]
@[simp, grind =] theorem boundaryG_apply (ℓ n Λ κ : ℕ) :
    boundaryG ℓ n Λ κ = cliqueConePhi ℓ n (2 * κ + 1) (Λ - κ) := by rw [boundaryG]

/-- Discrete forward difference $\Delta g(\kappa) = g(\kappa + 1) - g(\kappa)$ in $\mathbb{Z}$. -/
def deltaBoundaryG (ℓ n Λ κ : ℕ) : ℤ := (boundaryG ℓ n Λ (κ + 1) : ℤ) - (boundaryG ℓ n Λ κ : ℤ)
theorem deltaBoundaryG_def (ℓ n Λ κ : ℕ) :
    deltaBoundaryG ℓ n Λ κ = (boundaryG ℓ n Λ (κ + 1) : ℤ) - (boundaryG ℓ n Λ κ : ℤ) := by
  rw [deltaBoundaryG]
@[simp, grind =] theorem deltaBoundaryG_apply (ℓ n Λ κ : ℕ) :
    deltaBoundaryG ℓ n Λ κ = (boundaryG ℓ n Λ (κ + 1) : ℤ) - (boundaryG ℓ n Λ κ : ℤ) := by
  rw [deltaBoundaryG]

/-- Exact binomial decomposition of $\Delta g(\kappa)$ (`monomatch.tex:2598-2603`). -/
theorem deltaBoundaryG_eq {ℓ n Λ κ : ℕ} (hℓ : 2 ≤ ℓ) (hκΛ : κ + 1 ≤ Λ) (hn : κ + 2 + Λ ≤ n) :
    deltaBoundaryG ℓ n Λ κ = ((κ + 1 + Λ).choose (ℓ - 1) : ℤ) -
      (((Λ - κ - 1).choose (ℓ - 2) : ℤ) * ((n - κ - 1 - Λ : ℕ) : ℤ) +
        ((Λ - κ - 1).choose (ℓ - 1) : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  rw [deltaBoundaryG_def, boundaryG_def, boundaryG_def, cliqueConePhi_def, cliqueConePhi_def,
    show n - (2 * (κ + 1) + 1) - (Λ - (κ + 1)) = n - κ - 2 - Λ by omega,
    show n - (2 * κ + 1) - (Λ - κ) = (n - κ - 2 - Λ) + 1 by omega,
    show 2 * (κ + 1) + 1 + (Λ - (κ + 1)) = (κ + 1 + Λ) + 1 by omega,
    show 2 * κ + 1 + (Λ - κ) = κ + 1 + Λ by omega,
    show Λ - (κ + 1) = Λ - κ - 1 by omega,
    show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl,
    Nat.choose_succ_succ (κ + 1 + Λ) (m + 1), show Λ - κ = (Λ - κ - 1) + 1 by omega,
    Nat.choose_succ_succ (Λ - κ - 1) m, show n - κ - 1 - Λ = (n - κ - 2 - Λ) + 1 by omega]
  push_cast; ring

/-- Monotonicity of $\Delta g(\kappa)$ for $0 \le \kappa_1 \le \kappa_2 \le M - 2$. -/
theorem deltaBoundaryG_mono {ℓ n Λ M κ₁ κ₂ : ℕ} (hℓ : 2 ≤ ℓ) (hκ : κ₁ ≤ κ₂)
    (hκ₂M : κ₂ + 2 ≤ M) (hMΛ : M - 1 ≤ Λ) (hMn : M + Λ ≤ n) :
    deltaBoundaryG ℓ n Λ κ₁ ≤ deltaBoundaryG ℓ n Λ κ₂ := by
  rw [deltaBoundaryG_eq hℓ (by omega) (by omega), deltaBoundaryG_eq hℓ (by omega) (by omega)]
  have hAz := Int.ofNat_le.mpr (Nat.choose_le_choose (ℓ - 1) (by omega : κ₁ + 1 + Λ ≤ κ₂ + 1 + Λ))
  have hBCz : (((Λ - κ₂ - 1).choose (ℓ - 2) : ℤ) * ((n - κ₂ - 1 - Λ : ℕ) : ℤ)) ≤
      (((Λ - κ₁ - 1).choose (ℓ - 2) : ℤ) * ((n - κ₁ - 1 - Λ : ℕ) : ℤ)) := by
    exact_mod_cast Nat.mul_le_mul (Nat.choose_le_choose (ℓ - 2) (by omega)) (by omega)
  have hDz := Int.ofNat_le.mpr (Nat.choose_le_choose (ℓ - 1) (by omega : Λ - κ₂ - 1 ≤ Λ - κ₁ - 1))
  linarith

/-- **Claim 4.2 (discrete convexity)** on $\mathbb{N} \cap [0, \|\mathbf{t}\|_\infty - 1]$. -/
theorem claim_boundaryG_discrete_convex {ℓ q n κ : ℕ} (hℓ : 2 ≤ ℓ) {t : Fin q → ℕ}
    (hκ : κ + 2 ≤ matchingTargetMax t - 1) (hq : 1 ≤ q)
    (hn : matchingTargetMax t + matchingTargetExcess t ≤ n) :
    2 * boundaryG ℓ n (matchingTargetExcess t) (κ + 1) ≤
      boundaryG ℓ n (matchingTargetExcess t) κ +
        boundaryG ℓ n (matchingTargetExcess t) (κ + 2) := by
  have hMΛ := matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  have hmono := deltaBoundaryG_mono (ℓ := ℓ) (n := n) (Λ := matchingTargetExcess t)
    (M := matchingTargetMax t) (κ₁ := κ) (κ₂ := κ + 1) hℓ (by omega) (by omega) hMΛ hn
  rw [deltaBoundaryG_def, deltaBoundaryG_def, show κ + 1 + 1 = κ + 2 by omega] at hmono; omega

/-- Piecewise-linear interpolation of $g(\kappa)$ on $\mathbb{R}$. -/
noncomputable def boundaryGPiecewiseLinear (ℓ n Λ : ℕ) (u : ℝ) : ℝ :=
  (boundaryG ℓ n Λ ⌊u⌋₊ : ℝ) + (u - (⌊u⌋₊ : ℝ)) * (deltaBoundaryG ℓ n Λ ⌊u⌋₊ : ℝ)
theorem boundaryGPiecewiseLinear_def (ℓ n Λ : ℕ) (u : ℝ) :
    boundaryGPiecewiseLinear ℓ n Λ u =
      (boundaryG ℓ n Λ ⌊u⌋₊ : ℝ) + (u - (⌊u⌋₊ : ℝ)) * (deltaBoundaryG ℓ n Λ ⌊u⌋₊ : ℝ) := by
  rw [boundaryGPiecewiseLinear]
@[simp, grind =] theorem boundaryGPiecewiseLinear_natCast (ℓ n Λ κ : ℕ) :
    boundaryGPiecewiseLinear ℓ n Λ (κ : ℝ) = (boundaryG ℓ n Λ κ : ℝ) := by
  rw [boundaryGPiecewiseLinear_def, Nat.floor_natCast]; ring

private lemma boundaryG_sub_eq_sum_delta {ℓ n Λ a b : ℕ} (hab : a ≤ b) :
    (boundaryG ℓ n Λ b : ℝ) - (boundaryG ℓ n Λ a : ℝ) =
      ∑ m ∈ Finset.Ico a b, (deltaBoundaryG ℓ n Λ m : ℝ) := by
  induction hab with
  | refl => simp
  | @step k hk ih => rw [Finset.sum_Ico_succ_top hk, ← ih, deltaBoundaryG_def]; push_cast; ring

private lemma boundaryGPiecewiseLinear_eq_on_unit {ℓ n Λ k : ℕ} {u : ℝ}
    (hu0 : (k : ℝ) ≤ u) (hu1 : u ≤ (k : ℝ) + 1) :
    boundaryGPiecewiseLinear ℓ n Λ u =
      (boundaryG ℓ n Λ k : ℝ) + (u - (k : ℝ)) * (deltaBoundaryG ℓ n Λ k : ℝ) := by
  rcases eq_or_lt_of_le hu1 with rfl | hlt
  · rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
      boundaryGPiecewiseLinear_natCast, deltaBoundaryG_def]; push_cast; ring
  · rw [boundaryGPiecewiseLinear_def,
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hu0)).mpr ⟨hu0, hlt⟩]

private lemma exists_unit_piece_on_Icc {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (N : ℝ)) : ∃ i < N, (i : ℝ) ≤ u ∧ u ≤ (i : ℝ) + 1 := by
  by_cases hfl : ⌊u⌋₊ < N
  · exact ⟨⌊u⌋₊, hfl, Nat.floor_le hu.1, (Nat.lt_floor_add_one u).le⟩
  · refine ⟨N - 1, by omega, le_trans (by exact_mod_cast (show N - 1 ≤ ⌊u⌋₊ by omega))
      (Nat.floor_le hu.1), ?_⟩
    rw [Nat.cast_sub hN]; push_cast; linarith [hu.2]

private lemma affine_piece_le_boundaryGPiecewiseLinear {ℓ n Λ M N j : ℕ} (hℓ : 2 ≤ ℓ)
    (hNM : N + 1 ≤ M) (hMΛ : M - 1 ≤ Λ) (hMn : M + Λ ≤ n) (hj : j < N)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (N : ℝ)) :
    (boundaryG ℓ n Λ j : ℝ) + (u - (j : ℝ)) * (deltaBoundaryG ℓ n Λ j : ℝ) ≤
      boundaryGPiecewiseLinear ℓ n Λ u := by
  obtain ⟨i, hiN, hui0, hui1⟩ := exists_unit_piece_on_Icc (by omega) hu
  rw [boundaryGPiecewiseLinear_eq_on_unit hui0 hui1]
  have hslope : ∀ ⦃a b : ℕ⦄, a ≤ b → b < N →
      (deltaBoundaryG ℓ n Λ a : ℝ) ≤ (deltaBoundaryG ℓ n Λ b : ℝ) := fun a b hab hbN ↦ by
    exact_mod_cast deltaBoundaryG_mono hℓ hab (by omega) hMΛ hMn
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hsum_eq := boundaryG_sub_eq_sum_delta (ℓ := ℓ) (n := n) (Λ := Λ) hji.le
    have hsum_ge : ((i : ℝ) - (j : ℝ)) * (deltaBoundaryG ℓ n Λ j : ℝ) ≤
        ∑ m ∈ Finset.Ico j i, (deltaBoundaryG ℓ n Λ m : ℝ) := by
      rw [show ((i : ℝ) - (j : ℝ)) * (deltaBoundaryG ℓ n Λ j : ℝ) =
        ∑ _m ∈ Finset.Ico j i, (deltaBoundaryG ℓ n Λ j : ℝ) by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hji.le]]
      exact Finset.sum_le_sum fun m hm ↦
        hslope (Finset.mem_Ico.mp hm).1 ((Finset.mem_Ico.mp hm).2.trans hiN)
    nlinarith [hslope hji.le hiN]
  · exact le_rfl
  · have hsum_eq := boundaryG_sub_eq_sum_delta (ℓ := ℓ) (n := n) (Λ := Λ) hij.le
    have hsplit : ∑ m ∈ Finset.Ico i j, (deltaBoundaryG ℓ n Λ m : ℝ) =
        (deltaBoundaryG ℓ n Λ i : ℝ) +
          ∑ m ∈ Finset.Ico (i + 1) j, (deltaBoundaryG ℓ n Λ m : ℝ) := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ i) hij]; simp
    have hsum_le : ∑ m ∈ Finset.Ico (i + 1) j, (deltaBoundaryG ℓ n Λ m : ℝ) ≤
        ((j : ℝ) - ((i : ℝ) + 1)) * (deltaBoundaryG ℓ n Λ j : ℝ) := by
      rw [show ((j : ℝ) - ((i : ℝ) + 1)) * (deltaBoundaryG ℓ n Λ j : ℝ) =
        ∑ _m ∈ Finset.Ico (i + 1) j, (deltaBoundaryG ℓ n Λ j : ℝ) by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij]; push_cast; rfl]
      exact Finset.sum_le_sum fun m hm ↦ hslope (Finset.mem_Ico.mp hm).2.le hj
    nlinarith [hslope hij.le hj]

/-- **Claim 4.2 (continuous piecewise-linear convexity)** on $[0, \|\mathbf{t}\|_\infty - 1]$. -/
theorem claim_boundaryG_convexOn {ℓ q n : ℕ} (hℓ : 2 ≤ ℓ) {t : Fin q → ℕ}
    (hq : 1 ≤ q) (ht : ∀ i, 1 ≤ t i) (hn : matchingTargetMax t + matchingTargetExcess t ≤ n) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) ((matchingTargetMax t - 1 : ℕ) : ℝ))
      (boundaryGPiecewiseLinear ℓ n (matchingTargetExcess t)) := by
  set M := matchingTargetMax t; set Λ := matchingTargetExcess t; set N := M - 1
  have hM1 := one_le_matchingTargetMax hq ht
  have hMΛ := matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  by_cases hN0 : N = 0
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨le_antisymm (by simpa [hN0] using hx.2) hx.1,
      le_antisymm (by simpa [hN0] using hy.2) hy.1⟩
    simp only [smul_eq_mul, mul_zero, add_zero]; exact le_of_eq (by rw [← add_mul, hab, one_mul])
  · obtain ⟨j, hjN, hzj0, hzj1⟩ :=
      exists_unit_piece_on_Icc (by omega) ((convex_Icc _ _) hx hy ha hb hab)
    have hfz := boundaryGPiecewiseLinear_eq_on_unit (ℓ := ℓ) (n := n) (Λ := Λ) hzj0 hzj1
    have hfx := affine_piece_le_boundaryGPiecewiseLinear hℓ (M := M) (by omega) hMΛ hn hjN hx
    have hfy := affine_piece_le_boundaryGPiecewiseLinear hℓ (M := M) (by omega) hMΛ hn hjN hy
    simp only [smul_eq_mul] at hfz ⊢
    rw [hfz, show (boundaryG ℓ n Λ j : ℝ) +
          (a * x + b * y - (j : ℝ)) * (deltaBoundaryG ℓ n Λ j : ℝ) =
        (1 - a - b) * ((boundaryG ℓ n Λ j : ℝ) - (j : ℝ) * (deltaBoundaryG ℓ n Λ j : ℝ)) +
          a * ((boundaryG ℓ n Λ j : ℝ) + (x - (j : ℝ)) * (deltaBoundaryG ℓ n Λ j : ℝ)) +
          b * ((boundaryG ℓ n Λ j : ℝ) + (y - (j : ℝ)) * (deltaBoundaryG ℓ n Λ j : ℝ)) by ring,
      show 1 - a - b = 0 by linarith, zero_mul, zero_add]
    linarith [mul_le_mul_of_nonneg_left hfx ha, mul_le_mul_of_nonneg_left hfy hb]

/-- Endpoint maximization $g(\kappa) \le \max\{g(0), g(\|\mathbf{t}\|_\infty - 1)\}$. -/
theorem boundaryG_le_max_endpoints {ℓ q n κ : ℕ} (hℓ : 2 ≤ ℓ) {t : Fin q → ℕ}
    (hq : 1 ≤ q) (ht : ∀ i, 1 ≤ t i) (hn : matchingTargetMax t + matchingTargetExcess t ≤ n)
    (hκ : κ ≤ matchingTargetMax t - 1) :
    boundaryG ℓ n (matchingTargetExcess t) κ ≤
      max (cliqueConePhi ℓ n 1 (matchingTargetExcess t))
        (cliqueConePhi ℓ n (2 * matchingTargetMax t - 1)
          (matchingTargetExcess t + 1 - matchingTargetMax t)) := by
  set M := matchingTargetMax t; set Λ := matchingTargetExcess t; set N := M - 1
  have hM1 := one_le_matchingTargetMax hq ht
  have hMΛ := matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  rw [← (by simp : boundaryG ℓ n Λ 0 = cliqueConePhi ℓ n 1 Λ),
    ← (by rw [boundaryG_def]; congr 1 <;> omega :
      boundaryG ℓ n Λ N = cliqueConePhi ℓ n (2 * M - 1) (Λ + 1 - M))]
  by_cases hκN : κ = N; · rw [hκN]; exact le_max_right _ _
  by_cases hsign : deltaBoundaryG ℓ n Λ κ ≤ 0
  · refine le_max_of_le_left (Nat.cast_le (α := ℝ).mp ?_)
    have hsum := boundaryG_sub_eq_sum_delta (ℓ := ℓ) (n := n) (Λ := Λ) (Nat.zero_le κ)
    have hnp : ∑ m ∈ Finset.Ico 0 κ, (deltaBoundaryG ℓ n Λ m : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun m hm ↦ by
        exact_mod_cast (deltaBoundaryG_mono (Λ := Λ) hℓ (Finset.mem_Ico.mp hm).2.le (by omega)
          hMΛ hn).trans hsign
    linarith
  · refine le_max_of_le_right (Nat.cast_le (α := ℝ).mp ?_)
    have hsum := boundaryG_sub_eq_sum_delta (ℓ := ℓ) (n := n) (Λ := Λ) hκ
    have hpos : 0 ≤ deltaBoundaryG ℓ n Λ κ := (not_le.mp hsign).le
    have hnn : 0 ≤ ∑ m ∈ Finset.Ico κ N, (deltaBoundaryG ℓ n Λ m : ℝ) :=
      Finset.sum_nonneg fun m hm ↦ by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
        exact_mod_cast hpos.trans (deltaBoundaryG_mono (Λ := Λ) hℓ hm1 (by omega) hMΛ hn)
    linarith

/-- Maximization of $\varphi_{\ell,n}$ over $\mathcal{A}_0$ (`monomatch.tex:2617-2623`). -/
theorem cliqueConePhi_le_max_of_mem_admissibleUpperRegion {ℓ q n x y : ℕ} (hℓ : 2 ≤ ℓ)
    {t : Fin q → ℕ} (hq : 1 ≤ q) (ht : ∀ i, 1 ≤ t i)
    (hn : matchingTargetMax t + matchingTargetExcess t ≤ n) (hx1 : 1 ≤ x)
    (hx2 : x ≤ 2 * matchingTargetMax t - 1) (hmem : (x, y) ∈ admissibleUpperRegion t) :
    cliqueConePhi ℓ n x y ≤
      max (cliqueConePhi ℓ n 1 (matchingTargetExcess t))
        (cliqueConePhi ℓ n (2 * matchingTargetMax t - 1)
          (matchingTargetExcess t + 1 - matchingTargetMax t)) := by
  have hM1 := one_le_matchingTargetMax hq ht
  have hMΛ := matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  rw [mem_admissibleUpperRegion] at hmem
  let κ : ℕ := (x - 1) / 2 + (1 - x % 2)
  refine (?_ : _ ≤ boundaryG ℓ n (matchingTargetExcess t) κ).trans
    (boundaryG_le_max_endpoints hℓ hq ht hn (by omega))
  rw [boundaryG_def]; exact cliqueConePhi_mono (by omega) (by omega) (by omega) (by omega)

/-! ### Section 5: Guaranteed Monochromatic Matchings and Asymptotic Curves -/

/-- The maximum guaranteed monochromatic matching size $\nu_q(G)$ (`monomatch.tex:2633-2634`). -/
noncomputable def guaranteedMonoMatching (q : ℕ) {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph k)}
theorem guaranteedMonoMatching_def (q : ℕ) {V : Type*} (G : SimpleGraph V) :
    guaranteedMonoMatching q G =
      sSup {k : ℕ | G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph k)} := by
  rw [guaranteedMonoMatching]

theorem zero_mem_guaranteedMonoMatchingSet {q : ℕ} (hq : 1 ≤ q) {V : Type*} (G : SimpleGraph V) :
    0 ∈ {k : ℕ | G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph k)} := by
  change G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph 0); rw [isEdgeRamsey_iff]
  exact fun _ ↦ ⟨⟨0, by omega⟩, ⟨⟨⟨fun p ↦ p.1.elim0, fun {p} ↦ p.1.elim0⟩, fun p ↦ p.1.elim0⟩⟩⟩

private lemma le_maxMatchingSize_of_isEdgeRamsey_const {q k : ℕ} (hq : 1 ≤ q)
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hR : G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph k)) : k ≤ G.maxMatchingSize := by
  let C : G.EdgeLabeling (Fin q) := EdgeLabeling.mk (fun _ _ _ ↦ ⟨0, by omega⟩) (fun _ _ _ ↦ rfl)
  obtain ⟨_, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hR C
  refine isContained_matchingGraph_iff_le_maxMatchingSize.mp ⟨⟨⟨f, fun h ↦ ?_⟩, f.injective⟩⟩
  have huv := f.toHom.map_adj h; rw [EdgeLabeling.labelGraph_adj] at huv; exact huv.1

theorem bddAbove_guaranteedMonoMatchingSet {q : ℕ} (hq : 1 ≤ q) {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    BddAbove {k : ℕ | G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph k)} := by
  cases nonempty_fintype V; refine ⟨Fintype.card V / 2, fun k hk ↦ ?_⟩
  have := le_maxMatchingSize_of_isEdgeRamsey_const hq hk
  have := G.two_mul_maxMatchingSize_le_card; omega

theorem guaranteedMonoMatching_le_maxMatchingSize {q : ℕ} (hq : 1 ≤ q) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : guaranteedMonoMatching q G ≤ G.maxMatchingSize := by
  rw [guaranteedMonoMatching_def]
  exact csSup_le ⟨0, zero_mem_guaranteedMonoMatchingSet hq G⟩ fun _ hk ↦
    le_maxMatchingSize_of_isEdgeRamsey_const hq hk

theorem guaranteedMonoMatching_le_card_div_two {q : ℕ} (hq : 1 ≤ q) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : guaranteedMonoMatching q G ≤ Fintype.card V / 2 := by
  have := guaranteedMonoMatching_le_maxMatchingSize hq G
  have := G.two_mul_maxMatchingSize_le_card; omega

theorem isEdgeRamsey_guaranteedMonoMatching {q : ℕ} (hq : 1 ≤ q) {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph (guaranteedMonoMatching q G)) := by
  rw [guaranteedMonoMatching_def]
  exact Nat.sSup_mem ⟨0, zero_mem_guaranteedMonoMatchingSet hq G⟩
    (bddAbove_guaranteedMonoMatchingSet hq G)

theorem not_isEdgeRamsey_guaranteedMonoMatching_add_one {q : ℕ} (hq : 1 ≤ q) {V : Type*}
    [Finite V] (G : SimpleGraph V) :
    ¬ G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph (guaranteedMonoMatching q G + 1)) := by
  intro hR
  have hle : guaranteedMonoMatching q G + 1 ≤ guaranteedMonoMatching q G := by
    rw [guaranteedMonoMatching_def]; exact le_csSup (bddAbove_guaranteedMonoMatchingSet hq G) hR
  omega

/-- Characterization $k \le \nu_q(G) \iff G \to_q k K_2$ for $q \ge 1$ and finite $V$. -/
@[simp, grind =]
theorem le_guaranteedMonoMatching_iff {q k : ℕ} (hq : 1 ≤ q) {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    k ≤ guaranteedMonoMatching q G ↔ G.IsEdgeRamsey (fun _ : Fin q ↦ matchingGraph k) := by
  cases nonempty_fintype V; refine ⟨fun hle ↦ isEdgeRamsey_iff.mpr fun C ↦ ?_, fun hR ↦ ?_⟩
  · obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_guaranteedMonoMatching hq G) C
    exact ⟨i, isContained_matchingGraph_iff_le_maxMatchingSize.mpr
      (hle.trans (isContained_matchingGraph_iff_le_maxMatchingSize.mp hi))⟩
  · rw [guaranteedMonoMatching_def]; exact le_csSup (bddAbove_guaranteedMonoMatchingSet hq G) hR

/-- Normalised sparse asymptotic curve $\mathfrak{s}_q(\alpha) = (1 - \sqrt{1 - \alpha}) / q$. -/
noncomputable def sparseAsymp (q : ℕ) (α : ℝ) : ℝ := (1 - Real.sqrt (1 - α)) / (q : ℝ)
theorem sparseAsymp_def (q : ℕ) (α : ℝ) :
    sparseAsymp q α = (1 - Real.sqrt (1 - α)) / (q : ℝ) := by rw [sparseAsymp]
@[simp, grind =] theorem sparseAsymp_apply (q : ℕ) (α : ℝ) :
    sparseAsymp q α = (1 - Real.sqrt (1 - α)) / (q : ℝ) := by rw [sparseAsymp]

/-- Normalised dense asymptotic curve $\mathfrak{d}_q(\alpha)$ (`monomatch.tex:2644-2645`). -/
noncomputable def denseAsymp (q : ℕ) (α : ℝ) : ℝ :=
  limUnder (𝓝[≠] (q : ℝ)) fun x : ℝ ↦
    (x - 1 - Real.sqrt (1 - 2 * x + x ^ 2 - α * (x ^ 2 - 2 * x - 3))) / (x ^ 2 - 2 * x - 3)
theorem denseAsymp_def (q : ℕ) (α : ℝ) :
    denseAsymp q α = limUnder (𝓝[≠] (q : ℝ)) fun x : ℝ ↦
      (x - 1 - Real.sqrt (1 - 2 * x + x ^ 2 - α * (x ^ 2 - 2 * x - 3))) /
        (x ^ 2 - 2 * x - 3) := by rw [denseAsymp]

/-- Crossover edge density $M(q) = 4(q^2 + 3q) / (2q + 3)^2$ (`monomatch.tex:2647`). -/
noncomputable def crossoverDensity (q : ℕ) : ℝ :=
  4 * ((q : ℝ) ^ 2 + 3 * (q : ℝ)) / (2 * (q : ℝ) + 3) ^ 2
theorem crossoverDensity_def (q : ℕ) :
    crossoverDensity q = 4 * ((q : ℝ) ^ 2 + 3 * (q : ℝ)) / (2 * (q : ℝ) + 3) ^ 2 := by
  rw [crossoverDensity]
@[simp, grind =] theorem crossoverDensity_apply (q : ℕ) :
    crossoverDensity q = 4 * ((q : ℝ) ^ 2 + 3 * (q : ℝ)) / (2 * (q : ℝ) + 3) ^ 2 := by
  rw [crossoverDensity]

private lemma nhdsWithin_ne_real_neBot (x : ℝ) : (𝓝[≠] x).NeBot :=
  Filter.forall_mem_nonempty_iff_neBot.mp fun s hs ↦ by
    rcases Metric.mem_nhdsWithin_iff.mp hs with ⟨ε, hε, hsub⟩
    refine ⟨x + ε / 2, hsub ⟨?_, show x + ε / 2 ≠ x by linarith⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
      abs_of_pos (by linarith)]; linarith

private lemma denseRadicand_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    0 ≤ (x - 1) ^ 2 - α * (x ^ 2 - 2 * x - 3) := by
  rw [show (x - 1) ^ 2 - α * (x ^ 2 - 2 * x - 3) = (1 - α) * (x - 1) ^ 2 + 4 * α by ring]
  linarith [mul_nonneg (sub_nonneg.mpr hα1) (sq_nonneg (x - 1))]

/-- Direct evaluation of $\mathfrak{d}_q(\alpha)$ for $q \neq 3$. -/
theorem denseAsymp_of_ne_three {q : ℕ} (hne : q ≠ 3) (α : ℝ) :
    denseAsymp q α = ((q : ℝ) - 1 - Real.sqrt (1 - 2 * (q : ℝ) + (q : ℝ) ^ 2 -
      α * ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3))) / ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3) := by
  rw [denseAsymp_def]; have : (𝓝[≠] (q : ℝ)).NeBot := nhdsWithin_ne_real_neBot (q : ℝ)
  have hden : (q : ℝ) ^ 2 - 2 * (q : ℝ) - 3 ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (by rw [show ((q : ℝ) - 3) * ((q : ℝ) + 1) =
        (q : ℝ) ^ 2 - 2 * (q : ℝ) - 3 by ring, h0]) with hq3 | hq1
    · exact hne (Nat.cast_injective (sub_eq_zero.mp hq3))
    · linarith [Nat.cast_nonneg (α := ℝ) q]
  have hnum : Continuous fun x : ℝ ↦
      x - 1 - Real.sqrt (1 - 2 * x + x ^ 2 - α * (x ^ 2 - 2 * x - 3)) := by fun_prop
  have hden_c : Continuous fun x : ℝ ↦ x ^ 2 - 2 * x - 3 := by fun_prop
  exact ((hnum.continuousAt.div hden_c.continuousAt hden).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(q : ℝ)}ᶜ))).limUnder_eq

/-- Closed-form evaluation $\mathfrak{d}_1(\alpha) = \sqrt{\alpha} / 2$ for $\alpha \ge 0$. -/
theorem denseAsymp_one {α : ℝ} (hα0 : 0 ≤ α) : denseAsymp 1 α = Real.sqrt α / 2 := by
  rw [denseAsymp_of_ne_three (by decide), show 1 - 2 * ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) ^ 2 -
      α * (((1 : ℕ) : ℝ) ^ 2 - 2 * ((1 : ℕ) : ℝ) - 3) = α * 4 by push_cast; ring,
    Real.sqrt_mul hα0 4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  push_cast; ring

/-- Rationalized closed form of $\mathfrak{d}_q(\alpha)$ for $q \ge 2$ and $\alpha \in [0, 1]$. -/
theorem denseAsymp_eq_div_add_sqrt {q : ℕ} (hq : 2 ≤ q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    denseAsymp q α = α / ((q : ℝ) - 1 +
      Real.sqrt (((q : ℝ) - 1) ^ 2 - α * ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3))) := by
  rw [denseAsymp_def]; have : (𝓝[≠] (q : ℝ)).NeBot := nhdsWithin_ne_real_neBot (q : ℝ)
  let g : ℝ → ℝ := fun x ↦ α / (x - 1 + Real.sqrt ((x - 1) ^ 2 - α * (x ^ 2 - 2 * x - 3)))
  have hden_pos : ∀ {x : ℝ}, 1 < x →
      0 < x - 1 + Real.sqrt ((x - 1) ^ 2 - α * (x ^ 2 - 2 * x - 3)) := fun {x} hx ↦ by
    linarith [Real.sqrt_nonneg ((x - 1) ^ 2 - α * (x ^ 2 - 2 * x - 3))]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hc : Continuous fun x : ℝ ↦
      x - 1 + Real.sqrt ((x - 1) ^ 2 - α * (x ^ 2 - 2 * x - 3)) := by fun_prop
  have htend_g : Tendsto g (𝓝[≠] (q : ℝ)) (𝓝 (g (q : ℝ))) :=
    (continuousAt_const.div hc.continuousAt (hden_pos hq1).ne').tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(q : ℝ)}ᶜ))
  have hmem3 : ({(3 : ℝ)}ᶜ : Set ℝ) ∈ 𝓝[≠] (q : ℝ) := by
    by_cases hq3 : q = 3
    · subst hq3; simpa using self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (show (q : ℝ) ≠ 3 by exact_mod_cast hq3))
  have hev : (fun x : ℝ ↦ (x - 1 - Real.sqrt (1 - 2 * x + x ^ 2 - α * (x ^ 2 - 2 * x - 3))) /
      (x ^ 2 - 2 * x - 3)) =ᶠ[𝓝[≠] (q : ℝ)] g := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hq1), hmem3] with x hx1 hx3
    dsimp only [g]; have hx_ne3 : x ≠ 3 := hx3
    rw [show 1 - 2 * x + x ^ 2 - α * (x ^ 2 - 2 * x - 3) =
      (x - 1) ^ 2 - α * (x ^ 2 - 2 * x - 3) by ring]
    have hQ_ne : x ^ 2 - 2 * x - 3 ≠ 0 := fun h0 ↦ by
      rcases mul_eq_zero.mp (show (x - 3) * (x + 1) = 0 by linarith) with h3 | h1
      · exact hx_ne3 (sub_eq_zero.mp h3)
      · have : 1 < x := hx1; linarith
    rw [div_eq_div_iff hQ_ne (hden_pos hx1).ne']
    nlinarith [Real.sq_sqrt (denseRadicand_nonneg hα0 hα1 x)]
  exact (htend_g.congr' hev.symm).limUnder_eq

/-- Removable-singularity evaluation $\mathfrak{d}_3(\alpha) = \alpha / 4$. -/
theorem denseAsymp_three {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : denseAsymp 3 α = α / 4 := by
  rw [denseAsymp_eq_div_add_sqrt (by decide) hα0 hα1, show (((3 : ℕ) : ℝ) - 1) ^ 2 -
    α * (((3 : ℕ) : ℝ) ^ 2 - 2 * ((3 : ℕ) : ℝ) - 3) = (2 : ℝ) ^ 2 by push_cast; ring,
    Real.sqrt_sq (by positivity)]
  push_cast; ring

/-- Defining quadratic identity $2(q - 1)\mathfrak{d}_q(\alpha) -
(q^2 - 2q - 3)\mathfrak{d}_q(\alpha)^2 = \alpha$. -/
theorem denseAsymp_quadratic_eq {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    2 * ((q : ℝ) - 1) * denseAsymp q α -
      ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3) * (denseAsymp q α) ^ 2 = α := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [denseAsymp_one hα0]; push_cast; nlinarith [Real.sq_sqrt hα0]
  · rw [denseAsymp_eq_div_add_sqrt hq2 hα0 hα1]
    have hS2 := Real.sq_sqrt (denseRadicand_nonneg hα0 hα1 (q : ℝ))
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
    set D := (q : ℝ) - 1 + Real.sqrt (((q : ℝ) - 1) ^ 2 - α * ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3))
    have hD_ne : D ≠ 0 := (by dsimp only [D]; linarith [Real.sqrt_nonneg (((q : ℝ) - 1) ^ 2 -
      α * ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3))] : 0 < D).ne'
    apply sub_eq_zero.mp; apply (mul_eq_zero_iff_left (pow_ne_zero 2 hD_ne)).mp
    field_simp [hD_ne]; dsimp only [D]; nlinarith [hS2]

/-- Bounds $0 \le \mathfrak{d}_q(\alpha) \le 1 / (q + 1)$ for $q \ge 1$. -/
theorem denseAsymp_nonneg_and_le {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ denseAsymp q α ∧ denseAsymp q α ≤ 1 / ((q : ℝ) + 1) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [denseAsymp_one hα0]; push_cast
    exact ⟨by positivity, by linarith [show Real.sqrt α ≤ 1 by simpa using Real.sqrt_le_sqrt hα1]⟩
  · rw [denseAsymp_eq_div_add_sqrt hq2 hα0 hα1]
    set R := ((q : ℝ) - 1) ^ 2 - α * ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3)
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
    have hD_pos : 0 < (q : ℝ) - 1 + Real.sqrt R := by linarith [Real.sqrt_nonneg R]
    refine ⟨div_nonneg hα0 hD_pos.le, (div_le_div_iff₀ hD_pos (by linarith)).mpr ?_⟩
    have hdiff_nn : 0 ≤ R - (α * ((q : ℝ) + 1) - ((q : ℝ) - 1)) ^ 2 := by
      rw [show R - (α * ((q : ℝ) + 1) - ((q : ℝ) - 1)) ^ 2 =
        α * (1 - α) * ((q : ℝ) + 1) ^ 2 by dsimp only [R]; ring]
      exact mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) (sq_nonneg _)
    by_cases hsign : α * ((q : ℝ) + 1) - ((q : ℝ) - 1) ≤ 0
    · linarith [Real.sqrt_nonneg R]
    · linarith [Real.le_sqrt_of_sq_le (show (α * ((q : ℝ) + 1) - ((q : ℝ) - 1)) ^ 2 ≤ R by
        linarith)]

theorem denseAsymp_nonneg {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ denseAsymp q α := (denseAsymp_nonneg_and_le hq hα0 hα1).1
theorem denseAsymp_le_one_div_add_one {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    denseAsymp q α ≤ 1 / ((q : ℝ) + 1) := (denseAsymp_nonneg_and_le hq hα0 hα1).2
theorem crossoverDensity_nonneg (q : ℕ) : 0 ≤ crossoverDensity q := by
  rw [crossoverDensity_def]; positivity
theorem crossoverDensity_le_one (q : ℕ) : crossoverDensity q ≤ 1 := by
  rw [crossoverDensity_def, div_le_one (by positivity)]; linarith

theorem sparseAsymp_crossoverDensity {q : ℕ} (hq : 1 ≤ q) :
    sparseAsymp q (crossoverDensity q) = 2 / (2 * (q : ℝ) + 3) := by
  rw [sparseAsymp_def, crossoverDensity_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < 2 * (q : ℝ) + 3 := by positivity
  rw [show 1 - 4 * ((q : ℝ) ^ 2 + 3 * (q : ℝ)) / (2 * (q : ℝ) + 3) ^ 2 =
    (3 / (2 * (q : ℝ) + 3)) ^ 2 by field_simp [hden_pos.ne']; ring, Real.sqrt_sq (by positivity)]
  field_simp [hq_pos.ne', hden_pos.ne']; ring

theorem denseAsymp_crossoverDensity {q : ℕ} (hq : 1 ≤ q) :
    denseAsymp q (crossoverDensity q) = 2 / (2 * (q : ℝ) + 3) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [denseAsymp_one (crossoverDensity_nonneg 1), crossoverDensity_def,
      show 4 * (((1 : ℕ) : ℝ) ^ 2 + 3 * ((1 : ℕ) : ℝ)) / (2 * ((1 : ℕ) : ℝ) + 3) ^ 2 =
        (4 / 5 : ℝ) ^ 2 by push_cast; norm_num, Real.sqrt_sq (by positivity)]
    push_cast; norm_num
  · rw [denseAsymp_eq_div_add_sqrt hq2 (crossoverDensity_nonneg q) (crossoverDensity_le_one q),
      crossoverDensity_def]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < 2 * (q : ℝ) + 3 := by positivity
    rw [show ((q : ℝ) - 1) ^ 2 - (4 * ((q : ℝ) ^ 2 + 3 * (q : ℝ)) / (2 * (q : ℝ) + 3) ^ 2) *
          ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3) = ((5 * (q : ℝ) + 3) / (2 * (q : ℝ) + 3)) ^ 2 by
        field_simp [hden_pos.ne']; ring, Real.sqrt_sq (by positivity),
      show (q : ℝ) - 1 + (5 * (q : ℝ) + 3) / (2 * (q : ℝ) + 3) =
          2 * ((q : ℝ) ^ 2 + 3 * (q : ℝ)) / (2 * (q : ℝ) + 3) by
        field_simp [hden_pos.ne']; ring]
    field_simp [hden_pos.ne', (show (q : ℝ) ^ 2 + 3 * (q : ℝ) ≠ 0 by nlinarith)]; ring

/-- Crossover equality $\mathfrak{s}_q(M(q)) = \mathfrak{d}_q(M(q))$ (`monomatch.tex:2652`). -/
theorem sparseAsymp_crossoverDensity_eq_denseAsymp {q : ℕ} (hq : 1 ≤ q) :
    sparseAsymp q (crossoverDensity q) = denseAsymp q (crossoverDensity q) := by
  rw [sparseAsymp_crossoverDensity hq, denseAsymp_crossoverDensity hq]

private lemma two_mul_choose_two_cast (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  rcases m with _ | m; · simp
  have hcast : (2 * (m + 1).choose 2 : ℝ) = ((m + 1) * m : ℝ) := by exact_mod_cast h2
  push_cast at hcast ⊢; linarith
private lemma two_mul_cliqueConePhi_two {n x y : ℕ} (hxy : x + y ≤ n) :
    2 * (cliqueConePhi 2 n x y : ℝ) = ((x : ℝ) + (y : ℝ)) * ((x : ℝ) + (y : ℝ) - 1) +
      2 * (y : ℝ) * ((n : ℝ) - (x : ℝ) - (y : ℝ)) := by
  rw [cliqueConePhi_def, show (2 : ℕ) - 1 = 1 from rfl, Nat.choose_one_right]; push_cast
  rw [mul_add, two_mul_choose_two_cast (x + y), Nat.cast_sub (by omega : y ≤ n - x),
    Nat.cast_sub (by omega : x ≤ n)]; push_cast; ring

/-- Quantitative algebraic reduction from Theorem 1.2 ($\ell = 2$) to Theorem 5.1. -/
theorem asymp_lower_bound_of_phi_two_bound {q k n : ℕ} {α : ℝ} (hq : 1 ≤ q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbound : ¬ ((q + 1) * (k + 1) ≤ n + q) ∨
      α * (n.choose 2 : ℝ) ≤
        (max (cliqueConePhi 2 n 1 (q * k)) (cliqueConePhi 2 n (2 * k + 1) ((q - 1) * k)) : ℝ)) :
    min (sparseAsymp q α) (denseAsymp q α) * (n : ℝ) - (Real.sqrt (n : ℝ) + 1) ≤ (k : ℝ) := by
  have hsn_nn := Real.sqrt_nonneg (n : ℝ); have hd_le := denseAsymp_le_one_div_add_one hq hα0 hα1
  have hmin_s : min (sparseAsymp q α) (denseAsymp q α) ≤ sparseAsymp q α := min_le_left _ _
  have hmin_d : min (sparseAsymp q α) (denseAsymp q α) ≤ denseAsymp q α := min_le_right _ _
  have hmul_eq : (q + 1) * (k + 1) = (q + 1) * k + q + 1 := by ring
  by_cases hn_small : ¬ ((q + 1) * (k + 1) ≤ n + q)
  · have hn_le_r : (n : ℝ) ≤ ((q : ℝ) + 1) * (k : ℝ) + 1 := by
      exact_mod_cast (show n ≤ (q + 1) * k + 1 by omega)
    have hmul2 : (1 / ((q : ℝ) + 1)) * (n : ℝ) ≤ (k : ℝ) + 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_right (hmin_d.trans hd_le) (Nat.cast_nonneg n)]
  · push Not at hn_small; have hqk : (q + 1) * k = q * k + k := add_one_mul q k
    have hkn : (q + 1) * k + 1 ≤ n := by omega
    rcases hbound with hfalse | hphi; · exact absurd hn_small hfalse
    rcases le_max_iff.mp hphi with hsparse | hdense
    · have hphi_s := two_mul_cliqueConePhi_two (n := n) (x := 1) (y := q * k) (by omega)
      set y : ℝ := ((q * k : ℕ) : ℝ); push_cast at hphi_s
      have hstep1 : ((n : ℝ) - y) ^ 2 ≤ (1 - α) * (n : ℝ) ^ 2 + (n : ℝ) := by
        nlinarith [two_mul_choose_two_cast n, Nat.cast_nonneg (α := ℝ) (q * k),
          mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hα1]
      have hny_le : (n : ℝ) - (q : ℝ) * (k : ℝ) ≤
          Real.sqrt (1 - α) * (n : ℝ) + Real.sqrt (n : ℝ) := by
        rw [← Nat.cast_mul]
        nlinarith [Real.sq_sqrt (sub_nonneg.mpr hα1), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
          (by positivity : 0 ≤ 2 * (Real.sqrt (1 - α) * (n : ℝ)) * Real.sqrt (n : ℝ)),
          (by positivity : 0 ≤ Real.sqrt (1 - α) * (n : ℝ) + Real.sqrt (n : ℝ)),
          sq_nonneg ((n : ℝ) - y - (Real.sqrt (1 - α) * (n : ℝ) + Real.sqrt (n : ℝ)))]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hs_bound : sparseAsymp q α * (n : ℝ) - Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
        rw [sparseAsymp_def, div_mul_eq_mul_div]
        have hdiv := (div_le_iff₀ hq_pos).mpr
          (show (1 - Real.sqrt (1 - α)) * (n : ℝ) - Real.sqrt (n : ℝ) ≤ (k : ℝ) * (q : ℝ) by
            linarith)
        linarith [div_le_self hsn_nn (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ)),
          sub_div ((1 - Real.sqrt (1 - α)) * (n : ℝ)) (Real.sqrt (n : ℝ)) (q : ℝ)]
      linarith [mul_le_mul_of_nonneg_right hmin_s (Nat.cast_nonneg n)]
    · have hq1k : (q - 1) * k + k = q * k := by
        rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hq)]
      have hphi_d := two_mul_cliqueConePhi_two (n := n) (x := 2 * k + 1)
        (y := (q - 1) * k) (by omega)
      rw [Nat.cast_mul, Nat.cast_sub hq] at hphi_d; push_cast at hphi_d
      have h2 : α * ((n : ℝ) ^ 2 - (n : ℝ)) ≤ 2 * ((q : ℝ) - 1) * (n : ℝ) * (k : ℝ) -
          ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3) * (k : ℝ) ^ 2 + (3 - (q : ℝ)) * (k : ℝ) := by
        nlinarith [two_mul_choose_two_cast n]
      have hd_bound : denseAsymp q α * (n : ℝ) - 1 ≤ (k : ℝ) := by
        rcases eq_or_lt_of_le hq with rfl | hq2
        · rw [denseAsymp_one hα0]; push_cast at h2
          have hsqα : α ≤ Real.sqrt α := by
            nlinarith [show Real.sqrt α ≤ 1 by simpa using Real.sqrt_le_sqrt hα1,
              Real.mul_self_sqrt hα0, Real.sqrt_nonneg α]
          have hsq : (Real.sqrt α * (n : ℝ) - 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
            nlinarith [Real.sq_sqrt hα0, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
          nlinarith [sq_nonneg (2 * (k : ℝ) + 1 - (Real.sqrt α * (n : ℝ) - 1)),
            Nat.cast_nonneg (α := ℝ) k]
        · set d := denseAsymp q α
          by_cases hkd : d * (n : ℝ) ≤ (k : ℝ); · linarith
          push Not at hkd
          let F : ℝ := 2 * ((q : ℝ) - 1) * (n : ℝ) -
            ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3) * (d * (n : ℝ) + (k : ℝ))
          have hfac : (d * (n : ℝ) - (k : ℝ)) * F ≤ α * (n : ℝ) + (3 - (q : ℝ)) * (k : ℝ) := by
            have hId : (d * (n : ℝ) - (k : ℝ)) * F =
                (2 * ((q : ℝ) - 1) * d - ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3) * d ^ 2) *
                  (n : ℝ) ^ 2 - (2 * ((q : ℝ) - 1) * (n : ℝ) * (k : ℝ) -
                  ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3) * (k : ℝ) ^ 2) := by dsimp only [F]; ring
            rw [hId, denseAsymp_quadratic_eq hq hα0 hα1]; linarith
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hd_nn := denseAsymp_nonneg hq hα0 hα1
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hdn_le : d * (n : ℝ) ≤ (n : ℝ) / ((q : ℝ) + 1) := by
            simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hd_le hn_pos.le
          have hαn_le := mul_le_of_le_one_left hn_pos.le hα1
          rcases eq_or_lt_of_le (show 2 ≤ q from hq2) with rfl | hq3
          · push_cast at hfac hdn_le
            have hF_ge : 2 * (n : ℝ) ≤ F := by dsimp only [F]; push_cast; linarith
            linarith [le_of_mul_le_mul_right (show (d * (n : ℝ) - (k : ℝ)) * F ≤ 1 * F by
              linarith) (by linarith : 0 < F)]
          · have hq3_ge : (3 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq3
            have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
            have hdn_mul := (le_div_iff₀ hq1_pos).mp hdn_le
            have hk_mul := mul_le_mul_of_nonneg_left hkd.le hq1_pos.le
            have hsum_dk : ((q : ℝ) + 1) * (d * (n : ℝ) + (k : ℝ)) ≤ 2 * (n : ℝ) := by linarith
            have hF_ge : 4 * (n : ℝ) ≤ F := by
              have hsub : ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 3) * (d * (n : ℝ) + (k : ℝ)) =
                  ((q : ℝ) - 3) * (((q : ℝ) + 1) * (d * (n : ℝ) + (k : ℝ))) := by ring
              have hmul_sub := mul_le_mul_of_nonneg_left hsum_dk (sub_nonneg.mpr hq3_ge)
              dsimp only [F]; rw [hsub]; linarith
            have h3q_le :=
              mul_nonpos_of_nonpos_of_nonneg (show 3 - (q : ℝ) ≤ 0 by linarith) hk_nn
            linarith [le_of_mul_le_mul_right (show (d * (n : ℝ) - (k : ℝ)) * F ≤ 1 * F by
              linarith) (by linarith : 0 < F)]
      linarith [mul_le_mul_of_nonneg_right hmin_d (Nat.cast_nonneg n)]

/-- Asymptotic sublinearity $\sqrt{n} + 1 = o(n)$ as $n \to \infty$ in $\mathbb{N}$. -/
theorem isLittleO_sqrt_add_one_natCast :
    (fun n : ℕ ↦ Real.sqrt (n : ℝ) + 1) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 / c) ^ 2)
  refine Filter.eventually_atTop.mpr ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsn_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ))
  have h1 : 2 < c * Real.sqrt (n : ℝ) := by
    linarith [(div_lt_iff₀ hc).mp (Real.lt_sqrt_of_sq_lt
      (hN₀.trans_le (Nat.cast_le (α := ℝ).mpr ((le_max_right 1 N₀).trans hn))))]
  have hmul : 2 * Real.sqrt (n : ℝ) ≤ c * (n : ℝ) := by
    simpa [mul_assoc, Real.mul_self_sqrt hn_pos.le] using
      mul_le_mul_of_nonneg_right h1.le (Real.sqrt_nonneg (n : ℝ))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hn_pos.le]; linarith

end Papers.arxiv_2509_10679
