module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Shakhesi, Alexander Katriniok, W. P.
   M. H. Heemels, "Counterexample-Guided Synthesis of Robust Discrete-Time Control Barrier
   Functions", arXiv:2506.13011 (v1), https://arxiv.org/abs/2506.13011, DOI:
   https://doi.org/10.1109/LCSYS.2025.3578971. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2506_13011.Defs
public import Papers.arxiv_2506_13011.BarrierSafety

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max

/-!
# Verification of Candidate R-DTCBFs and Overall Safety Verification

This module formalizes the branch-and-bound spatial verification algorithms (`Verify_R-DTCBF` and
`Verify`) for candidate robust discrete-time control barrier function pairs $(h, \gamma)$:
1. **Hyperrectangle subdomains** (`Hyperrect`, `Hyperrect.toSet`, `Hyperrect.midpoint`,
   `Hyperrect.diamSq`): coordinate-aligned boxes $\mathbb{X}^{(k)} = [x^{lb,(k)}, x^{ub,(k)}]$,
   their midpoints $\bar{x}^{(k)}$, convexity, compactness, and squared diagonal sizes.
2. **Step II objective and counterexample soundness** (`step2Obj`,
   `step2_counterexample_sound`): when the global maximum of
   $\mathcal{F}_u(\bar{x}^{(k)}, u) = \mathcal{H}(\bar{x}^{(k)}, u) - \widetilde{L}_h w_{\max}$
   over $u \in \mathbb{U}$ at $\bar{x}^{(k)} \in \mathcal{C}$ is strictly negative,
   $\bar{x}^{(k)}$ is a genuine counterexample to the R-DTCBF margin condition.
3. **Step III $\alpha$BB convex underestimators** (`alphaBBPerturbation`,
   `alphaBBPerturbation_nonpos`, `alphaBBUnderestimator`, `alphaBBUnderestimator_le`):
   nonpositivity of the quadratic $\alpha$BB shift on $\mathbb{X}^{(k)}$ for $\alpha_i \ge 0$,
   certifying global underestimation on $\mathbb{X}^{(k)}$.
4. **Local soundness of Cases (A) and (B)** (`caseB_subdomain_disjoint`,
   `caseA_subdomain_verified`): Case (B) certifies $\mathbb{X}^{(k)} \cap \mathcal{C} = \emptyset$,
   while Case (A) certifies $\|\nabla h(x)\| \le \widetilde{L}_h$ and
   $\exists u \in \mathbb{U},\, \mathcal{H}(x, u) \ge \widetilde{L}_h w_{\max}$ on
   $\mathbb{X}^{(k)} \cap \mathcal{C}$.
5. **Hyperrectangle bisection and finite termination** (`Hyperrect.bisect`,
   `Hyperrect.toSet_bisect`, `Hyperrect.diamSq_bisect_fst`, `Hyperrect.diamSq_bisect_snd`,
   `Hyperrect.diamSq_bisect_longest`, `Hyperrect.exists_iter_bisect_diamSq_le`): longest-edge
   bisection shrinks squared diameter by at least $1 - 3/(4n)$ per step, guaranteeing finite-time
   termination under $\sum_{i=1}^n (x^{ub,(k)}_i - x^{lb,(k)}_i)^2 \le \epsilon$.
6. **Branch-and-bound partition certificates and overall soundness** (`SubdomainCert`,
   `VerifyPartitionTree`, `SafetyVerifyCert`, `verifyOverall_sound`): combining safety
   verification ($\mathcal{C} \subseteq \mathcal{S}$) and partition certification on a bounding box
   containing the $w_{\max}$-fattening of $\mathcal{C}$ certifies that $(h, \gamma)$ is a valid
   synthesis solution and R-DTCBF pair rendering the system $(\mathcal{S}, \mathcal{C})$-safe.

## Source correspondence
- `Sections/Section-Verification-Algorithm.tex:1-26`: decomposition into `Verify_Safety` and
  `Verify_R-DTCBF`.
- `Sections/Verification-DCBF.tex:1-155` (`eq:verification:unknown:step2-objective`,
  `eq:sec3:verification:unknown:step3-disturbance`, `eq:verification:unknown:step3-convex`,
  Cases `(A)`--`(C)`, `eq:verification:stopping-criterion`, Remark 2): three-step subdomain
  analysis, $\alpha$BB underestimators, case distinction, and bisection stopping criterion.
- `Sections/Algorithm-Verification.tex:1-47` (`algorithm:verification-RDCBF`) and
  `Sections/Algorithm-Verification-Overall.tex:1-20` (`algorithm:overall-verification`):
  branch-and-bound R-DTCBF verification and overall verification soundness.
-/

public section

namespace Papers.arxiv_2506_13011

open Filter Set
open scoped NNReal

/-! ### Hyperrectangle Subdomains -/

/-- A compact coordinate-aligned hyperrectangle $\mathbb{X} = [x^{lb}, x^{ub}] \subseteq
\mathbb{R}^n$ with $x^{lb}_i \le x^{ub}_i$ for all $i \in \{1, \dots, n\}$. -/
structure Hyperrect (n : ℕ) where
  /-- Componentwise lower bound $x^{lb} \in \mathbb{R}^n$. -/
  lb : EuclideanSpace ℝ (Fin n)
  /-- Componentwise upper bound $x^{ub} \in \mathbb{R}^n$. -/
  ub : EuclideanSpace ℝ (Fin n)
  /-- Componentwise ordering $x^{lb}_i \le x^{ub}_i$. -/
  le_bounds : ∀ i : Fin n, lb i ≤ ub i

/-- The underlying closed box subset $\{x \in \mathbb{R}^n \mid \forall i,\, x^{lb}_i \le x_i \le
x^{ub}_i\}$ of a hyperrectangle. -/
@[expose] def Hyperrect.toSet {n : ℕ} (X : Hyperrect n) : Set (EuclideanSpace ℝ (Fin n)) :=
  boxSet X.lb X.ub

lemma Hyperrect.toSet_def {n : ℕ} (X : Hyperrect n) :
    X.toSet = boxSet X.lb X.ub :=
  rfl

@[simp]
lemma Hyperrect.mem_toSet {n : ℕ} {X : Hyperrect n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ X.toSet ↔ ∀ i : Fin n, X.lb i ≤ x i ∧ x i ≤ X.ub i :=
  Iff.rfl

/-- Midpoint $\bar{x} \in \mathbb{R}^n$ of a hyperrectangle, with coordinates
$\bar{x}_i = (x^{ub}_i + x^{lb}_i) / 2$. -/
@[expose] noncomputable def Hyperrect.midpoint {n : ℕ} (X : Hyperrect n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (X.ub i + X.lb i) / 2

lemma Hyperrect.midpoint_def {n : ℕ} (X : Hyperrect n) :
    X.midpoint = WithLp.toLp 2 fun i ↦ (X.ub i + X.lb i) / 2 :=
  rfl

@[simp]
lemma Hyperrect.midpoint_apply {n : ℕ} (X : Hyperrect n) (i : Fin n) :
    X.midpoint i = (X.ub i + X.lb i) / 2 :=
  rfl

/-- The midpoint of any hyperrectangle lies inside the hyperrectangle. -/
theorem Hyperrect.midpoint_mem_toSet {n : ℕ} (X : Hyperrect n) :
    X.midpoint ∈ X.toSet := by
  intro i
  simp only [Hyperrect.midpoint_apply]
  have h := X.le_bounds i
  constructor <;> linarith

/-- Every hyperrectangle is compact in $\mathbb{R}^n$. -/
theorem Hyperrect.isCompact_toSet {n : ℕ} (X : Hyperrect n) :
    IsCompact X.toSet :=
  isCompact_boxSet X.lb X.ub

/-- Every hyperrectangle is nonempty. -/
theorem Hyperrect.nonempty_toSet {n : ℕ} (X : Hyperrect n) :
    X.toSet.Nonempty :=
  ⟨X.midpoint, X.midpoint_mem_toSet⟩

/-- Any coordinate box $[x^{lb}, x^{ub}] \subseteq \mathbb{R}^n$ is convex. -/
theorem boxSet_convex {n : ℕ} (lb ub : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (boxSet lb ub) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  have hcoord : (a • x + b • y) i = a * x i + b * y i := by
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcoord]
  constructor
  · calc
      lb i = (a + b) * lb i := by rw [hab, one_mul]
      _ = a * lb i + b * lb i := add_mul a b (lb i)
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.1 ha)
          (mul_le_mul_of_nonneg_left hyi.1 hb)
  · calc
      a * x i + b * y i ≤ a * ub i + b * ub i :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha)
          (mul_le_mul_of_nonneg_left hyi.2 hb)
      _ = (a + b) * ub i := (add_mul a b (ub i)).symm
      _ = ub i := by rw [hab, one_mul]

/-- Every hyperrectangle is convex in $\mathbb{R}^n$. -/
theorem Hyperrect.convex_toSet {n : ℕ} (X : Hyperrect n) :
    Convex ℝ X.toSet :=
  boxSet_convex X.lb X.ub

/-- Squared Euclidean diagonal diameter $\sum_{i=1}^n (x^{ub}_i - x^{lb}_i)^2$ of a
hyperrectangle. -/
@[expose] def Hyperrect.diamSq {n : ℕ} (X : Hyperrect n) : ℝ :=
  ∑ i : Fin n, (X.ub i - X.lb i) ^ 2

lemma Hyperrect.diamSq_def {n : ℕ} (X : Hyperrect n) :
    X.diamSq = ∑ i : Fin n, (X.ub i - X.lb i) ^ 2 :=
  rfl

/-- The squared diagonal diameter of a hyperrectangle is nonnegative. -/
theorem Hyperrect.diamSq_nonneg {n : ℕ} (X : Hyperrect n) :
    0 ≤ X.diamSq :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### Step II Objective and Counterexample Soundness -/

/-- Step II objective $\mathcal{F}_u(x, u) = \mathcal{H}(x, u) - \widetilde{L}_h w_{\max}$ in
Algorithm 1 (`eq:verification:unknown:step2-objective`). -/
@[expose] def step2Obj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_tilde_h w_max : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  rdtcbfOperator f h γ x u - L_tilde_h * w_max

lemma step2Obj_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_tilde_h w_max : ℝ) :
    step2Obj f h γ L_tilde_h w_max = fun x u ↦ rdtcbfOperator f h γ x u - L_tilde_h * w_max :=
  rfl

@[simp]
lemma step2Obj_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_tilde_h w_max : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    step2Obj f h γ L_tilde_h w_max x u = rdtcbfOperator f h γ x u - L_tilde_h * w_max :=
  rfl

/-- Soundness of Step II counterexample detection: if $\bar{x} \in \mathcal{C}$ and the global
maximum $\mathcal{F}_u(\bar{x}, u^*)$ over $u \in \mathbb{U}$ is strictly negative, then no
admissible input $u \in \mathbb{U}$ satisfies $\mathcal{H}(\bar{x}, u) \ge
\widetilde{L}_h w_{\max}$, so $\bar{x}$ is a genuine counterexample. -/
theorem step2_counterexample_sound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {x_bar : EuclideanSpace ℝ (Fin n)}
    {u_star : EuclideanSpace ℝ (Fin m)}
    (hx_bar : x_bar ∈ zeroSuperlevelSet h)
    (hmax : ∀ u ∈ U, step2Obj f h γ L_tilde_h w_max x_bar u ≤
      step2Obj f h γ L_tilde_h w_max x_bar u_star)
    (hneg : step2Obj f h γ L_tilde_h w_max x_bar u_star < 0) :
    x_bar ∈ zeroSuperlevelSet h ∧
      ¬ ∃ u ∈ U, L_tilde_h * w_max ≤ rdtcbfOperator f h γ x_bar u := by
  refine ⟨hx_bar, ?_⟩
  rintro ⟨u, huU, hop⟩
  have hle := hmax u huU
  simp only [step2Obj_apply] at hle hneg
  linarith

/-! ### Step III $\alpha$BB Convex Underestimators -/

/-- Quadratic $\alpha$BB perturbation term $\sum_{i=1}^n \alpha_i (x^{lb}_i - x_i)(x^{ub}_i - x_i)$
on a hyperrectangle $\mathbb{X} = [x^{lb}, x^{ub}]$. -/
@[expose] def alphaBBPerturbation {n : ℕ} (X : Hyperrect n) (α : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, α i * (X.lb i - x i) * (X.ub i - x i)

lemma alphaBBPerturbation_def {n : ℕ} (X : Hyperrect n) (α : Fin n → ℝ) :
    alphaBBPerturbation X α = fun x ↦ ∑ i : Fin n, α i * (X.lb i - x i) * (X.ub i - x i) :=
  rfl

@[simp]
lemma alphaBBPerturbation_apply {n : ℕ} (X : Hyperrect n) (α : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    alphaBBPerturbation X α x = ∑ i : Fin n, α i * (X.lb i - x i) * (X.ub i - x i) :=
  rfl

/-- For nonnegative $\alpha_i \ge 0$, the $\alpha$BB quadratic shift is nonpositive everywhere on
the hyperrectangle $\mathbb{X}$. -/
theorem alphaBBPerturbation_nonpos {n : ℕ} {X : Hyperrect n} {α : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hα : ∀ i : Fin n, 0 ≤ α i) (hx : x ∈ X.toSet) :
    alphaBBPerturbation X α x ≤ 0 := by
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hxi := hx i
  have h1 : X.lb i - x i ≤ 0 := sub_nonpos.mpr hxi.1
  have h2 : 0 ≤ X.ub i - x i := sub_nonneg.mpr hxi.2
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hα i) h1) h2

/-- The $\alpha$BB convex underestimator $\widebreve{g}(x) = g(x) + \sum_{i=1}^n \alpha_i
(x^{lb}_i - x_i)(x^{ub}_i - x_i)$ of $g$ on $\mathbb{X}$. -/
@[expose] def alphaBBUnderestimator {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Hyperrect n) (α : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g x + alphaBBPerturbation X α x

lemma alphaBBUnderestimator_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Hyperrect n) (α : Fin n → ℝ) :
    alphaBBUnderestimator g X α = fun x ↦ g x + alphaBBPerturbation X α x :=
  rfl

@[simp]
lemma alphaBBUnderestimator_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Hyperrect n) (α : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    alphaBBUnderestimator g X α x = g x + alphaBBPerturbation X α x :=
  rfl

/-- For $\alpha_i \ge 0$, the $\alpha$BB underestimator satisfies $\widebreve{g}(x) \le g(x)$
for every $x \in \mathbb{X}$. -/
theorem alphaBBUnderestimator_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Hyperrect n} {α : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hα : ∀ i : Fin n, 0 ≤ α i) (hx : x ∈ X.toSet) :
    alphaBBUnderestimator g X α x ≤ g x := by
  rw [alphaBBUnderestimator_apply]
  linarith [alphaBBPerturbation_nonpos hα hx]

/-! ### Local Soundness of Subdomain Cases (A) and (B) -/

/-- Local soundness of Case (B): if $\widebreve{h}_-$ underestimates $-h$ on $\mathbb{X}$ and the
feasible set $\{x \in \mathbb{X} \mid \widebreve{h}_-(x) \le 0\}$ is empty, then $\mathbb{X}$ is
disjoint from $\mathcal{C} = \{x \mid h(x) \ge 0\}$. -/
theorem caseB_subdomain_disjoint {n : ℕ}
    {h h_neg_breve : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Hyperrect n}
    (hh_under : ∀ x ∈ X.toSet, h_neg_breve x ≤ -h x)
    (hinfeas : {x ∈ X.toSet | h_neg_breve x ≤ 0} = ∅) :
    Disjoint X.toSet (zeroSuperlevelSet h) := by
  rw [Set.disjoint_left]
  intro x hxX hxC
  have hhx : 0 ≤ h x := mem_zeroSuperlevelSet.mp hxC
  have hbreve : h_neg_breve x ≤ 0 := by linarith [hh_under x hxX]
  have hmem : x ∈ {y ∈ X.toSet | h_neg_breve y ≤ 0} := ⟨hxX, hbreve⟩
  rw [hinfeas] at hmem
  exact Set.notMem_empty x hmem

/-- Local soundness of Case (A): if $\widebreve{h}_-$, $\widebreve{\mathcal{F}}_1$, and
$\widebreve{\mathcal{F}}_2$ underestimate $-h$, $-\|\nabla h\|$, and $\mathcal{H}(\cdot, u^*) -
\widetilde{L}_h w_{\max}$ on $\mathbb{X}$, with $-\widetilde{L}_h \le \widebreve{\mathcal{F}}_1$
and $0 \le \widebreve{\mathcal{F}}_2$ on $\{x \in \mathbb{X} \mid \widebreve{h}_-(x) \le 0\}$,
then every $x \in \mathbb{X} \cap \mathcal{C}$ satisfies $\|\nabla h(x)\| \le \widetilde{L}_h$
and $\mathcal{H}(x, u^*) \ge \widetilde{L}_h w_{\max}$. -/
theorem caseA_subdomain_verified {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_neg_breve F1_breve F2_breve : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {X : Hyperrect n}
    {u_star : EuclideanSpace ℝ (Fin m)}
    (hh_under : ∀ x ∈ X.toSet, h_neg_breve x ≤ -h x)
    (hF1_under : ∀ x ∈ X.toSet, F1_breve x ≤ -‖fderiv ℝ h x‖)
    (hF1_min : ∀ x ∈ X.toSet, h_neg_breve x ≤ 0 → -L_tilde_h ≤ F1_breve x)
    (hu_star : u_star ∈ U)
    (hF2_under : ∀ x ∈ X.toSet, F2_breve x ≤ step2Obj f h γ L_tilde_h w_max x u_star)
    (hF2_min : ∀ x ∈ X.toSet, h_neg_breve x ≤ 0 → 0 ≤ F2_breve x) :
    ∀ x ∈ X.toSet ∩ zeroSuperlevelSet h,
      ‖fderiv ℝ h x‖ ≤ L_tilde_h ∧
        ∃ u ∈ U, L_tilde_h * w_max ≤ rdtcbfOperator f h γ x u := by
  rintro x ⟨hxX, hxC⟩
  have hhx : 0 ≤ h x := mem_zeroSuperlevelSet.mp hxC
  have hbreve : h_neg_breve x ≤ 0 := by linarith [hh_under x hxX]
  refine ⟨?_, ⟨u_star, hu_star, ?_⟩⟩
  · have h1 := hF1_min x hxX hbreve
    have h2 := hF1_under x hxX
    linarith
  · have h1 := hF2_min x hxX hbreve
    have h2 := hF2_under x hxX
    simp only [step2Obj_apply] at h2
    linarith

/-! ### Hyperrectangle Bisection and Stopping Criterion -/

/-- Coordinate bisection of a hyperrectangle $\mathbb{X}$ along axis $j \in \{1, \dots, n\}$ at
the midpoint $(x^{lb}_j + x^{ub}_j) / 2$. -/
@[expose] noncomputable def Hyperrect.bisect {n : ℕ} (X : Hyperrect n) (j : Fin n) :
    Hyperrect n × Hyperrect n :=
  let mid_j := (X.lb j + X.ub j) / 2
  let left : Hyperrect n :=
    { lb := X.lb
      ub := WithLp.toLp 2 fun i ↦ if i = j then mid_j else X.ub i
      le_bounds := fun i ↦ by
        dsimp only
        split_ifs with hij
        · subst hij
          have h := X.le_bounds i
          dsimp only [mid_j]
          linarith
        · exact X.le_bounds i }
  let right : Hyperrect n :=
    { lb := WithLp.toLp 2 fun i ↦ if i = j then mid_j else X.lb i
      ub := X.ub
      le_bounds := fun i ↦ by
        dsimp only
        split_ifs with hij
        · subst hij
          have h := X.le_bounds i
          dsimp only [mid_j]
          linarith
        · exact X.le_bounds i }
  (left, right)

@[simp]
lemma Hyperrect.bisect_fst_lb {n : ℕ} (X : Hyperrect n) (j i : Fin n) :
    (X.bisect j).1.lb i = X.lb i :=
  rfl

@[simp]
lemma Hyperrect.bisect_fst_ub {n : ℕ} (X : Hyperrect n) (j i : Fin n) :
    (X.bisect j).1.ub i = if i = j then (X.lb j + X.ub j) / 2 else X.ub i :=
  rfl

@[simp]
lemma Hyperrect.bisect_snd_lb {n : ℕ} (X : Hyperrect n) (j i : Fin n) :
    (X.bisect j).2.lb i = if i = j then (X.lb j + X.ub j) / 2 else X.lb i :=
  rfl

@[simp]
lemma Hyperrect.bisect_snd_ub {n : ℕ} (X : Hyperrect n) (j i : Fin n) :
    (X.bisect j).2.ub i = X.ub i :=
  rfl

/-- Bisecting a hyperrectangle along any coordinate partitions its underlying set into the union
of its two children. -/
theorem Hyperrect.toSet_bisect {n : ℕ} (X : Hyperrect n) (j : Fin n) :
    X.toSet = (X.bisect j).1.toSet ∪ (X.bisect j).2.toSet := by
  ext x
  simp only [Hyperrect.mem_toSet, Set.mem_union, Hyperrect.bisect_fst_lb,
    Hyperrect.bisect_fst_ub, Hyperrect.bisect_snd_lb, Hyperrect.bisect_snd_ub]
  constructor
  · intro hx
    by_cases hle : x j ≤ (X.lb j + X.ub j) / 2
    · left
      intro i
      split_ifs with hij
      · subst hij
        exact ⟨(hx i).1, hle⟩
      · exact hx i
    · right
      intro i
      split_ifs with hij
      · subst hij
        exact ⟨by linarith, (hx i).2⟩
      · exact hx i
  · rintro (h1 | h2) i
    · have hi := h1 i
      split_ifs at hi with hij
      · subst hij
        have hb := X.le_bounds i
        exact ⟨hi.1, by linarith⟩
      · exact hi
    · have hi := h2 i
      split_ifs at hi with hij
      · subst hij
        have hb := X.le_bounds i
        exact ⟨by linarith, hi.2⟩
      · exact hi

/-- Bisecting along coordinate $j$ reduces the squared diagonal diameter of the left child by
$(3/4)(x^{ub}_j - x^{lb}_j)^2$. -/
theorem Hyperrect.diamSq_bisect_fst {n : ℕ} (X : Hyperrect n) (j : Fin n) :
    (X.bisect j).1.diamSq = X.diamSq - (3 / 4) * (X.ub j - X.lb j) ^ 2 := by
  rw [Hyperrect.diamSq_def, Hyperrect.diamSq_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hsum :
      ∑ i ∈ Finset.univ.erase j, ((X.bisect j).1.ub i - (X.bisect j).1.lb i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j, (X.ub i - X.lb i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [hij]
  rw [hsum]
  simp only [Hyperrect.bisect_fst_ub, ↓reduceIte, Hyperrect.bisect_fst_lb]
  ring

/-- Bisecting along coordinate $j$ reduces the squared diagonal diameter of the right child by
$(3/4)(x^{ub}_j - x^{lb}_j)^2$. -/
theorem Hyperrect.diamSq_bisect_snd {n : ℕ} (X : Hyperrect n) (j : Fin n) :
    (X.bisect j).2.diamSq = X.diamSq - (3 / 4) * (X.ub j - X.lb j) ^ 2 := by
  rw [Hyperrect.diamSq_def, Hyperrect.diamSq_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hsum :
      ∑ i ∈ Finset.univ.erase j, ((X.bisect j).2.ub i - (X.bisect j).2.lb i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j, (X.ub i - X.lb i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [hij]
  rw [hsum]
  simp only [Hyperrect.bisect_snd_ub, Hyperrect.bisect_snd_lb, ↓reduceIte]
  ring

/-- For $n > 0$, bisecting along a coordinate maximizing $(x^{ub}_i - x^{lb}_i)^2$ shrinks the
squared diagonal diameter of both children by a factor of at least $1 - 3/(4n)$. -/
theorem Hyperrect.diamSq_bisect_longest {n : ℕ} (hn : 0 < n) (X : Hyperrect n) :
    ∃ j : Fin n,
      (X.bisect j).1.diamSq ≤ (1 - 3 / (4 * (n : ℝ))) * X.diamSq ∧
        (X.bisect j).2.diamSq ≤ (1 - 3 / (4 * (n : ℝ))) * X.diamSq := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  rcases Finset.exists_max_image Finset.univ (fun i : Fin n ↦ (X.ub i - X.lb i) ^ 2) huniv
    with ⟨j, _, hj⟩
  have hsum_le : X.diamSq ≤ (n : ℝ) * (X.ub j - X.lb j) ^ 2 := by
    calc
      X.diamSq = ∑ i : Fin n, (X.ub i - X.lb i) ^ 2 := rfl
      _ ≤ ∑ _i : Fin n, (X.ub j - X.lb j) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hj i (Finset.mem_univ i)
      _ = (n : ℝ) * (X.ub j - X.lb j) ^ 2 := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_edge : (1 / (n : ℝ)) * X.diamSq ≤ (X.ub j - X.lb j) ^ 2 := by
    rw [one_div, inv_mul_le_iff₀ hn_pos]
    exact hsum_le
  have h_shrink : (3 / (4 * (n : ℝ))) * X.diamSq ≤ (3 / 4) * (X.ub j - X.lb j) ^ 2 := by
    have heq : (3 / (4 * (n : ℝ))) * X.diamSq = (3 / 4) * ((1 / (n : ℝ)) * X.diamSq) := by
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left h_edge (by norm_num)
  refine ⟨j, ?_, ?_⟩
  · rw [X.diamSq_bisect_fst j]
    linarith
  · rw [X.diamSq_bisect_snd j]
    linarith

/-- Finite-time termination of longest-edge bisection (`eq:verification:stopping-criterion`): for
any $\epsilon > 0$, there is an explicit depth $K \in \mathbb{N}$ after which any sequence of
hyperrectangles shrinking by $1 - 3/(4n)$ per step satisfies
$\sum_{i=1}^n (x^{ub,(k)}_i - x^{lb,(k)}_i)^2 \le \epsilon$. -/
theorem Hyperrect.exists_iter_bisect_diamSq_le {n : ℕ} (hn : 0 < n) (X : Hyperrect n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ seq : ℕ → Hyperrect n,
      seq 0 = X →
      (∀ k : ℕ, (seq (k + 1)).diamSq ≤ (1 - 3 / (4 * (n : ℝ))) * (seq k).diamSq) →
      (seq K).diamSq ≤ ε := by
  let r : ℝ := 1 - 3 / (4 * (n : ℝ))
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [sub_lt_self_iff]
    positivity
  have hpow_le : ∀ (seq : ℕ → Hyperrect n),
      seq 0 = X →
      (∀ k : ℕ, (seq (k + 1)).diamSq ≤ r * (seq k).diamSq) →
      ∀ k : ℕ, (seq k).diamSq ≤ r ^ k * X.diamSq := by
    intro seq h0 hstep k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      calc
        (seq (k + 1)).diamSq ≤ r * (seq k).diamSq := hstep k
        _ ≤ r * (r ^ k * X.diamSq) := mul_le_mul_of_nonneg_left ih hr_nonneg
        _ = r ^ (k + 1) * X.diamSq := by ring
  rcases eq_or_lt_of_le X.diamSq_nonneg with h0_eq | h0_pos
  · refine ⟨0, fun seq h0 _ ↦ ?_⟩
    rw [h0, ← h0_eq]
    exact le_of_lt hε
  · have hε_div : 0 < ε / X.diamSq := div_pos hε h0_pos
    rcases exists_pow_lt_of_lt_one hε_div hr_lt_one with ⟨K, hK⟩
    refine ⟨K, fun seq h0 hstep ↦ ?_⟩
    have hk_bound := hpow_le seq h0 hstep K
    have hmul : r ^ K * X.diamSq < ε := (lt_div_iff₀ h0_pos).mp hK
    linarith

/-! ### Branch-and-Bound Partition Certificates and Overall Soundness -/

/-- Certificate that a hyperrectangle subdomain $\mathbb{X}^{(k)}$ is approved by Step III of
Algorithm 1 (`Verify_R-DTCBF`), either via Case (A) or via Case (B). -/
inductive SubdomainCert {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_tilde_h w_max : ℝ)
    (X : Hyperrect n) : Type where
  /-- Case (A): $\widetilde{L}_h \ge -\widebreve{\mathcal{F}}_1^{*,(k)}$ and
  $\widebreve{\mathcal{F}}_2^{*,(k)} \ge 0$ on $\mathbb{X}^{(k)} \cap \{\widebreve{h}_-^{(k)} \le
  0\}$. -/
  | caseA
      (h_neg_breve F1_breve F2_breve : EuclideanSpace ℝ (Fin n) → ℝ)
      (u_star : EuclideanSpace ℝ (Fin m))
      (hh_under : ∀ x ∈ X.toSet, h_neg_breve x ≤ -h x)
      (hF1_under : ∀ x ∈ X.toSet, F1_breve x ≤ -‖fderiv ℝ h x‖)
      (hF1_min : ∀ x ∈ X.toSet, h_neg_breve x ≤ 0 → -L_tilde_h ≤ F1_breve x)
      (hu_star : u_star ∈ U)
      (hF2_under : ∀ x ∈ X.toSet,
        F2_breve x ≤ step2Obj f h γ L_tilde_h w_max x u_star)
      (hF2_min : ∀ x ∈ X.toSet, h_neg_breve x ≤ 0 → 0 ≤ F2_breve x) :
      SubdomainCert f U h γ L_tilde_h w_max X
  /-- Case (B): $\{x \in \mathbb{X}^{(k)} \mid \widebreve{h}_-^{(k)}(x) \le 0\} = \emptyset$, so
  $\mathbb{X}^{(k)}$ lies outside $\mathcal{C}$. -/
  | caseB
      (h_neg_breve : EuclideanSpace ℝ (Fin n) → ℝ)
      (hh_under : ∀ x ∈ X.toSet, h_neg_breve x ≤ -h x)
      (hinfeas : {x ∈ X.toSet | h_neg_breve x ≤ 0} = ∅) :
      SubdomainCert f U h γ L_tilde_h w_max X

/-- Every leaf subdomain certificate implies $\|\nabla h(x)\| \le \widetilde{L}_h$ and
$\exists u \in \mathbb{U},\, \mathcal{H}(x, u) \ge \widetilde{L}_h w_{\max}$ on
$\mathbb{X}^{(k)} \cap \mathcal{C}$. -/
theorem SubdomainCert.sound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {X : Hyperrect n}
    (cert : SubdomainCert f U h γ L_tilde_h w_max X) :
    ∀ x ∈ X.toSet ∩ zeroSuperlevelSet h,
      ‖fderiv ℝ h x‖ ≤ L_tilde_h ∧
        ∃ u ∈ U, L_tilde_h * w_max ≤ rdtcbfOperator f h γ x u := by
  cases cert with
  | caseA h_neg_breve F1_breve F2_breve u_star hh hF1u hF1m hu hF2u hF2m =>
    exact caseA_subdomain_verified hh hF1u hF1m hu hF2u hF2m
  | caseB h_neg_breve hh hinfeas =>
    intro x hx
    exact False.elim ((Set.disjoint_left.mp (caseB_subdomain_disjoint hh hinfeas)) hx.1 hx.2)

/-- Binary branch-and-bound partition tree certifying a root hyperrectangle $\mathbb{X}$ in
Algorithm 1 (`Verify_R-DTCBF`). -/
inductive VerifyPartitionTree {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_tilde_h w_max : ℝ) : Hyperrect n → Type where
  /-- Approved leaf subdomain. -/
  | leaf {X : Hyperrect n}
      (cert : SubdomainCert f U h γ L_tilde_h w_max X) :
      VerifyPartitionTree f U h γ L_tilde_h w_max X
  /-- Internal bisection node splitting $\mathbb{X}$ along coordinate $j$. -/
  | split {X : Hyperrect n} (j : Fin n)
      (left : VerifyPartitionTree f U h γ L_tilde_h w_max (X.bisect j).1)
      (right : VerifyPartitionTree f U h γ L_tilde_h w_max (X.bisect j).2) :
      VerifyPartitionTree f U h γ L_tilde_h w_max X

/-- Union of all leaf hyperrectangles in a verification partition tree. -/
@[expose] noncomputable def VerifyPartitionTree.CoveredSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {X : Hyperrect n} :
    VerifyPartitionTree f U h γ L_tilde_h w_max X → Set (EuclideanSpace ℝ (Fin n))
  | .leaf _ => X.toSet
  | .split _ left right => left.CoveredSet ∪ right.CoveredSet

@[simp]
lemma VerifyPartitionTree.coveredSet_leaf {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {X : Hyperrect n}
    (cert : SubdomainCert f U h γ L_tilde_h w_max X) :
    (VerifyPartitionTree.leaf cert).CoveredSet = X.toSet :=
  rfl

@[simp]
lemma VerifyPartitionTree.coveredSet_split {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {X : Hyperrect n}
    (j : Fin n)
    (left : VerifyPartitionTree f U h γ L_tilde_h w_max (X.bisect j).1)
    (right : VerifyPartitionTree f U h γ L_tilde_h w_max (X.bisect j).2) :
    (VerifyPartitionTree.split j left right).CoveredSet = left.CoveredSet ∪ right.CoveredSet :=
  rfl

/-- The leaves of any verification partition tree exactly cover the root hyperrectangle
$\mathbb{X}$. -/
theorem VerifyPartitionTree.coveredSet_eq_toSet {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {X : Hyperrect n}
    (T : VerifyPartitionTree f U h γ L_tilde_h w_max X) :
    T.CoveredSet = X.toSet := by
  induction T with
  | leaf _ => rfl
  | split j left right ih_l ih_r =>
    rw [VerifyPartitionTree.coveredSet_split, ih_l, ih_r, ← Hyperrect.toSet_bisect]

/-- Soundness of a verification partition tree on $\mathbb{X}$: for every
$x \in \mathbb{X} \cap \mathcal{C}$, $\|\nabla h(x)\| \le \widetilde{L}_h$ and there exists
$u \in \mathbb{U}$ with $\mathcal{H}(x, u) \ge \widetilde{L}_h w_{\max}$. -/
theorem VerifyPartitionTree.sound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {X : Hyperrect n}
    (T : VerifyPartitionTree f U h γ L_tilde_h w_max X) :
    ∀ x ∈ X.toSet ∩ zeroSuperlevelSet h,
      ‖fderiv ℝ h x‖ ≤ L_tilde_h ∧
        ∃ u ∈ U, L_tilde_h * w_max ≤ rdtcbfOperator f h γ x u := by
  induction T with
  | leaf cert => exact cert.sound
  | @split X' j left right ih_l ih_r =>
    intro x hx
    have hx_union : x ∈ (X'.bisect j).1.toSet ∪ (X'.bisect j).2.toSet := by
      rw [← Hyperrect.toSet_bisect]
      exact hx.1
    rcases hx_union with hx1 | hx2
    · exact ih_l x ⟨hx1, hx.2⟩
    · exact ih_r x ⟨hx2, hx.2⟩

/-- Certificate returned by `Verify_Safety` (Line 3 of Algorithm 2) confirming that
$\mathcal{C} = \{x \mid h(x) \ge 0\} \subseteq \mathcal{S} = \{x \mid \forall i, s_i(x) \ge 0\}$. -/
structure SafetyVerifyCert {n n_s : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Fin n_s → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- Nonnegativity of every safe-set constraint $s_i(x)$ on $\mathcal{C}$. -/
  safe_on_superlevel : ∀ i : Fin n_s, ∀ x ∈ zeroSuperlevelSet h, 0 ≤ s i x

/-- Any `SafetyVerifyCert` implies $\mathcal{C} \subseteq \mathcal{S}$. -/
theorem SafetyVerifyCert.subset_safeSet {n n_s : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Fin n_s → EuclideanSpace ℝ (Fin n) → ℝ}
    (cert : SafetyVerifyCert h s) :
    zeroSuperlevelSet h ⊆ safeSet s :=
  fun x hx i ↦ cert.safe_on_superlevel i x hx

/-- Box-domain constructor for `SafetyVerifyCert`: if $\mathcal{C} \subseteq \mathbb{X}$ and
$s_i(x) \ge 0$ for all $i$ and all $x \in \mathbb{X}$ with $h(x) \ge 0$, then
`SafetyVerifyCert h s` holds. -/
theorem SafetyVerifyCert.ofBox {n n_s : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Fin n_s → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Hyperrect n}
    (hC_sub : zeroSuperlevelSet h ⊆ X.toSet)
    (h_box : ∀ i : Fin n_s, ∀ x ∈ X.toSet, 0 ≤ h x → 0 ≤ s i x) :
    SafetyVerifyCert h s :=
  ⟨fun i x hx ↦ h_box i x (hC_sub hx) (mem_zeroSuperlevelSet.mp hx)⟩

/-- Soundness of the overall verification algorithm (`Algorithm 2` / `Remark 2`): if
`SafetyVerifyCert` certifies $\mathcal{C} \subseteq \mathcal{S}$, a `VerifyPartitionTree`
certifies $\mathbb{X}$ containing the $w_{\max}$-fattening of $\mathcal{C}$ (on which $h$ is
differentiable with $\|\nabla h(x)\| \le \widetilde{L}_h$), $\mathbb{W}$ is bounded by
$w_{\max}$, $\gamma \in \mathcal{K}_\infty^{\le \mathrm{id}}$, and $\mathbb{U}$ is nonempty, then
$(h, \gamma)$ is a valid synthesis solution and R-DTCBF pair, $\mathcal{C}$ is robust controlled
invariant, and the system is $(\mathcal{S}, \mathcal{C})$-safe. -/
theorem verifyOverall_sound {n m n_s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {s : Fin n_s → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ : ℝ → ℝ}
    {L_tilde_h w_max : ℝ}
    {X : Hyperrect n}
    (hU : U.Nonempty)
    (hW : IsBoundedDisturbanceSet W w_max)
    (hγ : IsClassKInftyLeId γ)
    (hL : 0 ≤ L_tilde_h)
    (hdiff : ∀ x ∈ X.toSet, DifferentiableAt ℝ h x)
    (hgrad : ∀ x ∈ X.toSet, ‖fderiv ℝ h x‖ ≤ L_tilde_h)
    (hfat_sub : fattening (zeroSuperlevelSet h) w_max ⊆ X.toSet)
    (hsafe : SafetyVerifyCert h s)
    (T : VerifyPartitionTree f U h γ L_tilde_h w_max X) :
    IsValidSynthesisSolution f U w_max (safeSet s) h γ L_tilde_h ∧
      IsRDTCBFFor f U W h γ ∧
      IsRobustControlledInvariant f U W (zeroSuperlevelSet h) ∧
      IsRobustlySafe f U W (safeSet s) (zeroSuperlevelSet h) := by
  rcases (isBoundedDisturbanceSet_def W w_max).mp hW with ⟨hw_max, _⟩
  let C_nn : ℝ≥0 := ⟨L_tilde_h, hL⟩
  have hbound : ∀ x ∈ X.toSet, ‖fderiv ℝ h x‖₊ ≤ C_nn := fun x hx ↦ hgrad x hx
  have hlip_box : LipschitzOnWith C_nn h X.toSet :=
    X.convex_toSet.lipschitzOnWith_of_nnNorm_fderiv_le hdiff hbound
  have hlip_fat : IsLipschitzOnReal L_tilde_h h (fattening (zeroSuperlevelSet h) w_max) :=
    (isLipschitzOnReal_iff_lipschitzOnWith L_tilde_h h _).mpr ⟨hL, hlip_box.mono hfat_sub⟩
  have hop : ∀ x ∈ zeroSuperlevelSet h, ∃ u ∈ U, L_tilde_h * w_max ≤ rdtcbfOperator f h γ x u := by
    intro x hxC
    have hxX : x ∈ X.toSet := hfat_sub (subset_fattening hw_max hxC)
    exact (T.sound x ⟨hxX, hxC⟩).2
  have hsub : zeroSuperlevelSet h ⊆ safeSet s := hsafe.subset_safeSet
  have hsol : IsValidSynthesisSolution f U w_max (safeSet s) h γ L_tilde_h :=
    ⟨hγ, hlip_fat, hop, hsub⟩
  rcases sufficient_rdtcbf_safety hU hW hγ hlip_fat hop with ⟨hrdtcbf, hinv, hrob⟩
  exact ⟨hsol, hrdtcbf, hinv, hrob hsub⟩

end Papers.arxiv_2506_13011
