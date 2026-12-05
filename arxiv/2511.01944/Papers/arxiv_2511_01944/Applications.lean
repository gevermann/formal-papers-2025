module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Oberta, "On the existence of
   solutions of fractional differential equations in Banach spaces", arXiv:2511.01944v1,
   https://arxiv.org/abs/2511.01944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01944.DiscretePLaplacian
public import Papers.arxiv_2511_01944.Existence

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local Solvability of Countable Fractional Systems and Semi-Discrete $p$-Laplacian PDEs in $c_0$

Formalizes Sections 4.2, 4.3, and the continuous-boundary extension in Section 5 of Dušan Oberta,
*On the existence of solutions of fractional differential equations in Banach spaces*
(`arXiv:2511.01944v1`), under standard Lean axioms in the Banach sequence space
$c_0 = C_0(\mathbb{N}, \mathbb{R})$:

1. Coordinatewise projection of Banach-space Caputo solutions in $C_0(\mathbb{N}, \mathbb{R})$ to
   countable systems of scalar Caputo fractional differential equations;
2. Local existence of solutions to countable Caputo initial value problems in $c_0$ under uniform
   continuity and coordinate-tail growth bounds with superlinear exponent $\lambda \ge 1$;
3. Local solvability of the spatially semi-discretised one-dimensional Caputo fractional
   $p$-Laplacian diffusion equation on $[0, \infty)$ for both continuous Dirichlet boundary data
   $\psi \in C([0, T], \mathbb{R})$ and homogeneous boundary data $\psi \equiv 0$;
4. A concrete infinite-dimensional, genuinely nonlinear ($p = 3$, $\lambda = 2$, $\alpha = 1/2$),
   temporally non-constant benchmark witness in $C_0(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `Papers.«arxiv-2511.01944».isCaputoIVPSolution_coord_of_c0`: equivalence bridge showing that any
  Banach-space Caputo initial value problem solution $u \in C([a, b], C_0(\mathbb{N}, \mathbb{R}))$
  induces scalar Caputo differentiability and coordinatewise differential equations on every
  component $t \mapsto u(t)_j$.
- `Papers.«arxiv-2511.01944».c0ExistenceBound`,
  `Papers.«arxiv-2511.01944».exists_local_caputoIVPSolution_c0`,
  `Papers.«arxiv-2511.01944».c0ExistenceStep`,
  `Papers.«arxiv-2511.01944».exists_local_caputoIVPSolution_c0_of_nonneg`: norm bound
  $M = P + Q (\|\varphi\|_{c_0} + \beta)^\lambda$, local existence in $C_0(\mathbb{N}, \mathbb{R})$
  with explicit step size
  $\delta = \min\{\delta^*, (\frac{\beta}{M}\Gamma(\alpha + 1))^{1/\alpha}\}$ when $M > 0$, and
  unconditional local existence across all $P, Q \ge 0$ (including $P = Q = 0$).
- `Papers.«arxiv-2511.01944».exists_local_caputoIVPSolution_semiDiscretePLaplacian`,
  `Papers.«arxiv-2511.01944».exists_local_caputoIVPSolution_semiDiscretePLaplacian_zero`,
  `Papers.«arxiv-2511.01944».exists_local_caputoIVPSolution_semiDiscretePLaplacian_homogeneous`:
  local existence for the semi-discrete fractional $p$-Laplacian system in $c_0$ under continuous
  or homogeneous Dirichlet boundary data, plus an explicit-step specialization for homogeneous
  forcing and boundary data.
- `Papers.«arxiv-2511.01944».cubicBenchmarkInit`,
  `Papers.«arxiv-2511.01944».cubicBenchmarkDiffusivity`,
  `Papers.«arxiv-2511.01944».cubicBenchmarkForcing`,
  `Papers.«arxiv-2511.01944».exists_nondegenerate_semiDiscrete_cubic_solution`: concrete
  non-degenerate cubic ($p = 3$, $\alpha = 1/2$) semi-discrete benchmark in $C_0(\mathbb{N},
  \mathbb{R})$ with strictly positive infinite-support initial data and non-constant evolution.

## Source correspondence

* `main.tex` (`\label{sec_04_02}`, `\label{sec_04_03}`, and
  Section 5 line 1070):
  - `\label{eq_04_08}`: `isCaputoIVPSolution_coord_of_c0`.
  - `\label{eq_04_09}` & `\label{thm_17}`: `c0ExistenceBound`, `c0ExistenceBound_def`,
    `c0ExistenceBound_nonneg`, `c0ExistenceBound_pos_of_pos_left`,
    `c0ExistenceBound_pos_of_pos_right`, `exists_local_caputoIVPSolution_c0`, `c0ExistenceStep`,
    `exists_local_caputoIVPSolution_c0_of_nonneg`.
  - `\label{eq_04_12}`, `\label{eq_04_13}`, `\label{ex_01}` & Section 5 (line 1070):
    `exists_local_caputoIVPSolution_semiDiscretePLaplacian`,
    `exists_local_caputoIVPSolution_semiDiscretePLaplacian_zero`,
    `exists_local_caputoIVPSolution_semiDiscretePLaplacian_homogeneous`,
    `exists_nondegenerate_semiDiscrete_cubic_solution`.
-/

public section

open Filter Function MeasureTheory Metric Set Bornology
open scoped NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2511_01944

/-! ### Coordinatewise Caputo Equivalence in $c_0 = C_0(\mathbb{N}, \mathbb{R})$ -/

section CoordCaputo

private noncomputable def evalCoordCLM (j : ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun u ↦ by
      rw [one_mul]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm u j

@[simp]
private lemma evalCoordCLM_apply (j : ℕ) (u : C₀(ℕ, ℝ)) : evalCoordCLM j u = u j :=
  rfl

private lemma evalCoord_unitalRiemannLiouvilleIntegral {α a b t : ℝ} (hα : 0 < α)
    {g : ℝ → C₀(ℕ, ℝ)} (hg : ContinuousOn g (Icc a b)) (ht : t ∈ Icc a b) (j : ℕ) :
    unitalRiemannLiouvilleIntegral α a g t j =
      unitalRiemannLiouvilleIntegral α a (fun s ↦ g s j) t := by
  have hg_at : ContinuousOn g (Icc a t) := hg.mono (Icc_subset_Icc_right ht.2)
  have hint : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • g s) (Ioo a t) :=
    riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα hg_at)
  rw [← evalCoordCLM_apply, unitalRiemannLiouvilleIntegral_of_pos hα,
    unitalRiemannLiouvilleIntegral_of_pos hα, riemannLiouvilleIntegral_def,
    riemannLiouvilleIntegral_def, ← (evalCoordCLM j).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, evalCoordCLM_apply]

/-- Coordinatewise Caputo system characterization for solutions in $C_0(\mathbb{N}, \mathbb{R})$:
if $a < b$, $0 < \alpha < 1$, and $u \in C([a, b], C_0(\mathbb{N}, \mathbb{R}))$ solves the
Banach-space Caputo initial value problem ${}^C D^\alpha_a u(t) = f(t, u(t))$, $u(a) = \varphi$,
then for every index $j \in \mathbb{N}$ the scalar coordinate path
$s \mapsto (\mathrm{IccExtend}\,u)(s)_j$ admits a Caputo fractional derivative on $[a, b]$ whose
value at each $t \in [a, b]$ agrees with both $({}^C D^\alpha_a u(t))_j$ and $f(t, u(t))_j$, and
satisfies $u(a)_j = \varphi_j$. -/
theorem isCaputoIVPSolution_coord_of_c0 {α a b : ℝ} (hab : a < b) (hα₀ : 0 < α) (hα₁ : α < 1)
    {f : ℝ × C₀(ℕ, ℝ) → C₀(ℕ, ℝ)} {φ : C₀(ℕ, ℝ)} {u : C(Icc a b, C₀(ℕ, ℝ))}
    (hu : IsCaputoIVPSolution α a b hab.le f φ u) (j : ℕ) :
    HasCaputoIntervalDerivOn α a b (fun s ↦ IccExtend hab.le u s j) ∧
      ContinuousOn (caputoIntervalDeriv α a b (fun s ↦ IccExtend hab.le u s j)) (Icc a b) ∧
      (∀ t : Icc a b,
        caputoIntervalDeriv α a b (fun s ↦ IccExtend hab.le u s j) t.1 = f (t.1, u t) j) ∧
      (∀ t : Icc a b,
        caputoIntervalDeriv α a b (IccExtend hab.le u) t.1 j = f (t.1, u t) j) ∧
      u ⟨a, left_mem_Icc.mpr hab.le⟩ j = φ j := by
  obtain ⟨-, hcap_cont, hcap_eq, hu_a⟩ := isCaputoIVPSolution_iff.mp hu
  have hfu_cont : ContinuousOn (fun s ↦ f (s, IccExtend hab.le u s)) (Icc a b) :=
    hcap_cont.congr fun s hs ↦ by
      rw [IccExtend_of_mem hab.le u hs, ← hcap_eq ⟨s, hs⟩]
  have hvolt := (isCaputoIVPSolution_iff_isVolterraSolution hab hα₀ hα₁ hfu_cont).mp hu
  rw [isVolterraSolution_iff] at hvolt
  let uj : C(Icc a b, ℝ) := ⟨fun t ↦ u t j, (evalCoordCLM j).continuous.comp u.continuous⟩
  have huj_ext : (fun s ↦ IccExtend hab.le u s j) = IccExtend hab.le uj := by
    ext s; rfl
  let fj : ℝ × ℝ → ℝ := fun p ↦ f (p.1, IccExtend hab.le u p.1) j
  have hfj_cont : ContinuousOn (fun s ↦ fj (s, IccExtend hab.le uj s)) (Icc a b) :=
    (evalCoordCLM j).continuous.comp_continuousOn hfu_cont
  have huj_volt : IsVolterraSolution α a b hab.le fj (φ j) uj := by
    rw [isVolterraSolution_iff]
    intro t
    have ht_eq := congr_arg (fun x : C₀(ℕ, ℝ) ↦ x j) (hvolt t)
    change uj t = φ j + unitalRiemannLiouvilleIntegral α a
      (fun s ↦ f (s, IccExtend hab.le u s)) t.1 j at ht_eq
    rwa [evalCoord_unitalRiemannLiouvilleIntegral hα₀ hfu_cont t.2 j] at ht_eq
  have huj_cap := (isCaputoIVPSolution_iff_isVolterraSolution hab hα₀ hα₁ hfj_cont).mpr huj_volt
  obtain ⟨hhas_j, hcont_j, heq_j, hua_j⟩ := isCaputoIVPSolution_iff.mp huj_cap
  rw [← huj_ext] at hhas_j hcont_j heq_j
  refine ⟨hhas_j, hcont_j, fun t ↦ ?_, fun t ↦ congr_arg (fun x : C₀(ℕ, ℝ) ↦ x j) (hcap_eq t),
    hua_j⟩
  simpa only [fj, IccExtend_val] using heq_j t

end CoordCaputo

/-! ### Local Existence for Countable Fractional Systems in $c_0 = C_0(\mathbb{N}, \mathbb{R})$ -/

section SequenceSpaceExistence

/-- Norm upper bound $M = P + Q (\|\varphi\|_{c_0} + \beta)^\lambda$ for the right-hand side of a
countable Caputo fractional system on $[a, a + \delta^*] \times \overline{B}_{c_0}(\varphi,
\beta)$. -/
noncomputable def c0ExistenceBound (P Q : ℝ) (φ : C₀(ℕ, ℝ)) (β lam : ℝ) : ℝ :=
  P + Q * (‖φ‖ + β) ^ lam

/-- Definitional unfolding of `c0ExistenceBound`. -/
lemma c0ExistenceBound_def (P Q : ℝ) (φ : C₀(ℕ, ℝ)) (β lam : ℝ) :
    c0ExistenceBound P Q φ β lam = P + Q * (‖φ‖ + β) ^ lam := by
  rfl

/-- Non-negativity of `c0ExistenceBound` when $P \ge 0$, $Q \ge 0$, and $\beta \ge 0$. -/
theorem c0ExistenceBound_nonneg {P Q β : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hβ : 0 ≤ β)
    (φ : C₀(ℕ, ℝ)) (lam : ℝ) :
    0 ≤ c0ExistenceBound P Q φ β lam := by
  rw [c0ExistenceBound_def]
  have hbase : 0 ≤ ‖φ‖ + β := add_nonneg (norm_nonneg φ) hβ
  exact add_nonneg hP (mul_nonneg hQ (Real.rpow_nonneg hbase lam))

/-- Strict positivity of `c0ExistenceBound` when $P > 0$, $Q \ge 0$, and $\beta \ge 0$. -/
theorem c0ExistenceBound_pos_of_pos_left {P Q β : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hβ : 0 ≤ β)
    (φ : C₀(ℕ, ℝ)) (lam : ℝ) :
    0 < c0ExistenceBound P Q φ β lam := by
  rw [c0ExistenceBound_def]
  have hbase : 0 ≤ ‖φ‖ + β := add_nonneg (norm_nonneg φ) hβ
  exact add_pos_of_pos_of_nonneg hP (mul_nonneg hQ (Real.rpow_nonneg hbase lam))

/-- Strict positivity of `c0ExistenceBound` when $P \ge 0$, $Q > 0$, and $\beta > 0$. -/
theorem c0ExistenceBound_pos_of_pos_right {P Q β : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q) (hβ : 0 < β)
    (φ : C₀(ℕ, ℝ)) (lam : ℝ) :
    0 < c0ExistenceBound P Q φ β lam := by
  rw [c0ExistenceBound_def]
  have hbase : 0 < ‖φ‖ + β := add_pos_of_nonneg_of_pos (norm_nonneg φ) hβ
  exact add_pos_of_nonneg_of_pos hP (mul_pos hQ (Real.rpow_pos_of_pos hbase lam))

/-- For $P \ge 0$, $Q \ge 0$, and $\beta > 0$, `c0ExistenceBound P Q φ β lam = 0` holds if and only
if $P = 0$ and $Q = 0$. -/
theorem c0ExistenceBound_eq_zero_iff {P Q β : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hβ : 0 < β)
    (φ : C₀(ℕ, ℝ)) (lam : ℝ) :
    c0ExistenceBound P Q φ β lam = 0 ↔ P = 0 ∧ Q = 0 := by
  rw [c0ExistenceBound_def]
  have hpow_pos : 0 < (‖φ‖ + β) ^ lam :=
    Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (norm_nonneg φ) hβ) lam
  have hterm_nn : 0 ≤ Q * (‖φ‖ + β) ^ lam := mul_nonneg hQ hpow_pos.le
  constructor
  · intro h0
    have hP0 : P = 0 := by linarith
    have hQpow : Q * (‖φ‖ + β) ^ lam = 0 := by linarith
    exact ⟨hP0, (mul_eq_zero.mp hQpow).resolve_right hpow_pos.ne'⟩
  · rintro ⟨rfl, rfl⟩
    simp

private noncomputable def seqTailSup (m : ℕ) (u : C₀(ℕ, ℝ)) : ℝ :=
  ⨆ i : {i : ℕ // m ≤ i}, |u i.1|

private noncomputable def setTailSup (X : Set C₀(ℕ, ℝ)) (m : ℕ) : ℝ :=
  ⨆ u : X, seqTailSup m u.1

private lemma bddAbove_seqTail (m : ℕ) (u : C₀(ℕ, ℝ)) :
    BddAbove (range fun i : {i : ℕ // m ≤ i} ↦ |u i.1|) :=
  ⟨‖u‖, by
    rintro _ ⟨i, rfl⟩
    simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm u i.1⟩

private lemma seqTailSup_nonneg (m : ℕ) (u : C₀(ℕ, ℝ)) : 0 ≤ seqTailSup m u :=
  (abs_nonneg (u m)).trans (le_ciSup (bddAbove_seqTail m u) ⟨m, le_rfl⟩)

private lemma seqTailSup_le_norm (m : ℕ) (u : C₀(ℕ, ℝ)) : seqTailSup m u ≤ ‖u‖ := by
  let _ : Nonempty {i : ℕ // m ≤ i} := ⟨⟨m, le_rfl⟩⟩
  refine ciSup_le fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm u i.1

private lemma bddAbove_setTail {X : Set C₀(ℕ, ℝ)} (hX : IsBounded X) (m : ℕ) :
    BddAbove (range fun u : X ↦ seqTailSup m u.1) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hX
  exact ⟨R, by rintro _ ⟨u, rfl⟩; exact (seqTailSup_le_norm m u.1).trans (hR u.1 u.2)⟩

private lemma setTailSup_nonneg {X : Set C₀(ℕ, ℝ)} (hX : IsNonemptyBounded X) (m : ℕ) :
    0 ≤ setTailSup X m := by
  obtain ⟨u₀, hu₀⟩ := hX.1
  exact (seqTailSup_nonneg m u₀).trans (le_ciSup (bddAbove_setTail hX.2 m) ⟨u₀, hu₀⟩)

private lemma norm_le_of_mem_closedBall_c0 {φ u : C₀(ℕ, ℝ)} {β : ℝ} (hu : u ∈ closedBall φ β) :
    ‖u‖ ≤ ‖φ‖ + β := by
  have hd : ‖u - φ‖ ≤ β := by rwa [mem_closedBall, dist_eq_norm] at hu
  linarith [norm_le_insert' u φ]

private lemma c0_rhs_norm_le {a δ_star β lam P Q : ℝ} (hβ : 0 ≤ β) (hlam : 1 ≤ lam)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (φ : C₀(ℕ, ℝ))
    {p q : ℕ → ℝ → ℝ} (hq_nn : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), 0 ≤ q j t)
    {k : ℕ → ℕ} {f : ℝ × C₀(ℕ, ℝ) → C₀(ℕ, ℝ)}
    (hf_coord : ∀ t ∈ Icc a (a + δ_star), ∀ u ∈ closedBall φ β, ∀ j : ℕ,
      |f (t, u) j| ≤ p j t + q j t * ⨆ i : {i : ℕ // k j ≤ i}, |u i.1| ^ lam)
    (hp_bdd : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), p j t ≤ P)
    (hq_bdd : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), q j t ≤ Q)
    {t : ℝ} (ht : t ∈ Icc a (a + δ_star)) {u : C₀(ℕ, ℝ)} (hu : u ∈ closedBall φ β) :
    ‖f (t, u)‖ ≤ c0ExistenceBound P Q φ β lam := by
  have hM_nn : 0 ≤ c0ExistenceBound P Q φ β lam := c0ExistenceBound_nonneg hP hQ hβ φ lam
  refine (ZeroAtInftyContinuousMap.norm_le hM_nn).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs, c0ExistenceBound_def]
  let _ : Nonempty {i : ℕ // k j ≤ i} := ⟨⟨k j, le_rfl⟩⟩
  have hu_norm : ‖u‖ ≤ ‖φ‖ + β := norm_le_of_mem_closedBall_c0 hu
  have hbase_nn : 0 ≤ ‖φ‖ + β := add_nonneg (norm_nonneg φ) hβ
  have hsup_le : (⨆ i : {i : ℕ // k j ≤ i}, |u i.1| ^ lam) ≤ (‖φ‖ + β) ^ lam := by
    refine ciSup_le fun i ↦ ?_
    have hi0 : |u i.1| ≤ ‖u‖ := by
      simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm u i.1
    exact Real.rpow_le_rpow (abs_nonneg _) (hi0.trans hu_norm) (by linarith)
  have hq_mul : q j t * (⨆ i : {i : ℕ // k j ≤ i}, |u i.1| ^ lam) ≤ Q * (‖φ‖ + β) ^ lam :=
    (mul_le_mul_of_nonneg_left hsup_le (hq_nn j t ht)).trans
      (mul_le_mul_of_nonneg_right (hq_bdd j t ht) (Real.rpow_nonneg hbase_nn lam))
  exact (hf_coord t ht u hu j).trans (add_le_add (hp_bdd j t ht) hq_mul)

private lemma tendsto_tailSup_seq_zero {g : ℕ → ℝ} (hg_nn : ∀ j : ℕ, 0 ≤ g j)
    {P : ℝ} (hg_bdd : ∀ j : ℕ, g j ≤ P) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ⨆ j : {j : ℕ // n ≤ j}, g j.1) atTop (𝓝 0) := by
  have hbdd : ∀ n : ℕ, BddAbove (range fun j : {j : ℕ // n ≤ j} ↦ g j.1) :=
    fun n ↦ ⟨P, by rintro _ ⟨j, rfl⟩; exact hg_bdd j.1⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  let _ : Nonempty {j : ℕ // n ≤ j} := ⟨⟨n, le_rfl⟩⟩
  have hnn : 0 ≤ ⨆ j : {j : ℕ // n ≤ j}, g j.1 :=
    (hg_nn n).trans (le_ciSup (hbdd n) ⟨n, le_rfl⟩)
  have hle : (⨆ j : {j : ℕ // n ≤ j}, g j.1) ≤ ε / 2 := by
    refine ciSup_le fun j ↦ ?_
    have hj := hN j.1 (hn.trans j.2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn j.1)] at hj
    exact hj.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle.trans_lt (half_lt_self hε)

private lemma c0_rhs_hausdorffNoncompactness_le {a δ_star β lam P Q : ℝ}
    (hβ : 0 ≤ β) (hlam : 1 ≤ lam) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (φ : C₀(ℕ, ℝ))
    {p q : ℕ → ℝ → ℝ}
    (hp_nn : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), 0 ≤ p j t)
    (hq_nn : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), 0 ≤ q j t)
    {k : ℕ → ℕ} (hk_mono : Monotone k) (hk_top : Tendsto k atTop atTop)
    {f : ℝ × C₀(ℕ, ℝ) → C₀(ℕ, ℝ)}
    (hf_coord : ∀ t ∈ Icc a (a + δ_star), ∀ u ∈ closedBall φ β, ∀ j : ℕ,
      |f (t, u) j| ≤ p j t + q j t * ⨆ i : {i : ℕ // k j ≤ i}, |u i.1| ^ lam)
    (hp_lim : ∀ t ∈ Icc a (a + δ_star), Tendsto (fun j : ℕ ↦ p j t) atTop (𝓝 0))
    (hp_bdd : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), p j t ≤ P)
    (hq_bdd : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), q j t ≤ Q)
    {t : ℝ} (ht : t ∈ Icc a (a + δ_star)) {X : Set C₀(ℕ, ℝ)}
    (hX_ne : X.Nonempty) (hX_sub : X ⊆ closedBall φ β) :
    hausdorffNoncompactness ((fun u ↦ f (t, u)) '' X) ≤
      Q * (hausdorffNoncompactness X) ^ lam := by
  have hX_bdd : IsNonemptyBounded X := ⟨hX_ne, isBounded_closedBall.subset hX_sub⟩
  set Y : Set C₀(ℕ, ℝ) := (fun u ↦ f (t, u)) '' X
  have hY_bdd : IsNonemptyBounded Y := by
    refine ⟨hX_ne.image _, isBounded_iff_forall_norm_le.mpr
      ⟨c0ExistenceBound P Q φ β lam, ?_⟩⟩
    rintro _ ⟨u, huX, rfl⟩
    exact c0_rhs_norm_le hβ hlam hP hQ φ hq_nn hf_coord hp_bdd hq_bdd ht (hX_sub huX)
  let tailP : ℕ → ℝ := fun n ↦ ⨆ j : {j : ℕ // n ≤ j}, p j.1 t
  have hbddP : ∀ n : ℕ, BddAbove (range fun j : {j : ℕ // n ≤ j} ↦ p j.1 t) :=
    fun n ↦ ⟨P, by rintro _ ⟨j, rfl⟩; exact hp_bdd j.1 t ht⟩
  have hstep : ∀ n : ℕ, setTailSup Y n ≤ tailP n + Q * (setTailSup X (k n)) ^ lam := fun n ↦ by
    let _ : Nonempty Y := hY_bdd.1.to_subtype
    refine ciSup_le fun y ↦ ?_
    obtain ⟨u, huX, hy⟩ := y.2
    let _ : Nonempty {j : ℕ // n ≤ j} := ⟨⟨n, le_rfl⟩⟩
    refine ciSup_le fun j ↦ ?_
    rw [← hy]
    have hp_le : p j.1 t ≤ tailP n := le_ciSup (hbddP n) j
    let _ : Nonempty {i : ℕ // k j.1 ≤ i} := ⟨⟨k j.1, le_rfl⟩⟩
    have hpow_le : (⨆ i : {i : ℕ // k j.1 ≤ i}, |u i.1| ^ lam) ≤
        (setTailSup X (k n)) ^ lam := by
      refine ciSup_le fun i ↦ ?_
      have hkn_i : k n ≤ i.1 := (hk_mono j.2).trans i.2
      have hui_le : |u i.1| ≤ setTailSup X (k n) :=
        (le_ciSup (bddAbove_seqTail (k n) u) ⟨i.1, hkn_i⟩).trans
          (le_ciSup (bddAbove_setTail hX_bdd.2 (k n)) ⟨u, huX⟩)
      exact Real.rpow_le_rpow (abs_nonneg _) hui_le (by linarith)
    have hq_mul : q j.1 t * (⨆ i : {i : ℕ // k j.1 ≤ i}, |u i.1| ^ lam) ≤
        Q * (setTailSup X (k n)) ^ lam :=
      (mul_le_mul_of_nonneg_left hpow_le (hq_nn j.1 t ht)).trans
        (mul_le_mul_of_nonneg_right (hq_bdd j.1 t ht)
          (Real.rpow_nonneg (setTailSup_nonneg hX_bdd (k n)) lam))
    exact (hf_coord t ht u (hX_sub huX) j.1).trans (add_le_add hp_le hq_mul)
  have hY_lim : Tendsto (setTailSup Y) atTop (𝓝 (hausdorffNoncompactness Y)) :=
    tendsto_tailSup_hausdorffNoncompactness hY_bdd
  have hP_lim : Tendsto tailP atTop (𝓝 0) :=
    tendsto_tailSup_seq_zero (fun j ↦ hp_nn j t ht) (fun j ↦ hp_bdd j t ht) (hp_lim t ht)
  have hX_lim : Tendsto (fun n : ℕ ↦ setTailSup X (k n)) atTop
      (𝓝 (hausdorffNoncompactness X)) :=
    (tendsto_tailSup_hausdorffNoncompactness hX_bdd).comp hk_top
  have hX_rpow_lim : Tendsto (fun n : ℕ ↦ (setTailSup X (k n)) ^ lam) atTop
      (𝓝 ((hausdorffNoncompactness X) ^ lam)) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt.tendsto).comp hX_lim
  have hrhs_lim : Tendsto (fun n : ℕ ↦ tailP n + Q * (setTailSup X (k n)) ^ lam) atTop
      (𝓝 (Q * (hausdorffNoncompactness X) ^ lam)) := by
    simpa only [zero_add] using hP_lim.add (hX_rpow_lim.const_mul Q)
  exact le_of_tendsto_of_tendsto hY_lim hrhs_lim (Eventually.of_forall hstep)

/-- **Local existence theorem for countable Caputo fractional systems in
$c_0 = C_0(\mathbb{N}, \mathbb{R})$**: let $0 < \alpha < 1$, $\delta^* > 0$, $\beta > 0$,
$\lambda \ge 1$, $P \ge 0$, $Q \ge 0$, and $\varphi \in C_0(\mathbb{N}, \mathbb{R})$ with
$M = P + Q (\|\varphi\|_{c_0} + \beta)^\lambda > 0$. Suppose $p_j, q_j \ge 0$ on
$[a, a + \delta^*]$, $k : \mathbb{N} \to \mathbb{N}$ is monotone with $k_j \to \infty$,
$f : \mathbb{R} \times C_0(\mathbb{N}, \mathbb{R}) \to C_0(\mathbb{N}, \mathbb{R})$ is uniformly
continuous on $[a, a + \delta^*] \times \overline{B}_{c_0}(\varphi, \beta)$,
$|f_j(t, u)| \le p_j(t) + q_j(t) \sup_{i \ge k_j} |u_i|^\lambda$, $p_j(t) \to 0$ pointwise on
$[a, a + \delta^*]$, $p_j(t) \le P$, and $q_j(t) \le Q$. Then the Caputo initial value problem
admits a continuous solution on $[a, a + \delta]$ taking values in $\overline{B}_{c_0}(\varphi,
\beta)$, where $\delta = \min\{\delta^*, (\frac{\beta}{M}\Gamma(\alpha + 1))^{1/\alpha}\}$. -/
theorem exists_local_caputoIVPSolution_c0
    {α δ_star a β lam P Q : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ_star : 0 < δ_star) (hβ : 0 < β)
    (hlam : 1 ≤ lam) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (φ : C₀(ℕ, ℝ))
    (hM : 0 < c0ExistenceBound P Q φ β lam)
    {p q : ℕ → ℝ → ℝ}
    (hp_nn : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), 0 ≤ p j t)
    (hq_nn : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), 0 ≤ q j t)
    {k : ℕ → ℕ} (hk_mono : Monotone k) (hk_top : Tendsto k atTop atTop)
    {f : ℝ × C₀(ℕ, ℝ) → C₀(ℕ, ℝ)}
    (hf_uc : UniformContinuousOn f (Icc a (a + δ_star) ×ˢ Metric.closedBall φ β))
    (hf_coord : ∀ t ∈ Icc a (a + δ_star), ∀ u ∈ Metric.closedBall φ β, ∀ j : ℕ,
      |f (t, u) j| ≤ p j t + q j t * ⨆ i : {i : ℕ // k j ≤ i}, |u i.1| ^ lam)
    (hp_lim : ∀ t ∈ Icc a (a + δ_star), Tendsto (fun j : ℕ ↦ p j t) atTop (𝓝 0))
    (hp_bdd : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), p j t ≤ P)
    (hq_bdd : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), q j t ≤ Q) :
    ∃ u : C(Icc a (a + localExistenceStep δ_star β (c0ExistenceBound P Q φ β lam) α), C₀(ℕ, ℝ)),
      (∀ t : Icc a (a + localExistenceStep δ_star β (c0ExistenceBound P Q φ β lam) α),
        u t ∈ Metric.closedBall φ β) ∧
        IsCaputoIVPSolution α a
          (a + localExistenceStep δ_star β (c0ExistenceBound P Q φ β lam) α)
          (le_add_of_nonneg_right (localExistenceStep_pos hδ_star hβ hM hα₀).le) f φ u := by
  have hw : IsKamkeFunction α a (a + δ_star) (fun s : ℝ × ℝ ↦ Q * s.2 ^ lam) :=
    isKamkeFunction_const_mul_rpow_of_nonneg hα₀ (le_add_of_nonneg_right hδ_star.le) hQ hlam
  exact exists_local_caputoIVPSolution_of_hausdorffNoncompactness hα₀ hα₁ hδ_star hβ hM φ hw
    hf_uc
    (fun t ht u hu ↦ c0_rhs_norm_le hβ.le hlam hP hQ φ hq_nn hf_coord hp_bdd hq_bdd ht hu)
    (fun t ht X hX_ne hX_sub ↦ c0_rhs_hausdorffNoncompactness_le hβ.le hlam hP hQ φ
      hp_nn hq_nn hk_mono hk_top hf_coord hp_lim hp_bdd hq_bdd ht hX_ne hX_sub)

/-- Totalized local existence step size in $C_0(\mathbb{N}, \mathbb{R})$, returning the full
interval length $\delta^*$ when $M = P + Q (\|\varphi\|_{c_0} + \beta)^\lambda = 0$ (where the
right-hand side vanishes identically on the cylinder) and `localExistenceStep δ_star β M α`
otherwise. -/
noncomputable def c0ExistenceStep (δ_star β P Q : ℝ) (φ : C₀(ℕ, ℝ)) (lam α : ℝ) : ℝ :=
  if c0ExistenceBound P Q φ β lam = 0 then δ_star
  else localExistenceStep δ_star β (c0ExistenceBound P Q φ β lam) α

/-- Definitional unfolding of `c0ExistenceStep`. -/
lemma c0ExistenceStep_def (δ_star β P Q : ℝ) (φ : C₀(ℕ, ℝ)) (lam α : ℝ) :
    c0ExistenceStep δ_star β P Q φ lam α =
      if c0ExistenceBound P Q φ β lam = 0 then δ_star
      else localExistenceStep δ_star β (c0ExistenceBound P Q φ β lam) α := by
  rfl

/-- When `c0ExistenceBound P Q φ β lam > 0`, `c0ExistenceStep` coincides with
`localExistenceStep`. -/
theorem c0ExistenceStep_of_pos {δ_star β P Q : ℝ} {φ : C₀(ℕ, ℝ)} {lam α : ℝ}
    (hM : 0 < c0ExistenceBound P Q φ β lam) :
    c0ExistenceStep δ_star β P Q φ lam α =
      localExistenceStep δ_star β (c0ExistenceBound P Q φ β lam) α := by
  rw [c0ExistenceStep_def]
  split_ifs with h0
  · exact absurd h0 hM.ne'
  · rfl

/-- When `c0ExistenceBound P Q φ β lam = 0`, `c0ExistenceStep` equals $\delta^*$. -/
theorem c0ExistenceStep_of_eq_zero {δ_star β P Q : ℝ} {φ : C₀(ℕ, ℝ)} {lam α : ℝ}
    (hM : c0ExistenceBound P Q φ β lam = 0) :
    c0ExistenceStep δ_star β P Q φ lam α = δ_star := by
  rw [c0ExistenceStep_def, hM]
  simp

/-- `c0ExistenceStep` never exceeds the domain horizon $\delta^*$. -/
theorem c0ExistenceStep_le_left (δ_star β P Q : ℝ) (φ : C₀(ℕ, ℝ)) (lam α : ℝ) :
    c0ExistenceStep δ_star β P Q φ lam α ≤ δ_star := by
  rw [c0ExistenceStep_def]
  split_ifs
  · exact le_rfl
  · exact localExistenceStep_le_left _ _ _ _

/-- Strict positivity of `c0ExistenceStep` for all $P \ge 0$, $Q \ge 0$, $\delta^* > 0$,
$\beta > 0$, and $\alpha > 0$. -/
theorem c0ExistenceStep_pos {δ_star β P Q : ℝ} (hδ_star : 0 < δ_star) (hβ : 0 < β)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (φ : C₀(ℕ, ℝ)) (lam : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < c0ExistenceStep δ_star β P Q φ lam α := by
  have hM_nn : 0 ≤ c0ExistenceBound P Q φ β lam := c0ExistenceBound_nonneg hP hQ hβ.le φ lam
  rw [c0ExistenceStep_def]
  split_ifs with h0
  · exact hδ_star
  · exact localExistenceStep_pos hδ_star hβ (lt_of_le_of_ne hM_nn (Ne.symm h0)) hα

private lemma transport_caputoIVPSolution_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α a b₁ b₂ : ℝ} (hb : b₁ = b₂) {hab₁ : a ≤ b₁} {hab₂ : a ≤ b₂}
    {S : Set E} {f : ℝ × E → E} {u₀ : E}
    (h : ∃ u : C(Icc a b₁, E),
      (∀ t : Icc a b₁, u t ∈ S) ∧ IsCaputoIVPSolution α a b₁ hab₁ f u₀ u) :
    ∃ u : C(Icc a b₂, E),
      (∀ t : Icc a b₂, u t ∈ S) ∧ IsCaputoIVPSolution α a b₂ hab₂ f u₀ u := by
  subst hb
  exact h

/-- Unconditional local existence in $C_0(\mathbb{N}, \mathbb{R})$ over all $P \ge 0$ and
$Q \ge 0$ (including the degenerate case $P = Q = 0$, where $f \equiv 0$ on the cylinder and the
constant trajectory $u \equiv \varphi$ solves the Caputo initial value problem on the full horizon
$[a, a + \delta^*]$). -/
theorem exists_local_caputoIVPSolution_c0_of_nonneg
    {α δ_star a β lam P Q : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ_star : 0 < δ_star) (hβ : 0 < β)
    (hlam : 1 ≤ lam) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (φ : C₀(ℕ, ℝ))
    {p q : ℕ → ℝ → ℝ}
    (hp_nn : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), 0 ≤ p j t)
    (hq_nn : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), 0 ≤ q j t)
    {k : ℕ → ℕ} (hk_mono : Monotone k) (hk_top : Tendsto k atTop atTop)
    {f : ℝ × C₀(ℕ, ℝ) → C₀(ℕ, ℝ)}
    (hf_uc : UniformContinuousOn f (Icc a (a + δ_star) ×ˢ Metric.closedBall φ β))
    (hf_coord : ∀ t ∈ Icc a (a + δ_star), ∀ u ∈ Metric.closedBall φ β, ∀ j : ℕ,
      |f (t, u) j| ≤ p j t + q j t * ⨆ i : {i : ℕ // k j ≤ i}, |u i.1| ^ lam)
    (hp_lim : ∀ t ∈ Icc a (a + δ_star), Tendsto (fun j : ℕ ↦ p j t) atTop (𝓝 0))
    (hp_bdd : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), p j t ≤ P)
    (hq_bdd : ∀ j : ℕ, ∀ t ∈ Icc a (a + δ_star), q j t ≤ Q) :
    ∃ u : C(Icc a (a + c0ExistenceStep δ_star β P Q φ lam α), C₀(ℕ, ℝ)),
      (∀ t : Icc a (a + c0ExistenceStep δ_star β P Q φ lam α),
        u t ∈ Metric.closedBall φ β) ∧
        IsCaputoIVPSolution α a (a + c0ExistenceStep δ_star β P Q φ lam α)
          (le_add_of_nonneg_right (c0ExistenceStep_pos hδ_star hβ hP hQ φ lam hα₀).le) f φ u := by
  have hM_nn : 0 ≤ c0ExistenceBound P Q φ β lam := c0ExistenceBound_nonneg hP hQ hβ.le φ lam
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · set δ : ℝ := c0ExistenceStep δ_star β P Q φ lam α
    have hδ_pos : 0 < δ := c0ExistenceStep_pos hδ_star hβ hP hQ φ lam hα₀
    have hδ_le : δ ≤ δ_star := c0ExistenceStep_le_left δ_star β P Q φ lam α
    have hab_lt : a < a + δ := lt_add_of_pos_right a hδ_pos
    have hab_le : a ≤ a + δ := le_add_of_nonneg_right hδ_pos.le
    have hI_sub : Icc a (a + δ) ⊆ Icc a (a + δ_star) :=
      Icc_subset_Icc_right (by linarith : a + δ ≤ a + δ_star)
    let u : C(Icc a (a + δ), C₀(ℕ, ℝ)) := ContinuousMap.const (Icc a (a + δ)) φ
    have hu_ball : ∀ t : Icc a (a + δ), u t ∈ closedBall φ β :=
      fun _ ↦ mem_closedBall_self hβ.le
    have hf_cont_I : ContinuousOn f (Icc a (a + δ) ×ˢ closedBall φ β) :=
      hf_uc.continuousOn.mono (Set.prod_mono hI_sub Subset.rfl)
    refine ⟨u, hu_ball, ?_⟩
    rw [isCaputoIVPSolution_iff_volterra_of_continuousOn hab_lt hα₀ hα₁ hf_cont_I hu_ball,
      isVolterraSolution_iff]
    intro t
    have hzero : EqOn (fun s ↦ f (s, IccExtend hab_le u s)) (fun _ ↦ (0 : C₀(ℕ, ℝ)))
        (Icc a (a + δ)) := fun s hs ↦ by
      dsimp only
      have hs_star : s ∈ Icc a (a + δ_star) := hI_sub hs
      have hu_s : IccExtend hab_le u s = φ := IccExtend_of_mem hab_le u hs
      rw [hu_s]
      have hn := c0_rhs_norm_le hβ.le hlam hP hQ φ hq_nn hf_coord hp_bdd hq_bdd hs_star
        (mem_closedBall_self hβ.le)
      exact norm_le_zero_iff.mp (hn.trans_eq hM0.symm)
    rw [unitalRiemannLiouvilleIntegral_congr_Icc hzero t.2,
      unitalRiemannLiouvilleIntegral_of_pos hα₀, riemannLiouvilleIntegral_const hα₀ t.2.1 0,
      smul_zero, add_zero]
    rfl
  · exact transport_caputoIVPSolution_right
      (congr_arg (a + ·) (c0ExistenceStep_of_pos hM_pos).symm)
      (exists_local_caputoIVPSolution_c0 hα₀ hα₁ hδ_star hβ hlam hP hQ φ hM_pos
        hp_nn hq_nn hk_mono hk_top hf_uc hf_coord hp_lim hp_bdd hq_bdd)

end SequenceSpaceExistence

/-! ### Local Solvability of Semi-Discrete Fractional $p$-Laplacian Systems in $c_0$ -/

section SemiDiscretePLaplacianExistence

/-- **Local solvability of the semi-discrete fractional $p$-Laplacian initial-boundary value
problem in $c_0 = C_0(\mathbb{N}, \mathbb{R})$** with continuous Dirichlet boundary data: let
$0 < \alpha < 1$, $T > 0$, $p \ge 2$, and $\beta > 0$. Assume $\varphi(x) \to 0$ as $x \to \infty$,
$\psi$ is continuous on $[0, T]$, $r$ and $F$ are uniformly continuous and bounded on
$[0, T] \times [0, \infty)$, and $F(t, x) \to 0$ as $x \to \infty$ for each $t \in [0, T]$. Then
there exist $\delta \in (0, T]$ and a trajectory $u \in C([0, \delta], C_0(\mathbb{N},
\mathbb{R}))$ remaining in $\overline{B}_{c_0}(\boldsymbol{\varphi}, \beta)$ that solves the
Banach-space Caputo initial value problem on $[0, \delta]$ as well as the countable scalar system
${}^C D^\alpha_0 u_j(t) = \Lambda_j^p(t, u(t)) + F(t, j + 1)$ with $u_j(0) = \varphi(j + 1)$ for
all $j \in \mathbb{N}$. -/
theorem exists_local_caputoIVPSolution_semiDiscretePLaplacian
    {α T p β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hT : 0 < T) (hp : 2 ≤ p) (hβ : 0 < β)
    {φ ψ : ℝ → ℝ}
    (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hψ_cont : ContinuousOn ψ (Icc 0 T))
    {r F : ℝ × ℝ → ℝ}
    (hr_uc : UniformContinuousOn r (Icc 0 T ×ˢ Ici 0))
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0)))
    (hF_uc : UniformContinuousOn F (Icc 0 T ×ˢ Ici 0))
    (hF_bdd : Bornology.IsBounded (F '' (Icc 0 T ×ˢ Ici 0)))
    (hF_lim : ∀ t ∈ Icc 0 T, Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0)) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ T ∧
      ∃ u : C(Icc 0 δ, C₀(ℕ, ℝ)),
        (∀ t : Icc 0 δ, u t ∈ Metric.closedBall (discreteInitialData φ) β) ∧
        IsCaputoIVPSolution α 0 δ hδ.le (semiDiscreteRHS p r F ψ) (discreteInitialData φ) u ∧
        (∀ j : ℕ, HasCaputoIntervalDerivOn α 0 δ (fun s ↦ IccExtend hδ.le u s j)) ∧
        (∀ (t : Icc 0 δ) (j : ℕ),
          caputoIntervalDeriv α 0 δ (fun s ↦ IccExtend hδ.le u s j) t.1 =
            discretePLaplacianCoord p r ψ t.1 (u t) j + F (t.1, (j : ℝ) + 1)) ∧
        (∀ (t : Icc 0 δ) (j : ℕ),
          caputoIntervalDeriv α 0 δ (IccExtend hδ.le u) t.1 j =
            discretePLaplacianCoord p r ψ t.1 (u t) j + F (t.1, (j : ℝ) + 1)) ∧
        (∀ j : ℕ, u ⟨0, left_mem_Icc.mpr hδ.le⟩ j = φ ((j : ℝ) + 1)) := by
  set φ₀ : C₀(ℕ, ℝ) := discreteInitialData φ
  obtain ⟨P, hP_pos, hP_bdd⟩ := exists_pos_semiDiscreteTailP_le hp hψ_cont hr_bdd hF_bdd
  obtain ⟨Q, hQ_nn, hQ_bdd⟩ := exists_nonneg_semiDiscreteTailQ_le p hr_bdd
  have hM_pos : 0 < c0ExistenceBound P Q φ₀ β (p - 1) :=
    c0ExistenceBound_pos_of_pos_left hP_pos hQ_nn hβ.le φ₀ (p - 1)
  set δ : ℝ := localExistenceStep T β (c0ExistenceBound P Q φ₀ β (p - 1)) α
  have hδ : 0 < δ := localExistenceStep_pos hT hβ hM_pos hα₀
  have hδ_le : δ ≤ T := localExistenceStep_le_left T β (c0ExistenceBound P Q φ₀ β (p - 1)) α
  have hf_uc : UniformContinuousOn (semiDiscreteRHS p r F ψ)
      (Icc 0 (0 + T) ×ˢ closedBall φ₀ β) := by
    simpa only [zero_add] using
      uniformContinuousOn_semiDiscreteRHS hp φ₀ hψ_cont hr_uc hr_bdd hF_uc hF_lim
  have hex := exists_local_caputoIVPSolution_c0 (a := 0) (δ_star := T)
    hα₀ hα₁ hT hβ (by linarith : 1 ≤ p - 1) hP_pos.le hQ_nn φ₀ hM_pos
    (fun j t _ ↦ semiDiscreteTailP_nonneg p r F ψ j t)
    (fun j t _ ↦ semiDiscreteTailQ_nonneg p r j t)
    monotone_pred_nat tendsto_pred_nat_atTop hf_uc
    (fun t ht u _ j ↦ abs_semiDiscreteRHS_coord_le hp ψ hr_bdd hF_lim
      (by simpa only [zero_add] using ht) u j)
    (fun t ht ↦ tendsto_semiDiscreteTailP_zero p r ψ hF_lim t
      (by simpa only [zero_add] using ht))
    (fun j t ht ↦ hP_bdd j t (by simpa only [zero_add] using ht))
    (fun j t ht ↦ hQ_bdd j t (by simpa only [zero_add] using ht))
  obtain ⟨u, hu_ball, hu_sol⟩ :=
    transport_caputoIVPSolution_right (hab₂ := hδ.le) (zero_add δ) hex
  obtain ⟨C_r, hC_r⟩ := hr_bdd.subset_closedBall (0 : ℝ)
  have hr_slice : ∀ t ∈ Icc 0 T, ∃ B, ∀ x ≥ 0, |r (t, x)| ≤ B := fun t ht ↦
    ⟨C_r, fun x hx ↦ by
      have hm := hC_r ⟨(t, x), ⟨ht, hx⟩, rfl⟩
      rwa [mem_closedBall, Real.dist_eq, sub_zero] at hm⟩
  have hrhs_eval : ∀ (t : Icc 0 δ) (j : ℕ),
      semiDiscreteRHS p r F ψ (t.1, u t) j =
        discretePLaplacianCoord p r ψ t.1 (u t) j + F (t.1, (j : ℝ) + 1) := fun t j ↦ by
    have ht_T : t.1 ∈ Icc 0 T := ⟨t.2.1, t.2.2.trans hδ_le⟩
    exact semiDiscreteRHS_apply hp ψ (hr_slice t.1 ht_T) (hF_lim t.1 ht_T) j
  have hcoord := fun j : ℕ ↦ isCaputoIVPSolution_coord_of_c0 hδ hα₀ hα₁ hu_sol j
  refine ⟨δ, hδ, hδ_le, u, hu_ball, hu_sol, fun j ↦ (hcoord j).1,
    fun t j ↦ ((hcoord j).2.2.1 t).trans (hrhs_eval t j),
    fun t j ↦ ((hcoord j).2.2.2.1 t).trans (hrhs_eval t j),
    fun j ↦ ((hcoord j).2.2.2.2).trans (discreteInitialData_apply hφ_lim j)⟩

/-- **Local solvability of the semi-discrete fractional $p$-Laplacian problem with homogeneous
Dirichlet boundary condition $\psi \equiv 0$**: specialization of
`exists_local_caputoIVPSolution_semiDiscretePLaplacian` to homogeneous boundary data at $x = 0$. -/
theorem exists_local_caputoIVPSolution_semiDiscretePLaplacian_zero
    {α T p β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hT : 0 < T) (hp : 2 ≤ p) (hβ : 0 < β)
    {φ : ℝ → ℝ} (hφ_lim : Tendsto φ atTop (𝓝 0))
    {r F : ℝ × ℝ → ℝ}
    (hr_uc : UniformContinuousOn r (Icc 0 T ×ˢ Ici 0))
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0)))
    (hF_uc : UniformContinuousOn F (Icc 0 T ×ˢ Ici 0))
    (hF_bdd : Bornology.IsBounded (F '' (Icc 0 T ×ˢ Ici 0)))
    (hF_lim : ∀ t ∈ Icc 0 T, Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0)) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ T ∧
      ∃ u : C(Icc 0 δ, C₀(ℕ, ℝ)),
        (∀ t : Icc 0 δ, u t ∈ Metric.closedBall (discreteInitialData φ) β) ∧
        IsCaputoIVPSolution α 0 δ hδ.le (semiDiscreteRHS p r F 0) (discreteInitialData φ) u ∧
        (∀ j : ℕ, HasCaputoIntervalDerivOn α 0 δ (fun s ↦ IccExtend hδ.le u s j)) ∧
        (∀ (t : Icc 0 δ) (j : ℕ),
          caputoIntervalDeriv α 0 δ (fun s ↦ IccExtend hδ.le u s j) t.1 =
            discretePLaplacianCoord p r 0 t.1 (u t) j + F (t.1, (j : ℝ) + 1)) ∧
        (∀ (t : Icc 0 δ) (j : ℕ),
          caputoIntervalDeriv α 0 δ (IccExtend hδ.le u) t.1 j =
            discretePLaplacianCoord p r 0 t.1 (u t) j + F (t.1, (j : ℝ) + 1)) ∧
        (∀ j : ℕ, u ⟨0, left_mem_Icc.mpr hδ.le⟩ j = φ ((j : ℝ) + 1)) :=
  exists_local_caputoIVPSolution_semiDiscretePLaplacian hα₀ hα₁ hT hp hβ hφ_lim
    continuousOn_const hr_uc hr_bdd hF_uc hF_bdd hF_lim

/-- Explicit-step local solvability of the unforced, homogeneous-boundary semi-discrete fractional
$p$-Laplacian system ($F \equiv 0$, $\psi \equiv 0$) when $|r(t, x)| \le R_0$ with $R_0 > 0$: here
$P = 0$ and $Q = 2^p R_0 > 0$, yielding the explicit existence horizon
$\delta = \min\bigl\{T, \bigl(\frac{\beta \, \Gamma(\alpha + 1)}{2^p R_0
(\|\boldsymbol{\varphi}\|_{c_0} + \beta)^{p-1}}\bigr)^{1/\alpha}\bigr\}$. -/
theorem exists_local_caputoIVPSolution_semiDiscretePLaplacian_homogeneous
    {α T p β R₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hT : 0 < T) (hp : 2 ≤ p) (hβ : 0 < β) (hR₀ : 0 < R₀)
    {φ : ℝ → ℝ} (hφ_lim : Tendsto φ atTop (𝓝 0))
    {r : ℝ × ℝ → ℝ}
    (hr_uc : UniformContinuousOn r (Icc 0 T ×ˢ Ici 0))
    (hr_le : ∀ t ∈ Icc 0 T, ∀ x ≥ 0, |r (t, x)| ≤ R₀) :
    ∃ u : C(Icc 0
        (localExistenceStep T β
          (c0ExistenceBound 0 (2 ^ p * R₀) (discreteInitialData φ) β (p - 1)) α),
        C₀(ℕ, ℝ)),
      (∀ t, u t ∈ Metric.closedBall (discreteInitialData φ) β) ∧
      IsCaputoIVPSolution α 0
        (localExistenceStep T β
          (c0ExistenceBound 0 (2 ^ p * R₀) (discreteInitialData φ) β (p - 1)) α)
        (localExistenceStep_pos hT hβ
          (c0ExistenceBound_pos_of_pos_right le_rfl (by positivity) hβ
            (discreteInitialData φ) (p - 1)) hα₀).le
        (semiDiscreteRHS p r 0 0) (discreteInitialData φ) u ∧
      (∀ j : ℕ, u ⟨0, left_mem_Icc.mpr
        (localExistenceStep_pos hT hβ
          (c0ExistenceBound_pos_of_pos_right le_rfl (by positivity) hβ
            (discreteInitialData φ) (p - 1)) hα₀).le⟩ j = φ ((j : ℝ) + 1)) := by
  set φ₀ : C₀(ℕ, ℝ) := discreteInitialData φ
  set Q : ℝ := 2 ^ p * R₀
  have hQ_pos : 0 < Q := by positivity
  have hM_pos : 0 < c0ExistenceBound 0 Q φ₀ β (p - 1) :=
    c0ExistenceBound_pos_of_pos_right le_rfl hQ_pos hβ φ₀ (p - 1)
  set δ : ℝ := localExistenceStep T β (c0ExistenceBound 0 Q φ₀ β (p - 1)) α
  have hδ : 0 < δ := localExistenceStep_pos hT hβ hM_pos hα₀
  have hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R₀, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    simpa only [Real.norm_eq_abs] using hr_le t ht x hx
  have h0_uc : UniformContinuousOn (0 : ℝ × ℝ → ℝ) (Icc 0 T ×ˢ Ici 0) :=
    uniformContinuous_const.uniformContinuousOn
  have hf_uc : UniformContinuousOn (semiDiscreteRHS p r 0 0)
      (Icc 0 (0 + T) ×ˢ closedBall φ₀ β) := by
    simpa only [zero_add] using uniformContinuousOn_semiDiscreteRHS_zero hp φ₀ hr_uc hr_bdd
      h0_uc (fun _ _ ↦ tendsto_const_nhds)
  have hex := exists_local_caputoIVPSolution_c0 (a := 0) (δ_star := T)
    hα₀ hα₁ hT hβ (by linarith : 1 ≤ p - 1) le_rfl hQ_pos.le φ₀ hM_pos
    (fun _ _ _ ↦ le_rfl)
    (fun j t _ ↦ semiDiscreteTailQ_nonneg p r j t)
    monotone_pred_nat tendsto_pred_nat_atTop hf_uc
    (fun t ht u _ j ↦ by
      have hc := abs_semiDiscreteRHS_zero_coord_le (F := 0) hp hr_bdd
        (fun _ _ ↦ tendsto_const_nhds) (by simpa only [zero_add] using ht) u j
      simpa only [Pi.zero_apply, abs_zero] using hc)
    (fun _ _ ↦ tendsto_const_nhds)
    (fun _ _ _ ↦ le_rfl)
    (fun j t ht ↦ by
      have ht' : t ∈ Icc 0 T := by simpa only [zero_add] using ht
      rw [semiDiscreteTailQ_def]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Real.rpow_nonneg zero_le_two p)
      · exact hr_le t ht' ((j : ℝ) + 1 / 2) (by positivity)
      · exact hr_le t ht' ((j : ℝ) + 3 / 2) (by positivity))
  obtain ⟨u, hu_ball, hu_sol⟩ :=
    transport_caputoIVPSolution_right (hab₂ := hδ.le) (zero_add δ) hex
  have hu0 : u ⟨0, left_mem_Icc.mpr hδ.le⟩ = φ₀ := (isCaputoIVPSolution_iff.mp hu_sol).2.2.2
  exact ⟨u, hu_ball, hu_sol, fun j ↦ by rw [hu0]; exact discreteInitialData_apply hφ_lim j⟩

end SemiDiscretePLaplacianExistence

/-! ### Concrete Non-Degenerate Cubic Semi-Discrete Benchmark in $C_0(\mathbb{N}, \mathbb{R})$ -/

section CubicBenchmark

/-- Concrete positive spatial initial profile $\varphi(x) = (\max(x, 0) + 1)^{-1}$ on $\mathbb{R}$,
agreeing with $(x + 1)^{-1}$ on $[0, \infty)$ and vanishing as $x \to \infty$. -/
noncomputable def cubicBenchmarkInit (x : ℝ) : ℝ :=
  (max x 0 + 1)⁻¹

/-- Definitional unfolding of `cubicBenchmarkInit`. -/
lemma cubicBenchmarkInit_def (x : ℝ) : cubicBenchmarkInit x = (max x 0 + 1)⁻¹ := by
  rfl

/-- On $[0, \infty)$, `cubicBenchmarkInit x` simplifies to `(x + 1)⁻¹`. -/
@[simp, grind =]
theorem cubicBenchmarkInit_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cubicBenchmarkInit x = (x + 1)⁻¹ := by
  rw [cubicBenchmarkInit_def, max_eq_left hx]

/-- Concrete variable diffusivity $r(t, x) = 1 + t / (\max(x, 0) + 1)$ depending non-trivially on
both time and space, satisfying $1 \le r(t, x) \le 2$ on $[0, 1] \times [0, \infty)$. -/
noncomputable def cubicBenchmarkDiffusivity (tx : ℝ × ℝ) : ℝ :=
  1 + tx.1 / (max tx.2 0 + 1)

/-- Definitional unfolding of `cubicBenchmarkDiffusivity`. -/
lemma cubicBenchmarkDiffusivity_def (tx : ℝ × ℝ) :
    cubicBenchmarkDiffusivity tx = 1 + tx.1 / (max tx.2 0 + 1) := by
  rfl

/-- Evaluation of `cubicBenchmarkDiffusivity` at $x \ge 0$. -/
@[simp, grind =]
theorem cubicBenchmarkDiffusivity_of_nonneg (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cubicBenchmarkDiffusivity (t, x) = 1 + t / (x + 1) := by
  rw [cubicBenchmarkDiffusivity_def, max_eq_left hx]

/-- Concrete spatiotemporal forcing $F(t, x) = (t + 4) / (\max(x, 0) + 1)$ on $\mathbb{R}^2$. -/
noncomputable def cubicBenchmarkForcing (tx : ℝ × ℝ) : ℝ :=
  (tx.1 + 4) / (max tx.2 0 + 1)

/-- Definitional unfolding of `cubicBenchmarkForcing`. -/
lemma cubicBenchmarkForcing_def (tx : ℝ × ℝ) :
    cubicBenchmarkForcing tx = (tx.1 + 4) / (max tx.2 0 + 1) := by
  rfl

/-- Evaluation of `cubicBenchmarkForcing` at $x \ge 0$. -/
@[simp, grind =]
theorem cubicBenchmarkForcing_of_nonneg (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cubicBenchmarkForcing (t, x) = (t + 4) / (x + 1) := by
  rw [cubicBenchmarkForcing_def, max_eq_left hx]

private lemma tendsto_cubicBenchmarkInit_zero : Tendsto cubicBenchmarkInit atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (x + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (cubicBenchmarkInit_of_nonneg hx).symm

private lemma tendsto_cubicBenchmarkForcing_zero (t : ℝ) :
    Tendsto (fun x : ℝ ↦ cubicBenchmarkForcing (t, x)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ (x + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun x : ℝ ↦ (t + 4) * (x + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul (t + 4)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [cubicBenchmarkForcing_of_nonneg t hx, div_eq_mul_inv]

private lemma abs_div_add_one_sub_le {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |a / (x + 1) - b / (y + 1)| ≤ |a - b| + |b| * |x - y| := by
  have hx1 : 1 ≤ x + 1 := by linarith
  have hy1 : 1 ≤ y + 1 := by linarith
  have hxy1 : 1 ≤ (x + 1) * (y + 1) := by nlinarith
  have hsplit : a / (x + 1) - b / (y + 1) =
      (a - b) / (x + 1) + b * (y - x) / ((x + 1) * (y + 1)) := by
    field_simp [(by linarith : x + 1 ≠ 0), (by linarith : y + 1 ≠ 0)]
    ring
  have h1 : |(a - b) / (x + 1)| ≤ |a - b| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < x + 1)]
    exact div_le_self (abs_nonneg _) hx1
  have h2 : |b * (y - x) / ((x + 1) * (y + 1))| ≤ |b| * |x - y| := by
    rw [abs_div, abs_mul, abs_sub_comm y x, abs_of_pos (by positivity : 0 < (x + 1) * (y + 1))]
    exact div_le_self (by positivity) hxy1
  exact (hsplit ▸ abs_add_le _ _).trans (add_le_add h1 h2)

private lemma uniformContinuousOn_cubicBenchmarkDiffusivity :
    UniformContinuousOn cubicBenchmarkDiffusivity (Icc 0 1 ×ˢ Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun p hp q hq ↦ ?_).uniformContinuousOn
  rw [NNReal.coe_ofNat, Real.dist_eq, cubicBenchmarkDiffusivity_of_nonneg p.1 hp.2,
    cubicBenchmarkDiffusivity_of_nonneg q.1 hq.2, add_sub_add_left_eq_sub, Prod.dist_eq,
    Real.dist_eq, Real.dist_eq]
  have hq1 : |q.1| ≤ 1 := by rw [abs_of_nonneg hq.1.1]; exact hq.1.2
  have hle := abs_div_add_one_sub_le (a := p.1) (b := q.1) hp.2 hq.2
  have hm1 : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have hm2 : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  have hmul : |q.1| * |p.2 - q.2| ≤ 1 * max |p.1 - q.1| |p.2 - q.2| :=
    mul_le_mul hq1 hm2 (abs_nonneg _) zero_le_one
  linarith

private lemma uniformContinuousOn_cubicBenchmarkForcing :
    UniformContinuousOn cubicBenchmarkForcing (Icc 0 1 ×ˢ Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 6) fun p hp q hq ↦ ?_).uniformContinuousOn
  rw [NNReal.coe_ofNat, Real.dist_eq, cubicBenchmarkForcing_of_nonneg p.1 hp.2,
    cubicBenchmarkForcing_of_nonneg q.1 hq.2, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hq4 : |q.1 + 4| ≤ 5 := by
    rw [abs_of_nonneg (by linarith [hq.1.1])]
    linarith [hq.1.2]
  have hle := abs_div_add_one_sub_le (a := p.1 + 4) (b := q.1 + 4) hp.2 hq.2
  rw [add_sub_add_right_eq_sub] at hle
  have hm1 : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have hm2 : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  have hmul : |q.1 + 4| * |p.2 - q.2| ≤ 5 * max |p.1 - q.1| |p.2 - q.2| :=
    mul_le_mul hq4 hm2 (abs_nonneg _) (by positivity)
  linarith

private lemma isBounded_cubicBenchmarkDiffusivity :
    Bornology.IsBounded (cubicBenchmarkDiffusivity '' (Icc 0 1 ×ˢ Ici 0)) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨⟨ht0, ht1⟩, hx⟩, rfl⟩
  have hx0 : 0 ≤ x := hx
  have htx_nn : 0 ≤ t / (x + 1) := div_nonneg ht0 (by linarith)
  have htx_le : t / (x + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  rw [Real.norm_eq_abs, cubicBenchmarkDiffusivity_of_nonneg t hx0, abs_of_nonneg (by linarith)]
  linarith

private lemma isBounded_cubicBenchmarkForcing :
    Bornology.IsBounded (cubicBenchmarkForcing '' (Icc 0 1 ×ˢ Ici 0)) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨5, ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨⟨ht0, ht1⟩, hx⟩, rfl⟩
  have hx0 : 0 ≤ x := hx
  have hnn : 0 ≤ (t + 4) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have hle : (t + 4) / (x + 1) ≤ 5 :=
    (div_le_iff₀ (by linarith : 0 < x + 1)).mpr (by linarith)
  rwa [Real.norm_eq_abs, cubicBenchmarkForcing_of_nonneg t hx0, abs_of_nonneg hnn]

private lemma cubicBenchmark_initial_rhs_coord_zero :
    discretePLaplacianCoord 3 cubicBenchmarkDiffusivity 0 0
        (discreteInitialData cubicBenchmarkInit) 0 +
      cubicBenchmarkForcing (0, ((0 : ℕ) : ℝ) + 1) = 31 / 18 := by
  have hu0 : discreteInitialData cubicBenchmarkInit 0 = 1 / 2 := by
    rw [discreteInitialData_apply tendsto_cubicBenchmarkInit_zero 0,
      cubicBenchmarkInit_of_nonneg (by positivity)]
    norm_num
  have hu1 : discreteInitialData cubicBenchmarkInit 1 = 1 / 3 := by
    rw [discreteInitialData_apply tendsto_cubicBenchmarkInit_zero 1,
      cubicBenchmarkInit_of_nonneg (by positivity)]
    norm_num
  rw [discretePLaplacianCoord_zero, Pi.zero_apply, hu0, hu1,
    cubicBenchmarkDiffusivity_of_nonneg 0 (by positivity : (0 : ℝ) ≤ 3 / 2),
    cubicBenchmarkDiffusivity_of_nonneg 0 (by positivity : (0 : ℝ) ≤ 1 / 2),
    cubicBenchmarkForcing_of_nonneg 0 (by positivity : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) + 1),
    pLaplacianPhi_def, pLaplacianPhi_def, show (3 : ℝ) - 2 = 1 by ring,
    Real.rpow_one, Real.rpow_one]
  norm_num

/-- **Concrete infinite-dimensional, superlinear, non-constant benchmark solution in
$C_0(\mathbb{N}, \mathbb{R})$**: for Caputo order $\alpha = 1/2$, $p$-Laplacian exponent $p = 3$
(superlinear Kamke exponent $\lambda = 2$), horizon $T = 1$, and closed-ball radius $\beta = 1$,
the semi-discrete cubic $p$-Laplacian problem with initial profile `cubicBenchmarkInit`,
variable diffusivity `cubicBenchmarkDiffusivity`, forcing `cubicBenchmarkForcing`, and homogeneous
Dirichlet boundary data admits a local solution $u \in C([0, \delta], C_0(\mathbb{N}, \mathbb{R}))$
($0 < \delta \le 1$) whose initial state has strictly positive injective coordinates
$u_j(0) = (j + 2)^{-1}$ for all $j \in \mathbb{N}$ (hence $u(0) \ne 0$ with infinite support) and
whose trajectory is genuinely non-constant on $[0, \delta]$. -/
theorem exists_nondegenerate_semiDiscrete_cubic_solution :
    ∃ δ : ℝ, ∃ hδ : 0 < δ, δ ≤ 1 ∧
      ∃ u : C(Icc 0 δ, C₀(ℕ, ℝ)),
        (∀ t : Icc 0 δ, u t ∈ Metric.closedBall (discreteInitialData cubicBenchmarkInit) 1) ∧
        IsCaputoIVPSolution (1 / 2) 0 δ hδ.le
          (semiDiscreteRHS 3 cubicBenchmarkDiffusivity cubicBenchmarkForcing 0)
          (discreteInitialData cubicBenchmarkInit) u ∧
        (∀ j : ℕ, u ⟨0, left_mem_Icc.mpr hδ.le⟩ j = ((j : ℝ) + 2)⁻¹) ∧
        Function.Injective (fun j : ℕ ↦ u ⟨0, left_mem_Icc.mpr hδ.le⟩ j) ∧
        u ⟨0, left_mem_Icc.mpr hδ.le⟩ ≠ 0 ∧
        (∃ t : Icc 0 δ, u t ≠ u ⟨0, left_mem_Icc.mpr hδ.le⟩) := by
  obtain ⟨δ, hδ, hδ_le, u, hu_ball, hu_sol, -, -, hu_pde, hu_init⟩ :=
    exists_local_caputoIVPSolution_semiDiscretePLaplacian_zero
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      one_pos (by norm_num : (2 : ℝ) ≤ 3) one_pos
      tendsto_cubicBenchmarkInit_zero
      uniformContinuousOn_cubicBenchmarkDiffusivity isBounded_cubicBenchmarkDiffusivity
      uniformContinuousOn_cubicBenchmarkForcing isBounded_cubicBenchmarkForcing
      (fun t _ ↦ tendsto_cubicBenchmarkForcing_zero t)
  let t₀ : Icc 0 δ := ⟨0, left_mem_Icc.mpr hδ.le⟩
  have hu_coord : ∀ j : ℕ, u t₀ j = ((j : ℝ) + 2)⁻¹ := fun j ↦ by
    rw [hu_init j, cubicBenchmarkInit_of_nonneg (by positivity)]
    congr 1
    ring
  have hinj : Function.Injective (fun j : ℕ ↦ u t₀ j) := fun i j hij ↦ by
    dsimp only at hij
    rw [hu_coord i, hu_coord j, inv_inj] at hij
    exact Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ))
  have hne0 : u t₀ ≠ 0 := by
    intro h0
    have hval := hu_coord 0
    rw [h0, zero_apply] at hval
    norm_num at hval
  have hnonconst : ∃ t : Icc 0 δ, u t ≠ u t₀ := by
    by_contra h_all
    push Not at h_all
    have hext_const : IccExtend hδ.le u = fun _ : ℝ ↦ u t₀ :=
      funext fun s ↦ h_all (projIcc 0 δ hδ.le s)
    have hcap0 : caputoIntervalDeriv (1 / 2) 0 δ (IccExtend hδ.le u) 0 = 0 := by
      rw [hext_const, caputoIntervalDeriv_eq_unitalRL_intervalDeriv hδ
        (by norm_num) (by norm_num) contDiffOn_const 0 ⟨le_rfl, hδ.le⟩,
        unitalRiemannLiouvilleIntegral_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2),
        riemannLiouvilleIntegral_same]
    have hpde0 := hu_pde t₀ 0
    have hu_t₀_eq : u t₀ = discreteInitialData cubicBenchmarkInit :=
      (isCaputoIVPSolution_iff.mp hu_sol).2.2.2
    rw [hcap0, zero_apply, show t₀.1 = 0 from rfl, hu_t₀_eq,
      cubicBenchmark_initial_rhs_coord_zero] at hpde0
    norm_num at hpde0
  exact ⟨δ, hδ, hδ_le, u, hu_ball, hu_sol, hu_coord, hinj, hne0, hnonconst⟩

end CubicBenchmark

end Papers.arxiv_2511_01944
