module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhentao He, Chao Ji, Yifan Tao,
"Existence of normalized solutions to nonlinear Schrödinger equations on lattice graphs",
arXiv:2507.01591 (v1), https://arxiv.org/abs/2507.01591v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_01591/README.md. -/

public import Papers.arxiv_2507_01591.Defs
public import Papers.arxiv_2507_01591.Preliminaries

import PaperLib.Analysis.LatticeSobolev.GagliardoNirenberg
import Papers.arxiv_2507_01591.EulerLagrange

/-!
# Existence and Non-Existence of Constrained Minimizers via Discrete Schwarz Rearrangement

This module formalizes the constrained minimization analysis, discrete Gagliardo–Nirenberg
small-mass and subcritical-pyramid estimates, and sub-threshold non-achievement results from
Section 3 of Zhentao He, Chao Ji, and Yifan Tao, *Existence of normalized solutions to nonlinear
Schrödinger equations on lattice graphs* (`arXiv:2507.01591v1`), under standard Lean axioms on
$\mathbb{Z}^N$ (`Fin N → ℤ`).

## Main declarations

* `Papers.arxiv_2507_01591.absH1`, `Papers.arxiv_2507_01591.absH1_mem_massSphere`,
  `Papers.arxiv_2507_01591.energyFunctional_abs_le`: pointwise
  modulus $|u| \in H^1(\mathbb{Z}^N)$ preserving $S_m$ and decreasing `energyFunctional` under
  continuity, `(f₁)`, and `(f₃)`.
* `Papers.arxiv_2507_01591.discreteSchwarzRearr_mem_massSphere`,
  `Papers.arxiv_2507_01591.coe_discreteSchwarzRearr_mem_schwarzSymmetricSet`,
  `Papers.arxiv_2507_01591.energyFunctional_discreteSchwarzRearr_le`: mass preservation, Schwarz
  symmetry, and
  energy decrease $I(u^*) \le I(u)$ under discrete Schwarz rearrangement.
* `Papers.arxiv_2507_01591.exists_schwarzSymmetric_submass_cluster`: shared concentration-free
  compactness engine
  extracting a nontrivial discrete Schwarz-symmetric profile $u \in H^1(\mathbb{Z}^N)$ with
  $0 < \|u\|_{\ell^2}^2 \le m$ and $I(u) \le E_m$ whenever $m > 0$ and $E_m < 0$, without requiring
  `(f₂)`.
* `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_monotoneOn_Ioi`,
  `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_ray`,
  `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_union`: attainment of $E_m <
  0$ by a strictly
  positive Schwarz-symmetric solution $(u, \lambda)$ of $(P_m)$ when $t \mapsto F(t)/t^2$ is
  non-decreasing on $(0, +\infty)$ (and under both radial and union forms of `(f₂)`).
* `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_strictAntiOn`: attainment of
  $E_m < 0$ without
  `(f₂)` whenever $m \mapsto E_m$ is strictly decreasing on $(0, +\infty)$.
* `Papers.arxiv_2507_01591.exists_pos_mass_minEnergy_nonneg_of_boundedCriticalRatio`: small-mass
  nonnegativity
  $E_m \ge 0$ for $0 < m < m_0$ in dimensions $N \ge 2$ under `(f₁)` and `(f₅)` via the discrete
  Gagliardo–Nirenberg inequality.
* `Papers.arxiv_2507_01591.minEnergy_lt_zero_of_infiniteCriticalRatio`: strict negativity $E_m <
  0$ for all $m > 0$
  in dimensions $N \ge 1$ under `(f₁)` and `(f₇)` via mass-normalized discrete pyramid profiles.
* `Papers.arxiv_2507_01591.not_exists_minimizer_of_rayStrictlyIncreasing`,
  `Papers.arxiv_2507_01591.not_exists_minimizer_of_unionStrictlyIncreasing`: non-achievement of
  $E_m = 0$ below a
  nonnegative energy level $m_1 > m$ under both the radial and literal union formulations of `(f₆)`.

## Source correspondence

Corresponds to Section 3 (`\label{secproof}`, lines 583–747) of `arXiv:2507.01591v1`:
* Lemma 3.4 (`\label{lemachieved}`, lines 583–664) and Eq. `\label{abs}` / `\label{eqfepsilon}`:
  `Papers.arxiv_2507_01591.absH1`, `Papers.arxiv_2507_01591.energyFunctional_abs_le`,
  `Papers.arxiv_2507_01591.energyFunctional_discreteSchwarzRearr_le`,
  `Papers.arxiv_2507_01591.exists_schwarzSymmetric_submass_cluster`,
  `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_monotoneOn_Ioi`,
  `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_ray`,
  `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_union`.
* Lemma 3.5(ii)–(iii) (`\label{lemem}`, lines 670–672, 689–722) and Eq. `\label{eqgn}`:
  `Papers.arxiv_2507_01591.exists_pos_mass_minEnergy_nonneg_of_boundedCriticalRatio`,
  `Papers.arxiv_2507_01591.not_exists_minimizer_of_rayStrictlyIncreasing`,
  `Papers.arxiv_2507_01591.not_exists_minimizer_of_unionStrictlyIncreasing`.
* Proof of Theorem 1.3 (`\label{th2}`, lines 728–747) and Eq. `\label{eqgnc}`:
  `Papers.arxiv_2507_01591.minEnergy_lt_zero_of_infiniteCriticalRatio`,
  `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_strictAntiOn`.

## Formalization Notes

* **Statement discrepancy in `(f₂)` and `(f₆)` (`arXiv:2507.01591v1`,
  Section 1, lines 301 & 305; Lemma 3.4 `\label{lemachieved}`, line 640; Lemma 3.5(iii)
  `\label{lemem}`, line 719)**: In Lemma 3.4, the rescaling argument is applied exclusively to a
  nonnegative Schwarz-symmetric profile, so monotonicity of $F(t)/t^2$ on $(0, +\infty)$ suffices
  (`Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_monotoneOn_Ioi`), covering
  both
  `Papers.arxiv_2507_01591.IsRayNonDecreasing` and
  `Papers.arxiv_2507_01591.IsUnionNonDecreasing`. In Lemma 3.5(iii), direct
  rescaling of a potentially sign-changing minimizer uses radial strict monotonicity
  (`Papers.arxiv_2507_01591.not_exists_minimizer_of_rayStrictlyIncreasing`), while under literal
  union strict
  monotonicity (`Papers.arxiv_2507_01591.IsUnionStrictlyIncreasing`) truncating to the positive
  part $u_+$ before
  rescaling yields the same non-achievement conclusion for all $N \ge 1$
  (`Papers.arxiv_2507_01591.not_exists_minimizer_of_unionStrictlyIncreasing`).-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal lp

namespace Papers.arxiv_2507_01591

open LatticeSobolev

/-! ### 1. Pointwise Modulus, Symmetrization Decrease, and Sub-Mass Cluster Points -/

section SymmetrizationAndCluster

/-- Pointwise modulus $|u| \in H^1(\mathbb{Z}^N)$ of $u \in H^1(\mathbb{Z}^N)$. -/
def absH1 {N : ℕ} (u : LatticeH1 N) : LatticeH1 N :=
  ⟨⟨fun x ↦ |u x|, u.memℓp.norm⟩⟩

theorem absH1_def {N : ℕ} (u : LatticeH1 N) :
    absH1 u = ⟨⟨fun x ↦ |u x|, u.memℓp.norm⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_absH1 {N : ℕ} (u : LatticeH1 N) :
    (absH1 u : (Fin N → ℤ) → ℝ) = fun x ↦ |u x| :=
  rfl

@[simp, grind =]
theorem absH1_apply {N : ℕ} (u : LatticeH1 N) (x : Fin N → ℤ) :
    absH1 u x = |u x| :=
  rfl

/-- Pointwise nonnegativity $0 \le |u|(x)$ of `absH1 u`. -/
theorem absH1_nonneg {N : ℕ} (u : LatticeH1 N) (x : Fin N → ℤ) :
    0 ≤ absH1 u x :=
  abs_nonneg (u x)

@[simp, grind =]
theorem norm_toLp_absH1 {N : ℕ} (u : LatticeH1 N) :
    ‖(absH1 u).toLp‖ = ‖u.toLp‖ := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2pos, lp.norm_eq_tsum_rpow h2pos]
  exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) (tsum_congr fun x ↦ by simp [absH1_def])

/-- `absH1` preserves the $\ell^2(\mathbb{Z}^N)$ norm under `latticeH1EquivLp2 N`. -/
theorem norm_lp2_absH1_eq {N : ℕ} (u : LatticeH1 N) :
    ‖latticeH1EquivLp2 N (absH1 u)‖ = ‖latticeH1EquivLp2 N u‖ :=
  norm_toLp_absH1 u

/-- Taking the pointwise modulus `absH1` preserves membership in `massSphere N m`. -/
theorem absH1_mem_massSphere {N : ℕ} {m : ℝ} {u : LatticeH1 N}
    (hu : u ∈ massSphere N m) :
    absH1 u ∈ massSphere N m := by
  rw [mem_massSphere_iff, norm_lp2_absH1_eq]
  exact mem_massSphere_iff.mp hu

/-- Under continuity, `IsZeroTangent`, and `IsPotentialAbsMajorized`, replacing `u` by `absH1 u`
never increases `energyFunctional N f`. -/
theorem energyFunctional_abs_le {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf3 : IsPotentialAbsMajorized f)
    (u : LatticeH1 N) :
    energyFunctional N f (absH1 u) ≤ energyFunctional N f u := by
  rw [energyFunctional_def, energyFunctional_def]
  have hdir : dirichletEnergy (absH1 u) ≤ dirichletEnergy u := by
    rw [coe_absH1]
    exact dirichletEnergy_abs_le u.memℓp
  have hpot : (∑' x : Fin N → ℤ, potential f (u x)) ≤
      ∑' x : Fin N → ℤ, potential f (absH1 u x) :=
    (hf1.summable_potential_comp hf_cont u).tsum_le_tsum
      (fun x ↦ by rw [absH1_apply]; exact isPotentialAbsMajorized_iff.mp hf3 (u x))
      (hf1.summable_potential_comp hf_cont (absH1 u))
  linarith

/-- Bundled discrete Schwarz rearrangement on `LatticeH1 N` preserves membership in
`massSphere N m`. -/
theorem discreteSchwarzRearr_mem_massSphere {N : ℕ} {m : ℝ} {u : LatticeH1 N}
    (hu : u ∈ massSphere N m) :
    u.discreteSchwarzRearr ∈ massSphere N m := by
  rw [mem_massSphere_iff, LatticeH1.norm_lp2_discreteSchwarzRearr_eq]
  exact mem_massSphere_iff.mp hu

/-- For every `u : LatticeH1 N`, the underlying function of `u.discreteSchwarzRearr` belongs to
`schwarzSymmetricSet N`. -/
theorem coe_discreteSchwarzRearr_mem_schwarzSymmetricSet {N : ℕ} (u : LatticeH1 N) :
    ⇑u.discreteSchwarzRearr ∈ schwarzSymmetricSet N :=
  mem_schwarzSymmetricSet_iff.mpr u.isDiscreteSchwarzSymmetric_discreteSchwarzRearr

/-- Under continuity, `IsZeroTangent`, and `IsPotentialAbsMajorized`, discrete Schwarz
rearrangement never increases `energyFunctional N f`. -/
theorem energyFunctional_discreteSchwarzRearr_le {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf3 : IsPotentialAbsMajorized f)
    (u : LatticeH1 N) :
    energyFunctional N f u.discreteSchwarzRearr ≤ energyFunctional N f u := by
  refine le_trans ?_ (energyFunctional_abs_le hf_cont hf1 hf3 u)
  rw [energyFunctional_def, energyFunctional_def]
  have hadm : IsLatticeAdmissible (fun x ↦ |u x|) :=
    u.memℓp.isLatticeAdmissible_abs (by norm_num) (by norm_num)
  have hdir : dirichletEnergy u.discreteSchwarzRearr ≤ dirichletEnergy (absH1 u) := by
    rw [LatticeH1.coe_discreteSchwarzRearr, coe_absH1]
    exact dirichletEnergy_discreteSchwarzRearr_le (fun x ↦ abs_nonneg (u x)) u.memℓp.norm
  have hpot : (∑' x : Fin N → ℤ, potential f (u.discreteSchwarzRearr x)) =
      ∑' x : Fin N → ℤ, potential f (absH1 u x) := by
    simp only [LatticeH1.discreteSchwarzRearr_apply, absH1_apply]
    exact tsum_comp_discreteSchwarzRearr hadm (potential_zero f)
  linarith

private lemma summable_sq_latticeH1 {N : ℕ} (u : LatticeH1 N) :
    Summable fun x : Fin N → ℤ ↦ (u x) ^ 2 := by
  have h := u.memℓp.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma bddBelow_massSphere {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (m : ℝ) :
    BddBelow (energyFunctional N f '' massSphere N m) := by
  obtain ⟨C, _, hC⟩ := hf1.exists_abs_le_mul hf_cont (Real.sqrt m)
  refine ⟨-(C / 2 * max m 0), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hm0 : 0 ≤ m := nonneg_of_mem_massSphere hu
  have hpot_le : (∑' x : Fin N → ℤ, potential f (u x)) ≤ C / 2 * m := by
    calc
      (∑' x : Fin N → ℤ, potential f (u x))
          ≤ ∑' x : Fin N → ℤ, C / 2 * (u x) ^ 2 :=
            (hf1.summable_potential_comp hf_cont u).tsum_le_tsum
              (fun x ↦ (le_abs_self _).trans
                ((hC (u x) (norm_apply_le_sqrt_of_mem_massSphere hu x)).2))
              ((summable_sq_latticeH1 u).mul_left (C / 2))
      _ = C / 2 * ∑' x : Fin N → ℤ, (u x) ^ 2 := tsum_mul_left
      _ = C / 2 * m := by rw [mem_massSphere_iff_tsum_sq.mp hu]
  rw [energyFunctional_def, max_eq_left hm0]
  linarith [dirichletEnergy_nonneg u]

private def symmCubeFinset (N K : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

private lemma mem_symmCubeFinset_iff {N K : ℕ} {x : Fin N → ℤ} :
    x ∈ symmCubeFinset N K ↔ ∀ i : Fin N, (x i).natAbs ≤ K := by
  simp only [symmCubeFinset, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun _ ↦ by omega

private lemma abs_tsum_compl_potential_le {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m η δ : ℝ} (hη : 0 ≤ η)
    (hδ : ∀ t : ℝ, |t| ≤ δ → |potential f t| ≤ η * t ^ 2)
    {K : ℕ} (hK : Real.sqrt m * ((2 * K + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ δ)
    {g : LatticeH1 N} (hg_symm : ⇑g ∈ schwarzSymmetricSet N)
    (hg_mass : ‖latticeH1EquivLp2 N g‖ ^ 2 ≤ m) :
    |∑' x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K}, potential f (g x.1)| ≤ η * m := by
  have hsymm : IsDiscreteSchwarzSymmetric g := mem_schwarzSymmetricSet_iff.mp hg_symm
  have hg_norm : ‖g.toLp‖ ≤ Real.sqrt m := by
    rw [← latticeH1EquivLp2_apply]
    exact Real.le_sqrt_of_sq_le hg_mass
  have hpt : ∀ x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K},
      |potential f (g x.1)| ≤ η * (g x.1) ^ 2 := fun x ↦ by
    have hx_not : ∃ i : Fin N, K < (x.1 i).natAbs := by
      have h := x.2
      rw [mem_symmCubeFinset_iff] at h
      push Not at h
      exact h
    have hg_le : g x.1 ≤ δ := by
      have hdec := hsymm.apply_le_norm_mul_of_lt_natAbs
        (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) g.memℓp hx_not
      rw [ENNReal.toReal_ofNat] at hdec
      exact (hdec.trans (mul_le_mul_of_nonneg_right hg_norm (by positivity))).trans hK
    have habs : |g x.1| ≤ δ := by rwa [abs_of_nonneg (hsymm.nonneg x.1)]
    exact hδ (g x.1) habs
  have hsum_pot : Summable fun x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K} ↦
      potential f (g x.1) :=
    (hf1.summable_potential_comp hf_cont g).subtype _
  have hsum_sq : Summable fun x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K} ↦ (g x.1) ^ 2 :=
    (summable_sq_latticeH1 g).subtype _
  have hsub_le_all : (∑' x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K}, (g x.1) ^ 2) ≤ m := by
    have hsplit := ((summable_sq_latticeH1 g).sum_add_tsum_subtype_compl (symmCubeFinset N K)).symm
    have hfin_nn : 0 ≤ ∑ x ∈ symmCubeFinset N K, (g x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hall : (∑' x : Fin N → ℤ, (g x) ^ 2) ≤ m := by
      rwa [LatticeH1.tsum_sq_eq_norm_toLp_sq, ← latticeH1EquivLp2_apply]
    linarith
  calc
    |∑' x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K}, potential f (g x.1)|
        ≤ ∑' x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K}, |potential f (g x.1)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_pot.norm
    _ ≤ ∑' x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K}, η * (g x.1) ^ 2 :=
        hsum_pot.norm.congr (fun _ ↦ Real.norm_eq_abs _) |>.tsum_le_tsum hpt (hsum_sq.mul_left η)
    _ = η * ∑' x : {x : Fin N → ℤ // x ∉ symmCubeFinset N K}, (g x.1) ^ 2 := tsum_mul_left
    _ ≤ η * m := mul_le_mul_of_nonneg_left hsub_le_all hη

private lemma tendsto_tsum_potential_of_schwarzSymmetric {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) {m : ℝ} (hm : 0 < m)
    {w : ℕ → LatticeH1 N} {u : LatticeH1 N}
    (hw_symm : ∀ k, ⇑(w k) ∈ schwarzSymmetricSet N)
    (hw_mass : ∀ k, ‖latticeH1EquivLp2 N (w k)‖ ^ 2 ≤ m)
    (hu_symm : ⇑u ∈ schwarzSymmetricSet N)
    (hu_mass : ‖latticeH1EquivLp2 N u‖ ^ 2 ≤ m)
    (hlim : ∀ x : Fin N → ℤ, Tendsto (fun k ↦ w k x) atTop (𝓝 (u x))) :
    Tendsto (fun k ↦ ∑' x : Fin N → ℤ, potential f (w k x)) atTop
      (𝓝 (∑' x : Fin N → ℤ, potential f (u x))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (4 * m)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hnear⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hf1.tendsto_potential_div_sq η hη_pos
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  have hδ_bound : ∀ t : ℝ, |t| ≤ δ → |potential f t| ≤ η * t ^ 2 := fun t ht ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht_lt : dist t 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero]
        exact ht.trans_lt (half_lt_self hδ₀)
      have hq := hnear ht0 ht_lt
      rw [Real.dist_eq, sub_zero, abs_div, abs_sq] at hq
      exact (div_le_iff₀ (sq_pos_of_ne_zero ht0)).mp hq.le
  have htend_odd : Tendsto (fun K : ℕ ↦ ((2 * K + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨Nat.ceil b, fun K hK ↦ by
      have hb : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have hK' : (Nat.ceil b : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
      push_cast; linarith⟩
  have htend_decay : Tendsto
      (fun K : ℕ ↦ Real.sqrt m * ((2 * K + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      htend_odd).const_mul (Real.sqrt m)
  obtain ⟨K, hK_lt⟩ := (htend_decay.eventually (Iio_mem_nhds hδ_pos)).exists
  let B := symmCubeFinset N K
  have hcont_pot := continuous_potential hf_cont
  have htend_box : Tendsto (fun k : ℕ ↦ ∑ x ∈ B, potential f (w k x)) atTop
      (𝓝 (∑ x ∈ B, potential f (u x))) :=
    tendsto_finsetSum B fun x _ ↦ (hcont_pot.tendsto (u x)).comp (hlim x)
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp htend_box (ε / 2) (half_pos hε)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hsplit_wk := ((hf1.summable_potential_comp hf_cont (w k)).sum_add_tsum_subtype_compl B).symm
  have hsplit_u := ((hf1.summable_potential_comp hf_cont u).sum_add_tsum_subtype_compl B).symm
  have htail_wk : |∑' x : {x : Fin N → ℤ // x ∉ B}, potential f (w k x.1)| ≤ ε / 4 := by
    have h := abs_tsum_compl_potential_le hf_cont hf1 hη_pos.le hδ_bound
      (le_of_lt hK_lt) (hw_symm k) (hw_mass k)
    have hηm : η * m = ε / 4 := by dsimp [η]; field_simp [hm.ne']
    rwa [hηm] at h
  have htail_u : |∑' x : {x : Fin N → ℤ // x ∉ B}, potential f (u x.1)| ≤ ε / 4 := by
    have h := abs_tsum_compl_potential_le hf_cont hf1 hη_pos.le hδ_bound
      (le_of_lt hK_lt) hu_symm hu_mass
    have hηm : η * m = ε / 4 := by dsimp [η]; field_simp [hm.ne']
    rwa [hηm] at h
  have hbox_lt : |(∑ x ∈ B, potential f (w k x)) - ∑ x ∈ B, potential f (u x)| < ε / 2 := by
    simpa [Real.dist_eq] using hk₀ k hk
  rw [Real.dist_eq, hsplit_wk, hsplit_u]
  set Sw := ∑ x ∈ B, potential f (w k x)
  set Su := ∑ x ∈ B, potential f (u x)
  set Tw := ∑' x : {x : Fin N → ℤ // x ∉ B}, potential f (w k x.1)
  set Tu := ∑' x : {x : Fin N → ℤ // x ∉ B}, potential f (u x.1)
  have htri : |(Sw + Tw) - (Su + Tu)| ≤ |Sw - Su| + |Tw| + |Tu| := by
    calc
      |(Sw + Tw) - (Su + Tu)| = |(Sw - Su) + (Tw - Tu)| := by ring_nf
      _ ≤ |Sw - Su| + |Tw - Tu| := abs_add_le _ _
      _ ≤ |Sw - Su| + (|Tw| + |Tu|) := add_le_add_right (abs_sub _ _) _
      _ = |Sw - Su| + |Tw| + |Tu| := by ring
  linarith

/-- **Schwarz-Symmetric Sub-Mass Cluster Point Lemma**: if $f$ is continuous and satisfies
`IsZeroTangent` and `IsPotentialAbsMajorized` (without requiring monotonicity of $F(t)/t^2$), then
for every $m > 0$ with $E_m < 0$ there exists a Schwarz-symmetric profile $u \in H^1(\mathbb{Z}^N)$
satisfying $0 < \|u\|_{\ell^2}^2 \le m$ and $I(u) \le E_m$. -/
theorem exists_schwarzSymmetric_submass_cluster {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf3 : IsPotentialAbsMajorized f)
    {m : ℝ} (hm : 0 < m) (hneg : minEnergy N f m < 0) :
    ∃ u : LatticeH1 N,
      ⇑u ∈ schwarzSymmetricSet N ∧
      0 < ‖latticeH1EquivLp2 N u‖ ^ 2 ∧
      ‖latticeH1EquivLp2 N u‖ ^ 2 ≤ m ∧
      energyFunctional N f u ≤ minEnergy N f m := by
  have hbdd : BddBelow (energyFunctional N f '' massSphere N m) :=
    bddBelow_massSphere hf_cont hf1 m
  have hne : (energyFunctional N f '' massSphere N m).Nonempty :=
    (nonempty_massSphere hm.le).image _
  have hex_min : ∀ n : ℕ, ∃ v ∈ massSphere N m,
      energyFunctional N f v < minEnergy N f m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : minEnergy N f m < minEnergy N f m + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [minEnergy_def] at hlt
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨v, hv, hv_lt⟩
  choose v_seq hv_mem hv_lt using hex_min
  let u_seq : ℕ → LatticeH1 N := fun n ↦ (v_seq n).discreteSchwarzRearr
  have hu_mem : ∀ n, u_seq n ∈ massSphere N m :=
    fun n ↦ discreteSchwarzRearr_mem_massSphere (hv_mem n)
  have hu_symm : ∀ n, ⇑(u_seq n) ∈ schwarzSymmetricSet N :=
    fun n ↦ coe_discreteSchwarzRearr_mem_schwarzSymmetricSet (v_seq n)
  have hu_energy_tend : Tendsto (fun n ↦ energyFunctional N f (u_seq n)) atTop
      (𝓝 (minEnergy N f m)) := by
    have htend_rhs : Tendsto (fun n : ℕ ↦ minEnergy N f m + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (minEnergy N f m)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [minEnergy_def]
      exact csInf_le hbdd ⟨u_seq n, hu_mem n, rfl⟩
    · exact (energyFunctional_discreteSchwarzRearr_le hf_cont hf1 hf3 (v_seq n)).trans
        (hv_lt n).le
  obtain ⟨v₀, hvp, φ, hφ, hvS, hnorm4⟩ :=
    exists_subseq_norm_tendsto_zero_of_isDiscreteSchwarzSymmetric
      (p := 2) (q := 4) (by norm_num) (by norm_num) (by norm_num)
      (fun n ↦ ⇑(u_seq n))
      (fun n ↦ mem_schwarzSymmetricSet_iff.mp (hu_symm n))
      (fun n ↦ (u_seq n).memℓp)
      ⟨Real.sqrt m, fun n ↦ (norm_lp2_eq_sqrt_of_mem_massSphere (hu_mem n)).le⟩
  let u : LatticeH1 N := ⟨⟨v₀, hvp⟩⟩
  have hpt_φ : ∀ x : Fin N → ℤ, Tendsto (fun k ↦ u_seq (φ k) x) atTop (𝓝 (u x)) := fun x ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm4
    let d : lp (fun _ : Fin N → ℤ ↦ ℝ) 4 :=
      ⟨⇑(u_seq (φ k)), (u_seq (φ k)).memℓp.of_exponent_ge (by norm_num)⟩ -
        ⟨v₀, hvp.of_exponent_ge (by norm_num)⟩
    exact lp.norm_apply_le_norm (by norm_num : (4 : ℝ≥0∞) ≠ 0) d x
  have hdir_in_Icc : ∀ k : ℕ,
      dirichletEnergy (u_seq (φ k)) ∈ Set.Icc (0 : ℝ) (4 * (N : ℝ) * m) := fun k ↦ by
    refine ⟨dirichletEnergy_nonneg _, ?_⟩
    have hle := dirichletEnergy_le_four_mul_tsum_sq (u_seq (φ k)).memℓp
    rwa [mem_massSphere_iff_tsum_sq.mp (hu_mem (φ k))] at hle
  obtain ⟨D, _, ψ, hψ, hdir_tend⟩ := isCompact_Icc.tendsto_subseq hdir_in_Icc
  let w_seq : ℕ → LatticeH1 N := fun k ↦ u_seq (φ (ψ k))
  have hw_pt : ∀ x : Fin N → ℤ, Tendsto (fun k ↦ w_seq k x) atTop (𝓝 (u x)) :=
    fun x ↦ (hpt_φ x).comp hψ.tendsto_atTop
  have hu_mass_le : ‖latticeH1EquivLp2 N u‖ ^ 2 ≤ m := by
    rw [latticeH1EquivLp2_apply, ← LatticeH1.tsum_sq_eq_norm_toLp_sq]
    refine Real.tsum_le_of_sum_le (fun x ↦ sq_nonneg (u x)) fun S ↦ ?_
    have htend_S : Tendsto (fun k ↦ ∑ x ∈ S, (w_seq k x) ^ 2) atTop
        (𝓝 (∑ x ∈ S, (u x) ^ 2)) :=
      tendsto_finsetSum S fun x _ ↦ (hw_pt x).pow 2
    refine le_of_tendsto htend_S (Eventually.of_forall fun k ↦ ?_)
    calc
      ∑ x ∈ S, (w_seq k x) ^ 2
          ≤ ∑' x : Fin N → ℤ, (w_seq k x) ^ 2 :=
            (summable_sq_latticeH1 (w_seq k)).sum_le_tsum S fun _ _ ↦ sq_nonneg _
      _ = m := mem_massSphere_iff_tsum_sq.mp (hu_mem (φ (ψ k)))
  have hdir_le : dirichletEnergy u ≤ D := by
    rw [dirichletEnergy_def]
    refine Real.tsum_le_of_sum_le (fun x ↦ gradNormSq_nonneg u x) fun S ↦ ?_
    have htend_grad : Tendsto (fun k ↦ ∑ x ∈ S, gradNormSq (w_seq k) x) atTop
        (𝓝 (∑ x ∈ S, gradNormSq u x)) := by
      refine tendsto_finsetSum S fun x _ ↦ ?_
      simp_rw [gradNormSq_eq]
      exact (tendsto_finsetSum (latticeNeighbors N x) fun y _ ↦
        ((hw_pt y).sub (hw_pt x)).pow 2).const_mul (1 / 2 : ℝ)
    refine le_of_tendsto_of_tendsto htend_grad hdir_tend (Eventually.of_forall fun k ↦ ?_)
    change ∑ x ∈ S, gradNormSq (w_seq k) x ≤ dirichletEnergy (w_seq k)
    rw [dirichletEnergy_def]
    exact (summable_gradNormSq (w_seq k).memℓp).sum_le_tsum S fun _ _ ↦ gradNormSq_nonneg _ _
  have hu_symm_set : ⇑u ∈ schwarzSymmetricSet N := mem_schwarzSymmetricSet_iff.mpr hvS
  have hpot_tend : Tendsto (fun k ↦ ∑' x : Fin N → ℤ, potential f (w_seq k x)) atTop
      (𝓝 (∑' x : Fin N → ℤ, potential f (u x))) :=
    tendsto_tsum_potential_of_schwarzSymmetric hf_cont hf1 hm
      (fun k ↦ hu_symm (φ (ψ k)))
      (fun k ↦ (mem_massSphere_iff.mp (hu_mem (φ (ψ k)))).le)
      hu_symm_set hu_mass_le hw_pt
  have hw_energy_tend : Tendsto (fun k ↦ energyFunctional N f (w_seq k)) atTop
      (𝓝 (minEnergy N f m)) :=
    hu_energy_tend.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hw_energy_lim : Tendsto (fun k ↦ energyFunctional N f (w_seq k)) atTop
      (𝓝 ((1 / 2 : ℝ) * D - ∑' x : Fin N → ℤ, potential f (u x))) := by
    simp_rw [energyFunctional_def]
    exact (hdir_tend.const_mul (1 / 2 : ℝ)).sub hpot_tend
  have hlim_eq : (1 / 2 : ℝ) * D - (∑' x : Fin N → ℤ, potential f (u x)) = minEnergy N f m :=
    tendsto_nhds_unique hw_energy_lim hw_energy_tend
  have hu_energy_le : energyFunctional N f u ≤ minEnergy N f m := by
    rw [energyFunctional_def, ← hlim_eq]
    linarith
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, energyFunctional_zero] at hu_energy_le
    linarith
  have hu_lp_ne : latticeH1EquivLp2 N u ≠ 0 :=
    (map_ne_zero_iff (latticeH1EquivLp2 N) (latticeH1EquivLp2 N).injective).mpr hu_ne
  have hu_pos : 0 < ‖latticeH1EquivLp2 N u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu_lp_ne)
  exact ⟨u, hu_symm_set, hu_pos, hu_mass_le, hu_energy_le⟩

end SymmetrizationAndCluster

/-! ### 2. Attainment of Positive Schwarz-Symmetric Minimizers -/

section MinimizerAttainment

private lemma mul_sq_le_potential_mul_of_monotoneOn_Ioi {f : ℝ → ℝ}
    (hf2_pos : MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0))
    {τ : ℝ} (hτ : 1 ≤ τ) {t : ℝ} (ht : 0 ≤ t) :
    τ ^ 2 * potential f t ≤ potential f (τ * t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
    have hle := hf2_pos ht_pos (mul_pos hτ_pos ht_pos) (le_mul_of_one_le_left ht_pos.le hτ)
    have hsq_pos : 0 < (τ * t) ^ 2 := sq_pos_of_pos (mul_pos hτ_pos ht_pos)
    calc
      τ ^ 2 * potential f t = potential f t / t ^ 2 * (τ * t) ^ 2 := by
        field_simp [ht_pos.ne']
      _ ≤ potential f (τ * t) := (le_div_iff₀ hsq_pos).mp hle

private lemma energyFunctional_smul_le_of_monotoneOn_Ioi {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf2_pos : MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0))
    {τ : ℝ} (hτ : 1 ≤ τ) {u : LatticeH1 N} (hu_nonneg : ∀ x, 0 ≤ u x) :
    energyFunctional N f (τ • u) ≤ τ ^ 2 * energyFunctional N f u := by
  rw [energyFunctional_def, energyFunctional_def, LatticeH1.coe_smul, dirichletEnergy_smul]
  have hsum1 : Summable fun x : Fin N → ℤ ↦ τ ^ 2 * potential f (u x) :=
    (hf1.summable_potential_comp hf_cont u).mul_left (τ ^ 2)
  have hsum2 : Summable fun x : Fin N → ℤ ↦ potential f ((τ • u) x) :=
    hf1.summable_potential_comp hf_cont (τ • u)
  have htsum_le : τ ^ 2 * (∑' x : Fin N → ℤ, potential f (u x)) ≤
      ∑' x : Fin N → ℤ, potential f ((τ • u) x) := by
    rw [← tsum_mul_left]
    exact hsum1.tsum_le_tsum
      (fun x ↦ mul_sq_le_potential_mul_of_monotoneOn_Ioi hf2_pos hτ (hu_nonneg x)) hsum2
  calc
    (1 / 2 : ℝ) * (τ ^ 2 * dirichletEnergy ⇑u) - ∑' x : Fin N → ℤ, potential f ((τ • ⇑u) x)
        ≤ (1 / 2 : ℝ) * (τ ^ 2 * dirichletEnergy ⇑u) -
            τ ^ 2 * ∑' x : Fin N → ℤ, potential f (u x) :=
          sub_le_sub_left htsum_le _
    _ = τ ^ 2 * ((1 / 2 : ℝ) * dirichletEnergy ⇑u - ∑' x : Fin N → ℤ, potential f (u x)) := by
        ring

/-- **Existence of Positive Schwarz-Symmetric Constrained Minimizers (Positive-Axis Monotonicity)**:
if $f$ is continuous, satisfies `IsZeroTangent` and `IsPotentialAbsMajorized`, and
$t \mapsto F(t)/t^2$ is non-decreasing on $(0, +\infty)$, then for every $m > 0$ with $E_m < 0$ the
infimum $E_m$ is attained by a strictly positive Schwarz-symmetric function $u \in S_m$ satisfying
$-\Delta u = f(u) + \lambda u$ on $\mathbb{Z}^N$ for some Lagrange multiplier
$\lambda \in \mathbb{R}$. -/
theorem exists_pos_schwarzSymmetric_minimizer_of_monotoneOn_Ioi {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf2_pos : MonotoneOn (fun t : ℝ ↦ potential f t / t ^ 2) (Set.Ioi 0))
    (hf3 : IsPotentialAbsMajorized f)
    {m : ℝ} (hm : 0 < m) (hneg : minEnergy N f m < 0) :
    ∃ u ∈ massSphere N m,
      energyFunctional N f u = minEnergy N f m ∧
      ⇑u ∈ schwarzSymmetricSet N ∧
      (∀ x : Fin N → ℤ, 0 < u x) ∧
      ∃ lam : ℝ, IsNormalizedSolution N f m u lam := by
  obtain ⟨u, hu_symm, hm₁_pos, hm₁_le, hu_energy_le⟩ :=
    exists_schwarzSymmetric_submass_cluster hf_cont hf1 hf3 hm hneg
  set m₁ : ℝ := ‖latticeH1EquivLp2 N u‖ ^ 2
  have hu_nonneg : ∀ x : Fin N → ℤ, 0 ≤ u x :=
    fun x ↦ (mem_schwarzSymmetricSet_iff.mp hu_symm).nonneg x
  let τ : ℝ := Real.sqrt (m / m₁)
  have hdiv_ge1 : 1 ≤ m / m₁ := (one_le_div hm₁_pos).mpr hm₁_le
  have hτ_ge1 : 1 ≤ τ := Real.one_le_sqrt.mpr hdiv_ge1
  have hτ_sphere : τ • u ∈ massSphere N m :=
    smul_mem_massSphere hm₁_pos hm.le (mem_massSphere_iff.mpr rfl)
  have hbdd : BddBelow (energyFunctional N f '' massSphere N m) :=
    bddBelow_massSphere hf_cont hf1 m
  have hchain : minEnergy N f m ≤ τ ^ 2 * minEnergy N f m := by
    calc
      minEnergy N f m ≤ energyFunctional N f (τ • u) := by
        rw [minEnergy_def]
        exact csInf_le hbdd ⟨τ • u, hτ_sphere, rfl⟩
      _ ≤ τ ^ 2 * energyFunctional N f u :=
          energyFunctional_smul_le_of_monotoneOn_Ioi hf_cont hf1 hf2_pos hτ_ge1 hu_nonneg
      _ ≤ τ ^ 2 * minEnergy N f m :=
          mul_le_mul_of_nonneg_left hu_energy_le (sq_nonneg τ)
  have hτ_sq : τ ^ 2 = m / m₁ := Real.sq_sqrt (div_nonneg hm.le hm₁_pos.le)
  have hdiv_le1 : m / m₁ ≤ 1 := by
    rw [hτ_sq] at hchain
    by_contra! hgt
    have : m / m₁ * minEnergy N f m < 1 * minEnergy N f m :=
      mul_lt_mul_of_neg_right hgt hneg
    linarith
  have hm₁_eq : m₁ = m := by
    have hdiv_eq : m / m₁ = 1 := le_antisymm hdiv_le1 hdiv_ge1
    exact ((div_eq_one_iff_eq hm₁_pos.ne').mp hdiv_eq).symm
  have hu_sphere : u ∈ massSphere N m := mem_massSphere_iff.mpr hm₁_eq
  have hEm_le_u : minEnergy N f m ≤ energyFunctional N f u := by
    rw [minEnergy_def]
    exact csInf_le hbdd ⟨u, hu_sphere, rfl⟩
  have hu_eq : energyFunctional N f u = minEnergy N f m := le_antisymm hu_energy_le hEm_le_u
  have hmin : ∀ v ∈ massSphere N m, energyFunctional N f u ≤ energyFunctional N f v := by
    intro v hv
    rw [hu_eq, minEnergy_def]
    exact csInf_le hbdd ⟨v, hv, rfl⟩
  exact ⟨u, hu_sphere, hu_eq, hu_symm,
    pos_of_nonneg_of_isMinOn_massSphere hf_cont hf1 hm hu_sphere hu_nonneg hmin,
    exists_lagrangeMultiplier_of_isMinOn hf_cont hf1 hm hu_sphere hmin⟩

/-- Attainment of a strictly positive Schwarz-symmetric minimizer and normalized solution of
$-\Delta u = f(u) + \lambda u$ when $m > 0$ and $E_m < 0$, under continuity, `IsZeroTangent`,
`IsRayNonDecreasing`, and `IsPotentialAbsMajorized`. -/
theorem exists_pos_schwarzSymmetric_minimizer_of_ray {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf2 : IsRayNonDecreasing f)
    (hf3 : IsPotentialAbsMajorized f) {m : ℝ} (hm : 0 < m)
    (hneg : minEnergy N f m < 0) :
    ∃ u ∈ massSphere N m,
      energyFunctional N f u = minEnergy N f m ∧
      ⇑u ∈ schwarzSymmetricSet N ∧
      (∀ x : Fin N → ℤ, 0 < u x) ∧
      ∃ lam : ℝ, IsNormalizedSolution N f m u lam :=
  exists_pos_schwarzSymmetric_minimizer_of_monotoneOn_Ioi hf_cont hf1 hf2.monotoneOn_Ioi hf3
    hm hneg

/-- Attainment of a strictly positive Schwarz-symmetric minimizer and normalized solution of
$-\Delta u = f(u) + \lambda u$ when $m > 0$ and $E_m < 0$, under continuity, `IsZeroTangent`,
`IsUnionNonDecreasing`, and `IsPotentialAbsMajorized`. -/
theorem exists_pos_schwarzSymmetric_minimizer_of_union {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf2 : IsUnionNonDecreasing f)
    (hf3 : IsPotentialAbsMajorized f) {m : ℝ} (hm : 0 < m)
    (hneg : minEnergy N f m < 0) :
    ∃ u ∈ massSphere N m,
      energyFunctional N f u = minEnergy N f m ∧
      ⇑u ∈ schwarzSymmetricSet N ∧
      (∀ x : Fin N → ℤ, 0 < u x) ∧
      ∃ lam : ℝ, IsNormalizedSolution N f m u lam :=
  exists_pos_schwarzSymmetric_minimizer_of_monotoneOn_Ioi hf_cont hf1 hf2.monotoneOn_Ioi hf3
    hm hneg

/-- **Existence of Positive Schwarz-Symmetric Minimizers via Strict Energy-Curve Monotonicity**:
if $f$ is continuous and satisfies `IsZeroTangent` and `IsPotentialAbsMajorized`, and
$m \mapsto E_m$ is strictly decreasing on $(0, +\infty)$, then for every $m > 0$ with $E_m < 0$
the infimum $E_m$ is attained by a strictly positive Schwarz-symmetric normalized solution
$(u, \lambda)$ of $-\Delta u = f(u) + \lambda u$. -/
theorem exists_pos_schwarzSymmetric_minimizer_of_strictAntiOn {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf3 : IsPotentialAbsMajorized f)
    (hanti : StrictAntiOn (minEnergy N f) (Set.Ioi 0))
    {m : ℝ} (hm : 0 < m) (hneg : minEnergy N f m < 0) :
    ∃ u ∈ massSphere N m,
      energyFunctional N f u = minEnergy N f m ∧
      ⇑u ∈ schwarzSymmetricSet N ∧
      (∀ x : Fin N → ℤ, 0 < u x) ∧
      ∃ lam : ℝ, IsNormalizedSolution N f m u lam := by
  obtain ⟨u, hu_symm, hm₁_pos, hm₁_le, hu_energy_le⟩ :=
    exists_schwarzSymmetric_submass_cluster hf_cont hf1 hf3 hm hneg
  set m₁ : ℝ := ‖latticeH1EquivLp2 N u‖ ^ 2
  have hm₁_eq : m₁ = m := by
    rcases hm₁_le.eq_or_lt with heq | hlt
    · exact heq
    · exfalso
      have hEm₁_le : minEnergy N f m₁ ≤ energyFunctional N f u := by
        rw [minEnergy_def]
        exact csInf_le (bddBelow_massSphere hf_cont hf1 m₁) ⟨u, mem_massSphere_iff.mpr rfl, rfl⟩
      have hstrict : minEnergy N f m < minEnergy N f m₁ := hanti hm₁_pos hm hlt
      linarith
  have hu_sphere : u ∈ massSphere N m := mem_massSphere_iff.mpr hm₁_eq
  have hbdd : BddBelow (energyFunctional N f '' massSphere N m) :=
    bddBelow_massSphere hf_cont hf1 m
  have hu_eq : energyFunctional N f u = minEnergy N f m := by
    refine le_antisymm hu_energy_le ?_
    rw [minEnergy_def]
    exact csInf_le hbdd ⟨u, hu_sphere, rfl⟩
  have hmin : ∀ v ∈ massSphere N m, energyFunctional N f u ≤ energyFunctional N f v := by
    intro v hv
    rw [hu_eq, minEnergy_def]
    exact csInf_le hbdd ⟨v, hv, rfl⟩
  have hu_nonneg : ∀ x : Fin N → ℤ, 0 ≤ u x :=
    fun x ↦ (mem_schwarzSymmetricSet_iff.mp hu_symm).nonneg x
  exact ⟨u, hu_sphere, hu_eq, hu_symm,
    pos_of_nonneg_of_isMinOn_massSphere hf_cont hf1 hm hu_sphere hu_nonneg hmin,
    exists_lagrangeMultiplier_of_isMinOn hf_cont hf1 hm hu_sphere hmin⟩

end MinimizerAttainment

/-! ### 3. Discrete Gagliardo–Nirenberg Threshold Bounds and Sub-Threshold Non-Achievement -/

section ThresholdEstimatesAndNonAchievement

/-- **Small-Mass Energy Nonnegativity under Bounded Critical Ratio (`2 ≤ N`)**: if $N \ge 2$ and
$f$ is continuous and satisfies `IsZeroTangent` and `HasBoundedCriticalRatioAtZero N f`, then there
exists $m_0 > 0$ such that $0 \le E_m$ for all $0 < m < m_0$. -/
theorem exists_pos_mass_minEnergy_nonneg_of_boundedCriticalRatio {N : ℕ} (hN : 2 ≤ N)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf5 : HasBoundedCriticalRatioAtZero N f) :
    ∃ m₀ > 0, ∀ m : ℝ, 0 < m → m < m₀ → 0 ≤ minEnergy N f m := by
  obtain ⟨C, hC_pos, δ, hδ_pos, hpot⟩ := hf5.exists_potential_le
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hGN_pos : 0 < discreteGNConst N := discreteGNConst_pos hN1
  let A : ℝ := C * discreteGNConst N
  have hA_pos : 0 < A := mul_pos hC_pos hGN_pos
  let η : ℝ := (1 / (2 * A)) ^ ((N : ℝ) / 2)
  have hη_pos : 0 < η := by positivity
  let m₀ : ℝ := min (δ ^ 2) η
  have hm₀_pos : 0 < m₀ := lt_min (sq_pos_of_pos hδ_pos) hη_pos
  refine ⟨m₀, hm₀_pos, fun m hm hm_lt ↦ ?_⟩
  have hm_lt_δ2 : m < δ ^ 2 := hm_lt.trans_le (min_le_left _ _)
  have hsqrt_lt : Real.sqrt m < δ :=
    (Real.sqrt_lt_sqrt hm.le hm_lt_δ2).trans_eq (Real.sqrt_sq hδ_pos.le)
  have hm_le_η : m ≤ η := hm_lt.le.trans (min_le_right _ _)
  have hη_pow : η ^ ((2 : ℝ) / (N : ℝ)) = 1 / (2 * A) := by
    dsimp [η]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : (N : ℝ) / 2 * ((2 : ℝ) / (N : ℝ)) = 1 := by field_simp [hN_pos.ne']
    rw [hexp, Real.rpow_one]
  have hAm_le : A * m ^ ((2 : ℝ) / (N : ℝ)) ≤ 1 / 2 := by
    calc
      A * m ^ ((2 : ℝ) / (N : ℝ))
          ≤ A * η ^ ((2 : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hm.le hm_le_η (by positivity)) hA_pos.le
      _ = A * (1 / (2 * A)) := by rw [hη_pow]
      _ = 1 / 2 := by field_simp [hA_pos.ne']
  rw [minEnergy_def]
  refine le_csInf ((nonempty_massSphere hm.le).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hpot_sum_le : (∑' x : Fin N → ℤ, potential f (u x)) ≤ (1 / 2 : ℝ) * dirichletEnergy u := by
    calc
      (∑' x : Fin N → ℤ, potential f (u x))
          ≤ ∑' x : Fin N → ℤ, C * |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
            (hf1.summable_potential_comp hf_cont u).tsum_le_tsum
              (fun x ↦ hpot (u x)
                ((norm_apply_le_sqrt_of_mem_massSphere hu x).trans_lt hsqrt_lt))
              ((u.summable_rpow_critical hN1).mul_left C)
      _ = C * ∑' x : Fin N → ℤ, |u x| ^ (2 + (4 : ℝ) / (N : ℝ)) := tsum_mul_left
      _ ≤ C * (discreteGNConst N * dirichletEnergy u *
            (∑' x : Fin N → ℤ, (u x) ^ 2) ^ ((2 : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (tsum_rpow_critical_le_dirichletEnergy hN1 u.memℓp) hC_pos.le
      _ = (A * m ^ ((2 : ℝ) / (N : ℝ))) * dirichletEnergy u := by
          rw [mem_massSphere_iff_tsum_sq.mp hu]
          dsimp [A]
          ring
      _ ≤ (1 / 2 : ℝ) * dirichletEnergy u :=
          mul_le_mul_of_nonneg_right hAm_le (dirichletEnergy_nonneg u)
  rw [energyFunctional_def]
  linarith

/-- **Subcritical Strict Negativity for All Positive Masses (`1 ≤ N`)**: if $N \ge 1$ and $f$ is
continuous and satisfies `IsZeroTangent` and `HasInfiniteCriticalRatioAtZero N f`, then $E_m < 0$
for every $m > 0$. -/
theorem minEnergy_lt_zero_of_infiniteCriticalRatio {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf7 : HasInfiniteCriticalRatioAtZero N f) {m : ℝ} (hm : 0 < m) :
    minEnergy N f m < 0 := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmass, _, _, htend_top, hdir, hrpow⟩ :=
    exists_normalizedPyramid_bounds hN hm
  let G : ℝ := C₁ / C₂ + 1
  have hG_pos : 0 < G := by positivity
  obtain ⟨δ, hδ, hG_pot⟩ := hf7.exists_mul_rpow_le_potential G
  obtain ⟨k, hk_top, hk1⟩ :=
    ((htend_top.eventually (Iio_mem_nhds hδ)).and (eventually_ge_atTop 1)).exists
  let u_k : LatticeH1 N := LatticeH1.normalizedPyramid N m k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hinv_pos : (0 : ℝ) < ((k : ℝ) ^ 2)⁻¹ := by positivity
  have hexp_pos : (0 : ℝ) < 2 + (4 : ℝ) / (N : ℝ) := by positivity
  have hfin := LatticeH1.finite_support_normalizedPyramid N m k
  have hsum_rpow : Summable fun x : Fin N → ℤ ↦ |u_k x| ^ (2 + (4 : ℝ) / (N : ℝ)) := by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ ?_
    have h0 : u_k x = 0 := by
      by_contra hne
      exact hx (hfin.mem_toFinset.mpr hne)
    simp [h0, Real.zero_rpow hexp_pos.ne']
  have hpt_lt : ∀ x : Fin N → ℤ, |u_k x| < δ := fun x ↦ by
    let v_top := lp.linearMapOfLE ℝ (fun _ : Fin N → ℤ ↦ ℝ) le_top (latticeH1EquivLp2 N u_k)
    have hle : |u_k x| ≤ ‖v_top‖ := by
      simpa [v_top, Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) v_top x
    exact hle.trans_lt hk_top
  have hpot_ge : G * (C₂ * ((k : ℝ) ^ 2)⁻¹) ≤ ∑' x : Fin N → ℤ, potential f (u_k x) := by
    calc
      G * (C₂ * ((k : ℝ) ^ 2)⁻¹)
          ≤ G * ∑' x : Fin N → ℤ, |u_k x| ^ (2 + (4 : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (hrpow k hk1) hG_pos.le
      _ = ∑' x : Fin N → ℤ, G * |u_k x| ^ (2 + (4 : ℝ) / (N : ℝ)) := tsum_mul_left.symm
      _ ≤ ∑' x : Fin N → ℤ, potential f (u_k x) :=
          (hsum_rpow.mul_left G).tsum_le_tsum (fun x ↦ hG_pot (u_k x) (hpt_lt x))
            (hf1.summable_potential_comp hf_cont u_k)
  have hGC₂ : G * C₂ = C₁ + C₂ := by
    dsimp [G]
    field_simp [hC₂.ne']
  have hcoef_neg : C₁ / 2 - G * C₂ < 0 := by linarith
  have hI_lt : energyFunctional N f u_k < 0 := by
    calc
      energyFunctional N f u_k
          = (1 / 2 : ℝ) * dirichletEnergy u_k - ∑' x : Fin N → ℤ, potential f (u_k x) :=
            energyFunctional_def N f u_k
      _ ≤ (1 / 2 : ℝ) * (C₁ * ((k : ℝ) ^ 2)⁻¹) - G * (C₂ * ((k : ℝ) ^ 2)⁻¹) :=
          sub_le_sub (mul_le_mul_of_nonneg_left (hdir k hk1) (by positivity)) hpot_ge
      _ = (C₁ / 2 - G * C₂) * ((k : ℝ) ^ 2)⁻¹ := by ring
      _ < 0 := mul_neg_of_neg_of_pos hcoef_neg hinv_pos
  have hu_sphere : u_k ∈ massSphere N m := mem_massSphere_iff.mpr (hmass k hk1)
  have hEm_le : minEnergy N f m ≤ energyFunctional N f u_k := by
    rw [minEnergy_def]
    exact csInf_le (bddBelow_massSphere hf_cont hf1 m) ⟨u_k, hu_sphere, rfl⟩
  exact hEm_le.trans_lt hI_lt

/-- **Sub-Threshold Non-Achievement under Strict Radial Monotonicity**: if $f$ is continuous and
satisfies `IsZeroTangent` and `IsRayStrictlyIncreasing`, and $0 < m < m_1$ satisfy
$E_m = 0 \le E_{m_1}$, then $E_m$ is not achieved by any $u \in S_m$. -/
theorem not_exists_minimizer_of_rayStrictlyIncreasing {N : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf1 : IsZeroTangent f) (hf6 : IsRayStrictlyIncreasing f)
    {m m₁ : ℝ} (hm : 0 < m) (hmm₁ : m < m₁)
    (hEm : minEnergy N f m = 0) (hEm₁ : 0 ≤ minEnergy N f m₁) :
    ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m := by
  rintro ⟨u, hu, hu_eq⟩
  have hu_ne : u ≠ 0 := ne_zero_of_mem_massSphere hm hu
  have hm₁_pos : 0 < m₁ := hm.trans hmm₁
  let θ : ℝ := Real.sqrt (m₁ / m)
  have hθ_gt1 : 1 < θ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hm).mpr hmm₁)
  have hθ_sphere : θ • u ∈ massSphere N m₁ := smul_mem_massSphere hm hm₁_pos.le hu
  have hEm₁_le : minEnergy N f m₁ ≤ energyFunctional N f (θ • u) := by
    rw [minEnergy_def]
    exact csInf_le (bddBelow_massSphere hf_cont hf1 m₁) ⟨θ • u, hθ_sphere, rfl⟩
  have hlt : energyFunctional N f (θ • u) < θ ^ 2 * energyFunctional N f u :=
    hf6.energyFunctional_smul_lt hf_cont hf1 hθ_gt1 hu_ne
  rw [hu_eq, hEm, mul_zero] at hlt
  linarith

private lemma dirichletEnergy_pos_of_ne_zero {N : ℕ} (hN : 1 ≤ N)
    {u : LatticeH1 N} (hu : u ≠ 0) :
    0 < dirichletEnergy u := by
  refine lt_of_le_of_ne (dirichletEnergy_nonneg u) fun hzero ↦ hu ?_
  have hsum := summable_gradNormSq u.memℓp
  have hpt_zero : ∀ x : Fin N → ℤ, gradNormSq u x = 0 := fun x ↦ by
    refine le_antisymm ?_ (gradNormSq_nonneg u x)
    calc
      gradNormSq u x = ∑ y ∈ ({x} : Finset (Fin N → ℤ)), gradNormSq u y := by simp
      _ ≤ dirichletEnergy u := by
          rw [dirichletEnergy_def]
          exact hsum.sum_le_tsum {x} fun _ _ ↦ gradNormSq_nonneg u _
      _ = 0 := hzero.symm
  have hadj_eq : ∀ z w : Fin N → ℤ,
      (SimpleGraph.integerLatticeGraph N).Adj z w → u z = u w := fun z w hadj ↦ by
    have hz := hpt_zero z
    rw [gradNormSq_eq] at hz
    have hsum0 : ∑ y ∈ latticeNeighbors N z, (u y - u z) ^ 2 = 0 := by linarith
    have hw0 : (u w - u z) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 w
        (mem_latticeNeighbors_iff.mpr hadj)
    linarith [sq_eq_zero_iff.mp hw0]
  have hwalk : ∀ {z w : Fin N → ℤ},
      (SimpleGraph.integerLatticeGraph N).Walk z w → u z = u w := by
    intro z w p
    induction p with
    | nil => rfl
    | @cons a b c hadj p ih => exact (hadj_eq a b hadj).trans ih
  have hconst : ⇑u = fun _ : Fin N → ℤ ↦ u 0 := funext fun x ↦ by
    rcases SimpleGraph.connected_integerLatticeGraph N 0 x with ⟨p⟩
    exact (hwalk p).symm
  have hu0 : u 0 = 0 := by
    by_contra hne
    have hmem : Memℓp (fun _ : Fin N → ℤ ↦ u 0) 2 := hconst ▸ u.memℓp
    exact not_memℓp_const_of_ne_zero hN (by norm_num) hne hmem
  exact LatticeH1.ext fun x ↦ by rw [hconst]; exact hu0

private lemma abs_max_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]
    linarith
  · simp [max_eq_left ha, max_eq_left hb]

/-- **Sub-Threshold Non-Achievement under Strict Union Monotonicity (`1 ≤ N`)**: if $N \ge 1$, $f$
is continuous and satisfies `IsZeroTangent` and `IsUnionStrictlyIncreasing`, $0 < m < m_1$,
$E_m = 0$, and $0 \le E_\mu$ for all $\mu \in (0, m_1]$, then $E_m$ is not achieved by any
$u \in S_m$. -/
theorem not_exists_minimizer_of_unionStrictlyIncreasing {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf1 : IsZeroTangent f)
    (hf6 : IsUnionStrictlyIncreasing f) {m m₁ : ℝ} (hm : 0 < m) (hmm₁ : m < m₁)
    (hnonneg : ∀ μ : ℝ, 0 < μ → μ ≤ m₁ → 0 ≤ minEnergy N f μ)
    (hEm : minEnergy N f m = 0) :
    ¬ ∃ u ∈ massSphere N m, energyFunctional N f u = minEnergy N f m := by
  rintro ⟨u, hu, hu_eq⟩
  have hu_energy0 : energyFunctional N f u = 0 := hu_eq.trans hEm
  have hu_ne : u ≠ 0 := ne_zero_of_mem_massSphere hm hu
  have hex_pos : ∃ x₀ : Fin N → ℤ, 0 < u x₀ := by
    by_contra! hall_le
    have hpot_nonpos : (∑' x : Fin N → ℤ, potential f (u x)) ≤ 0 := by
      refine tsum_nonpos fun x ↦ ?_
      rcases (hall_le x).eq_or_lt with hx0 | hx_neg
      · simp [hx0]
      · exact (hf6.potential_neg_of_lt_zero hf1 hx_neg).le
    have hdir_pos : 0 < dirichletEnergy u := dirichletEnergy_pos_of_ne_zero hN hu_ne
    rw [energyFunctional_def] at hu_energy0
    linarith
  obtain ⟨x₀, hx₀_pos⟩ := hex_pos
  have hmax_sq_le : ∀ x : Fin N → ℤ, (max (u x) 0) ^ 2 ≤ (u x) ^ 2 := fun x ↦ by
    rcases le_total (u x) 0 with hx | hx
    · rw [max_eq_right hx, zero_pow two_ne_zero]
      exact sq_nonneg (u x)
    · rw [max_eq_left hx]
  have hpos_mem : Memℓp (fun x : Fin N → ℤ ↦ max (u x) 0) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact .of_nonneg_of_le (fun _ ↦ sq_nonneg _) hmax_sq_le (summable_sq_latticeH1 u)
  let u_pos : LatticeH1 N := ⟨⟨fun x ↦ max (u x) 0, hpos_mem⟩⟩
  have hu_pos_apply : ∀ x : Fin N → ℤ, u_pos x = max (u x) 0 := fun _ ↦ rfl
  have hu_pos_nonneg : ∀ x : Fin N → ℤ, 0 ≤ u_pos x := fun x ↦ le_max_right (u x) 0
  have hu_pos_x₀ : 0 < u_pos x₀ := by
    rw [hu_pos_apply, max_eq_left hx₀_pos.le]
    exact hx₀_pos
  have hu_pos_ne : u_pos ≠ 0 := fun h0 ↦ by
    have : u_pos x₀ = 0 := by rw [h0]; rfl
    linarith
  set m_pos : ℝ := ‖latticeH1EquivLp2 N u_pos‖ ^ 2
  have hm_pos_pos : 0 < m_pos := by
    have hlp_ne : latticeH1EquivLp2 N u_pos ≠ 0 :=
      (map_ne_zero_iff (latticeH1EquivLp2 N) (latticeH1EquivLp2 N).injective).mpr hu_pos_ne
    exact sq_pos_of_pos (norm_pos_iff.mpr hlp_ne)
  have hm_pos_le : m_pos ≤ m := by
    rw [show m_pos = ∑' x : Fin N → ℤ, (u_pos x) ^ 2 from
          (LatticeH1.tsum_sq_eq_norm_toLp_sq u_pos).symm,
        ← mem_massSphere_iff_tsum_sq.mp hu]
    exact (summable_sq_latticeH1 u_pos).tsum_le_tsum hmax_sq_le (summable_sq_latticeH1 u)
  have hm_pos_lt_m₁ : m_pos < m₁ := hm_pos_le.trans_lt hmm₁
  have hdir_pos_le : dirichletEnergy u_pos ≤ dirichletEnergy u := by
    rw [dirichletEnergy_def, dirichletEnergy_def]
    refine (summable_gradNormSq u_pos.memℓp).tsum_le_tsum (fun x ↦ ?_)
      (summable_gradNormSq u.memℓp)
    rw [gradNormSq_eq, gradNormSq_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by positivity)
    exact sq_le_sq.mpr (abs_max_sub_max_zero_le (u y) (u x))
  have hpot_pos_ge : (∑' x : Fin N → ℤ, potential f (u x)) ≤
      ∑' x : Fin N → ℤ, potential f (u_pos x) := by
    refine (hf1.summable_potential_comp hf_cont u).tsum_le_tsum (fun x ↦ ?_)
      (hf1.summable_potential_comp hf_cont u_pos)
    rw [hu_pos_apply]
    rcases lt_or_ge (u x) 0 with hx_neg | hx_nn
    · rw [max_eq_right hx_neg.le, potential_zero]
      exact (hf6.potential_neg_of_lt_zero hf1 hx_neg).le
    · rw [max_eq_left hx_nn]
  have hI_pos_le : energyFunctional N f u_pos ≤ 0 := by
    have hle : energyFunctional N f u_pos ≤ energyFunctional N f u := by
      rw [energyFunctional_def, energyFunctional_def]
      linarith
    linarith
  have hI_pos_ge : 0 ≤ energyFunctional N f u_pos := by
    calc
      0 ≤ minEnergy N f m_pos := hnonneg m_pos hm_pos_pos hm_pos_lt_m₁.le
      _ ≤ energyFunctional N f u_pos := by
          rw [minEnergy_def]
          exact csInf_le (bddBelow_massSphere hf_cont hf1 m_pos)
            ⟨u_pos, mem_massSphere_iff.mpr rfl, rfl⟩
  have hI_pos_eq : energyFunctional N f u_pos = 0 := le_antisymm hI_pos_le hI_pos_ge
  let α : ℝ := Real.sqrt (m₁ / m_pos)
  have hα_gt1 : 1 < α := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hm_pos_pos).mpr hm_pos_lt_m₁)
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  have hm₁_pos : 0 < m₁ := hm.trans hmm₁
  have hα_sphere : α • u_pos ∈ massSphere N m₁ :=
    smul_mem_massSphere hm_pos_pos hm₁_pos.le (mem_massSphere_iff.mpr rfl)
  have hmul_le_all : ∀ x : Fin N → ℤ,
      α ^ 2 * potential f (u_pos x) ≤ potential f ((α • u_pos) x) := fun x ↦ by
    rw [LatticeH1.smul_apply]
    exact hf6.isUnionNonDecreasing.mul_sq_le_potential_mul_of_nonneg hα_gt1.le (hu_pos_nonneg x)
  have hmul_lt_x₀ : α ^ 2 * potential f (u_pos x₀) < potential f ((α • u_pos) x₀) := by
    rw [LatticeH1.smul_apply]
    have hprod_pos : 0 < α * u_pos x₀ := mul_pos hα_pos hu_pos_x₀
    have hratio_lt := isUnionStrictlyIncreasing_iff.mp hf6
      (Or.inr hu_pos_x₀) (Or.inr hprod_pos) (lt_mul_of_one_lt_left hu_pos_x₀ hα_gt1)
    have hsq_pos : 0 < (α * u_pos x₀) ^ 2 := sq_pos_of_pos hprod_pos
    calc
      α ^ 2 * potential f (u_pos x₀)
          = potential f (u_pos x₀) / (u_pos x₀) ^ 2 * (α * u_pos x₀) ^ 2 := by
            field_simp [hu_pos_x₀.ne']
      _ < potential f (α * u_pos x₀) := (lt_div_iff₀ hsq_pos).mp hratio_lt
  have htsum_lt : α ^ 2 * (∑' x : Fin N → ℤ, potential f (u_pos x)) <
      ∑' x : Fin N → ℤ, potential f ((α • u_pos) x) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_lt_tsum (i := x₀) hmul_le_all hmul_lt_x₀
      ((hf1.summable_potential_comp hf_cont u_pos).mul_left (α ^ 2))
      (hf1.summable_potential_comp hf_cont (α • u_pos))
  have hI_α_lt : energyFunctional N f (α • u_pos) < 0 := by
    calc
      energyFunctional N f (α • u_pos)
          = (1 / 2 : ℝ) * (α ^ 2 * dirichletEnergy ⇑u_pos) -
              ∑' x : Fin N → ℤ, potential f ((α • u_pos) x) := by
            rw [energyFunctional_def, LatticeH1.coe_smul, dirichletEnergy_smul]
      _ < (1 / 2 : ℝ) * (α ^ 2 * dirichletEnergy ⇑u_pos) -
            α ^ 2 * ∑' x : Fin N → ℤ, potential f (u_pos x) :=
          sub_lt_sub_left htsum_lt _
      _ = α ^ 2 * energyFunctional N f u_pos := by rw [energyFunctional_def]; ring
      _ = 0 := by rw [hI_pos_eq, mul_zero]
  have hI_α_ge : 0 ≤ energyFunctional N f (α • u_pos) := by
    calc
      0 ≤ minEnergy N f m₁ := hnonneg m₁ hm₁_pos le_rfl
      _ ≤ energyFunctional N f (α • u_pos) := by
          rw [minEnergy_def]
          exact csInf_le (bddBelow_massSphere hf_cont hf1 m₁) ⟨α • u_pos, hα_sphere, rfl⟩
  linarith

end ThresholdEstimatesAndNonAchievement

end Papers.arxiv_2507_01591
