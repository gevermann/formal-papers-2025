module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import PaperLib.NumberTheory.DiophantineApproximation.ContinuedFractionLimit
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Data.EReal.Operations

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions of Diophantine Exponents and Lattice Minima (`arXiv:2507.03554v1`)

This module formalizes the foundational definitions and geometric carriers from Oleg N. German,
*On the weak uniform Diophantine exponent of a real number* (`arXiv:2507.03554v1`, original Russian
title: *О слабой равномерной диофантовой экспоненте вещественного числа*):

- **Definition 1** (`\label{def:belpha_one_number}`, `weak_exp_real_number.tex:L169-171`):
  the regular Diophantine exponent $\omega(\theta)$ (`regularDiophantineExponent`) and the uniform
  Diophantine exponent $\hat\omega(\theta)$ (`uniformDiophantineExponent`) of
  $\theta \in \mathbb{R}$.
- **Definition 2** (`\label{def:weak_uniform_real_number_exponent}`,
  `weak_exp_real_number.tex:L191-199`): the weak uniform Diophantine exponent
  $\hat{\hat\omega}(\theta)$ (`weakUniformDiophantineExponent`) of $\theta \in \mathbb{R}$.
- **Definitions 3–5**:
  the coordinate geometric-mean functional $\Pi(\mathbf{z})$ (`geomMeanAbs`), the axis-aligned
  parallelepiped $\mathcal{P}(\boldsymbol\lambda)$ (`coordParallelepiped`), and the regular,
  strong uniform, and weak uniform Diophantine exponents $\omega(\Lambda)$, $\hat\omega(\Lambda)$,
  and $\hat{\hat\omega}(\Lambda)$ of a lattice $\Lambda \subset \mathbb{R}^d$.
- **Section 4 planar lattices**:
  the planar lattices $A_{\theta,\eta}\mathbb{Z}^2$ (`pairLattice`) and
  $\Lambda_\theta = A_\theta\mathbb{Z}^2$ (`thetaLattice`), together with invariance of
  $\Lambda_\theta$ under $90^\circ$ rotation (`rot90_mem_thetaLattice_iff`, unnumbered Remark at
  `weak_exp_real_number.tex:L381-383`).
- **Definitions 6–7** (`weak_exp_real_number.tex:L439-447`):
  relative minima (`IsRelativeMinimum`), hyperbolic minima (`IsHyperbolicMinimum`), hyperbolic
  regions $\mathcal{H}(\mathbf{z})$ (`hyperbolicRegion`), 1-indexed sequences of successive
  hyperbolic minima (`IsSuccessiveHyperbolicMinimaSeq`), and convergent vectors
  $\mathbf{v}_k = (q_k\theta - p_k, q_k + p_k\theta)$ (`convergentLatticeVec`).
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

open Filter Topology

/-! ### Section 1 & Section 2: Diophantine exponents of a real number -/

/-- Predicate that the Dirichlet system (1) has a nonzero
integer solution $(x, y) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$ at scale $t$ and exponent $\gamma$:
$|x| \le t$ and $|\theta x - y| \le t^{-\gamma}$. -/
def HasDirichletApproxAt (θ : ℝ) (γ t : ℝ) : Prop :=
  ∃ p : ℤ × ℤ, p ≠ 0 ∧ |(p.1 : ℝ)| ≤ t ∧ |θ * (p.1 : ℝ) - (p.2 : ℝ)| ≤ t ^ (-γ)

/-- **Definition 1 (regular part)** (`\label{def:belpha_one_number}`,
`weak_exp_real_number.tex:L169-171`): the regular Diophantine exponent $\omega(\theta) \in
\overline{\mathbb{R}}$ of $\theta \in \mathbb{R}$, defined as the supremum of $\gamma \in
\mathbb{R}$ for which arbitrarily large $t$ admit a nonzero integer solution $(x, y) \in
\mathbb{Z}^2$ to $|x| \le t$ and $|\theta x - y| \le t^{-\gamma}$. -/
noncomputable def regularDiophantineExponent (θ : ℝ) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ | ∃ᶠ t : ℝ in atTop, HasDirichletApproxAt θ γ t })

theorem regularDiophantineExponent_def (θ : ℝ) :
    regularDiophantineExponent θ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) ''
        { γ : ℝ | ∃ᶠ t : ℝ in atTop, HasDirichletApproxAt θ γ t }) :=
  rfl

/-- **Definition 1 (uniform part)** (`\label{def:belpha_one_number}`,
`weak_exp_real_number.tex:L169-171`): the uniform Diophantine exponent $\hat\omega(\theta) \in
\overline{\mathbb{R}}$ of $\theta \in \mathbb{R}$, defined as the supremum of $\gamma \in
\mathbb{R}$ such that every sufficiently large $t$ admits a nonzero integer solution $(x, y) \in
\mathbb{Z}^2$ to $|x| \le t$ and $|\theta x - y| \le t^{-\gamma}$. -/
noncomputable def uniformDiophantineExponent (θ : ℝ) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ | ∀ᶠ t : ℝ in atTop, HasDirichletApproxAt θ γ t })

/-- Predicate from **Definition 2** that at scale
$t$ and exponent $\gamma$, there exist integers $p, q \in \mathbb{Z}$ with $1 \le q \le t$ and
$q |q\theta - p| \le t^{1-\gamma}$. -/
def HasWeakUniformRealApproxAt (θ : ℝ) (γ t : ℝ) : Prop :=
  ∃ p q : ℤ,
    (1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t ∧ (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)| ≤ t ^ (1 - γ)

/-- **Definition 2** (`\label{def:weak_uniform_real_number_exponent}`,
`weak_exp_real_number.tex:L191-199`): the weak uniform Diophantine exponent
$\hat{\hat\omega}(\theta) \in \overline{\mathbb{R}}$ of $\theta \in \mathbb{R}$, defined as the
supremum of $\gamma \in \mathbb{R}$ such that for every sufficiently large $t$, there exist
integers $p, q \in \mathbb{Z}$ satisfying $1 \le q \le t$ and $q |q\theta - p| \le t^{1-\gamma}$. -/
noncomputable def weakUniformDiophantineExponent (θ : ℝ) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) ''
    { γ : ℝ | ∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt θ γ t })

theorem weakUniformDiophantineExponent_def (θ : ℝ) :
    weakUniformDiophantineExponent θ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) ''
        { γ : ℝ | ∀ᶠ t : ℝ in atTop, HasWeakUniformRealApproxAt θ γ t }) :=
  rfl

/-! ### Section 3: Geometric mean functional, coordinate boxes, and lattice exponents -/

/-- Coordinate geometric-mean functional $\Pi(\mathbf{z}) = \prod_{i=1}^d |z_i|^{1/d}$ on
$\mathbb{R}^d$ (`weak_exp_real_number.tex:L221`). -/
noncomputable def geomMeanAbs {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, |z i| ^ (1 / (d : ℝ))

/-- Axis-aligned coordinate parallelepiped
$\mathcal{P}(\boldsymbol\lambda) = \{\mathbf{z} \in \mathbb{R}^d \mid \forall i,\, |z_i| \le
\lambda_i\}$ (`\label{eq:prallelepipeds_lattice_exp}`, `weak_exp_real_number.tex:L225`). -/
def coordParallelepiped {d : ℕ} (lam : Fin d → ℝ) : Set (Fin d → ℝ) :=
  { z | ∀ i : Fin d, |z i| ≤ lam i }

@[simp]
theorem mem_coordParallelepiped_iff {d : ℕ} {lam z : Fin d → ℝ} :
    z ∈ coordParallelepiped lam ↔ ∀ i : Fin d, |z i| ≤ lam i :=
  Iff.rfl

theorem zero_mem_coordParallelepiped {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (0 : Fin d → ℝ) ∈ coordParallelepiped lam := by
  intro i
  simpa using hlam i

theorem neg_mem_coordParallelepiped_iff {d : ℕ} {lam z : Fin d → ℝ} :
    -z ∈ coordParallelepiped lam ↔ z ∈ coordParallelepiped lam := by
  simp [coordParallelepiped]

theorem geomMeanAbs_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ geomMeanAbs z :=
  Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) _

@[simp]
theorem geomMeanAbs_neg {d : ℕ} (z : Fin d → ℝ) : geomMeanAbs (-z) = geomMeanAbs z := by
  simp [geomMeanAbs]

theorem geomMeanAbs_abs {d : ℕ} (z : Fin d → ℝ) :
    geomMeanAbs (fun i ↦ |z i|) = geomMeanAbs z := by
  simp [geomMeanAbs]

@[simp]
theorem geomMeanAbs_zero {d : ℕ} [NeZero d] : geomMeanAbs (0 : Fin d → ℝ) = 0 := by
  unfold geomMeanAbs
  rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin d))]
  simp only [Pi.zero_apply, abs_zero, one_div]
  exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)))

theorem geomMeanAbs_eq_rpow_prod {d : ℕ} (z : Fin d → ℝ) :
    geomMeanAbs z = (∏ i : Fin d, |z i|) ^ (1 / (d : ℝ)) := by
  unfold geomMeanAbs
  have haux : ∀ s : Finset (Fin d),
      ∏ i ∈ s, |z i| ^ (1 / (d : ℝ)) = (∏ i ∈ s, |z i|) ^ (1 / (d : ℝ)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, ih,
        Real.mul_rpow (abs_nonneg (z a)) (Finset.prod_nonneg fun i _ ↦ abs_nonneg (z i))]
  exact haux Finset.univ

theorem geomMeanAbs_pow_eq_prod {d : ℕ} [NeZero d] (z : Fin d → ℝ) :
    geomMeanAbs z ^ d = ∏ i : Fin d, |z i| := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [geomMeanAbs_eq_rpow_prod, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ abs_nonneg (z i)),
    one_div_mul_cancel hd_pos.ne', Real.rpow_one]

theorem geomMeanAbs_sq_two (z : Fin 2 → ℝ) :
    geomMeanAbs z ^ 2 = |z 0| * |z 1| := by
  simpa [Fin.prod_univ_two] using geomMeanAbs_pow_eq_prod (d := 2) z

theorem geomMeanAbs_pos_iff {d : ℕ} [NeZero d] {z : Fin d → ℝ} :
    0 < geomMeanAbs z ↔ ∀ i : Fin d, z i ≠ 0 := by
  have hd_pos : 0 < d := NeZero.pos d
  constructor
  · intro hpos i hzi
    have hprod : 0 < ∏ j : Fin d, |z j| := by
      rw [← geomMeanAbs_pow_eq_prod]
      exact pow_pos hpos d
    have hzero : (∏ j : Fin d, |z j|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzi])
    linarith
  · intro hnz
    unfold geomMeanAbs
    exact Finset.prod_pos fun i _ ↦
      Real.rpow_pos_of_pos (abs_pos.mpr (hnz i)) _

theorem geomMeanAbs_mono {d : ℕ} {w z : Fin d → ℝ} (h : ∀ i, |w i| ≤ |z i|) :
    geomMeanAbs w ≤ geomMeanAbs z := by
  rw [geomMeanAbs_eq_rpow_prod, geomMeanAbs_eq_rpow_prod]
  refine Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ abs_nonneg (w i)) ?_ (by positivity)
  have haux : ∀ s : Finset (Fin d), ∏ i ∈ s, |w i| ≤ ∏ i ∈ s, |z i| := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (h a) ih (Finset.prod_nonneg fun i _ ↦ abs_nonneg (w i)) (abs_nonneg (z a))
  exact haux Finset.univ

theorem geomMeanAbs_smul {d : ℕ} [NeZero d] (c : ℝ) (z : Fin d → ℝ) :
    geomMeanAbs (c • z) = |c| * geomMeanAbs z := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [geomMeanAbs_eq_rpow_prod, geomMeanAbs_eq_rpow_prod]
  have hprod : (∏ i : Fin d, |(c • z) i|) = |c| ^ d * ∏ i : Fin d, |z i| := by
    simp [Pi.smul_apply, abs_mul, Finset.prod_mul_distrib]
  rw [hprod, Real.mul_rpow (pow_nonneg (abs_nonneg c) d)
    (Finset.prod_nonneg fun i _ ↦ abs_nonneg (z i)),
    ← Real.rpow_natCast |c| d, ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hd_ne,
    Real.rpow_one]

/-- Identification of the canonical sup-norm `‖z‖` on `Fin d → ℝ` (`d ≥ 1`) with
$|\mathbf{z}| = \max_{1 \le i \le d} |z_i|$ (`weak_exp_real_number.tex:L219`). -/
theorem norm_eq_sup'_abs {d : ℕ} [NeZero d] (z : Fin d → ℝ) :
    ‖z‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |z i|) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg]
    · intro i
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun j : Fin d ↦ |z j|) (Finset.mem_univ i)
    · exact le_trans (abs_nonneg (z 0))
        (Finset.le_sup' (fun j : Fin d ↦ |z j|) (Finset.mem_univ 0))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm z i

theorem norm_fin_two (z : Fin 2 → ℝ) : ‖z‖ = max |z 0| |z 1| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg (z 0)) (le_max_left _ _))).mpr ?_
    intro i
    fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
  · exact max_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1)

/-- **Definition 3** (`\label{def:regular_lattice_exponents}`,
`weak_exp_real_number.tex:L228-236`): the (regular) Diophantine exponent $\omega(\Lambda) \in
\overline{\mathbb{R}}$ of a full-rank lattice $\Lambda \subset \mathbb{R}^d$, defined as the
supremum of $\gamma \in \mathbb{R}$ for which arbitrarily large $t$ and some positive tuple
$\boldsymbol\lambda \in \mathbb{R}_+^d$ with $|\boldsymbol\lambda| \le t$ and
$\Pi(\boldsymbol\lambda) \le t^{-\gamma}$ admit a nonzero point $\mathbf{z} \in \Lambda \cap
\mathcal{P}(\boldsymbol\lambda)$. -/
noncomputable def regularLatticeExponent {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
    ∃ᶠ t : ℝ in atTop, ∃ lam : Fin d → ℝ,
      (∀ i, 0 < lam i) ∧ ‖lam‖ ≤ t ∧ geomMeanAbs lam ≤ t ^ (-γ) ∧
      ∃ z ∈ Λ, z ≠ 0 ∧ z ∈ coordParallelepiped lam })

theorem regularLatticeExponent_def {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) :
    regularLatticeExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∃ᶠ t : ℝ in atTop, ∃ lam : Fin d → ℝ,
          (∀ i, 0 < lam i) ∧ ‖lam‖ ≤ t ∧ geomMeanAbs lam ≤ t ^ (-γ) ∧
          ∃ z ∈ Λ, z ≠ 0 ∧ z ∈ coordParallelepiped lam }) :=
  rfl

/-- **Definition 4** (`\label{def:strong_uniform_lattice_exponents}`,
`weak_exp_real_number.tex:L240-248`): the strong uniform Diophantine exponent
$\hat\omega(\Lambda) \in \overline{\mathbb{R}}$ of a full-rank lattice $\Lambda \subset
\mathbb{R}^d$, defined as the supremum of $\gamma \in \mathbb{R}$ such that for every sufficiently
large $t$ and every $\boldsymbol\lambda \in \mathbb{R}_+^d$ satisfying $|\boldsymbol\lambda| = t$
and $\Pi(\boldsymbol\lambda) = t^{-\gamma}$, the parallelepiped $\mathcal{P}(\boldsymbol\lambda)$
contains a nonzero point of $\Lambda$. -/
noncomputable def strongUniformLatticeExponent {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
    ∀ᶠ t : ℝ in atTop, ∀ lam : Fin d → ℝ,
      (∀ i, 0 < lam i) → ‖lam‖ = t → geomMeanAbs lam = t ^ (-γ) →
      ∃ z ∈ Λ, z ≠ 0 ∧ z ∈ coordParallelepiped lam })

/-- **Definition 5** (`\label{def:weak_uniform_lattice_exponents}`,
`weak_exp_real_number.tex:L250-258`): the weak uniform Diophantine exponent
$\hat{\hat\omega}(\Lambda) \in \overline{\mathbb{R}}$ of a full-rank lattice $\Lambda \subset
\mathbb{R}^d$, defined as the supremum of $\gamma \in \mathbb{R}$ such that for every sufficiently
large $t$, there exists $\boldsymbol\lambda \in \mathbb{R}_+^d$ satisfying
$|\boldsymbol\lambda| \le t$ and $\Pi(\boldsymbol\lambda) \le t^{-\gamma}$ whose parallelepiped
$\mathcal{P}(\boldsymbol\lambda)$ contains a nonzero point of $\Lambda$. -/
noncomputable def weakUniformLatticeExponent {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
    ∀ᶠ t : ℝ in atTop, ∃ lam : Fin d → ℝ,
      (∀ i, 0 < lam i) ∧ ‖lam‖ ≤ t ∧ geomMeanAbs lam ≤ t ^ (-γ) ∧
      ∃ z ∈ Λ, z ≠ 0 ∧ z ∈ coordParallelepiped lam })

theorem weakUniformLatticeExponent_def {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) :
    weakUniformLatticeExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∀ᶠ t : ℝ in atTop, ∃ lam : Fin d → ℝ,
          (∀ i, 0 < lam i) ∧ ‖lam‖ ≤ t ∧ geomMeanAbs lam ≤ t ^ (-γ) ∧
          ∃ z ∈ Λ, z ≠ 0 ∧ z ∈ coordParallelepiped lam }) :=
  rfl

/-! ### Section 4: Standard integer lattice, planar matrices, and $\Lambda_\theta$ -/

/-- The standard full-rank integer lattice $\mathbb{Z}^d \subset \mathbb{R}^d$, defined as the
$\mathbb{Z}$-span of the standard coordinate basis of $\mathbb{R}^d$. -/
noncomputable def stdIntLattice (d : ℕ) : Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

theorem mem_stdIntLattice_iff {d : ℕ} {z : Fin d → ℝ} :
    z ∈ stdIntLattice d ↔ ∀ i : Fin d, ∃ m : ℤ, (m : ℝ) = z i := by
  rw [stdIntLattice, (Pi.basisFun ℝ (Fin d)).mem_span_iff_repr_mem ℤ z]
  simp [eq_comm]

theorem intCast_mem_stdIntLattice {d : ℕ} (u : Fin d → ℤ) :
    (fun i ↦ (u i : ℝ)) ∈ stdIntLattice d :=
  mem_stdIntLattice_iff.mpr fun i ↦ ⟨u i, rfl⟩

theorem discreteTopology_stdIntLattice (d : ℕ) : DiscreteTopology (stdIntLattice d) := by
  unfold stdIntLattice
  infer_instance

theorem isZLattice_stdIntLattice (d : ℕ) :
    let _ : DiscreteTopology (stdIntLattice d) := discreteTopology_stdIntLattice d
    IsZLattice ℝ (stdIntLattice d) := by
  let _ : DiscreteTopology (stdIntLattice d) := discreteTopology_stdIntLattice d
  exact ⟨by unfold stdIntLattice; exact ZSpan.span_top _⟩

/-- Image lattice $A\mathbb{Z}^d \subset \mathbb{R}^d$ under a $d \times d$ real matrix $A$. -/
noncomputable def matrixIntLattice {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℤ (Fin d → ℝ) :=
  Submodule.map (A.mulVecLin.restrictScalars ℤ) (stdIntLattice d)

theorem mem_matrixIntLattice_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {z : Fin d → ℝ} :
    z ∈ matrixIntLattice A ↔ ∃ u : Fin d → ℤ, A.mulVec (fun i ↦ (u i : ℝ)) = z := by
  rw [matrixIntLattice, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_stdIntLattice_iff] at hv
    choose u hu using hv
    refine ⟨u, ?_⟩
    have hv_eq : (fun i ↦ (u i : ℝ)) = v := funext hu
    simp [hv_eq]
  · rintro ⟨u, rfl⟩
    exact ⟨fun i ↦ (u i : ℝ), intCast_mem_stdIntLattice u, rfl⟩

/-- When $\det A \ne 0$, $A\mathbb{Z}^d$ equals the $\mathbb{Z}$-span of the columns of $A$ as an
$\mathbb{R}$-basis of $\mathbb{R}^d$. -/
theorem matrixIntLattice_eq_zspan_basis {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hdet : IsUnit A.det) :
    matrixIntLattice A =
      Submodule.span ℤ
        (Set.range ((Pi.basisFun ℝ (Fin d)).map
          (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin d)) A hdet))) := by
  have hmul : (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin d)) A hdet).toLinearMap = A.mulVecLin := by
    ext x j
    simp [Matrix.toLinearEquiv, Matrix.toLin_eq_toLin']
  have hmap := ZSpan.map (Pi.basisFun ℝ (Fin d))
    (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin d)) A hdet)
  simpa [matrixIntLattice, stdIntLattice, LinearEquiv.restrictScalars, ← hmul] using hmap

theorem discreteTopology_matrixIntLattice {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hdet : IsUnit A.det) : DiscreteTopology (matrixIntLattice A) := by
  rw [matrixIntLattice_eq_zspan_basis A hdet]
  infer_instance

theorem isZLattice_matrixIntLattice {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hdet : IsUnit A.det) :
    let _ : DiscreteTopology (matrixIntLattice A) := discreteTopology_matrixIntLattice A hdet
    IsZLattice ℝ (matrixIntLattice A) := by
  let _ : DiscreteTopology (matrixIntLattice A) := discreteTopology_matrixIntLattice A hdet
  exact ⟨by rw [matrixIntLattice_eq_zspan_basis A hdet]; exact ZSpan.span_top _⟩

/-- The $2 \times 2$ matrix $A_{\theta,\eta} = \begin{pmatrix} \theta & -1 \\ 1 & \eta
\end{pmatrix}$ from Section 4.2 (`weak_exp_real_number.tex:L328-333`). -/
def pairLatticeMatrix (θ η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![θ, -1; 1, η]

/-- The planar lattice $A_{\theta,\eta}\mathbb{Z}^2 = \{(\theta x - y, x + \eta y) \mid
(x, y) \in \mathbb{Z}^2\}$ from Section 4.2 (`weak_exp_real_number.tex:L336-338`). -/
noncomputable def pairLattice (θ η : ℝ) : Submodule ℤ (Fin 2 → ℝ) :=
  matrixIntLattice (pairLatticeMatrix θ η)

/-- The $2 \times 2$ matrix $A_\theta = \begin{pmatrix} \theta & -1 \\ 1 & \theta \end{pmatrix}$
from Equations (6) and (10). -/
def thetaMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pairLatticeMatrix θ θ

/-- The planar lattice $\Lambda_\theta = A_\theta\mathbb{Z}^2 = \{(\theta x - y, x + \theta y) \mid
(x, y) \in \mathbb{Z}^2\}$ (`\label{eq:La_theta}`, `weak_exp_real_number.tex:L367-373`). -/
noncomputable def thetaLattice (θ : ℝ) : Submodule ℤ (Fin 2 → ℝ) :=
  pairLattice θ θ

theorem thetaLattice_def (θ : ℝ) : thetaLattice θ = pairLattice θ θ :=
  rfl

@[simp]
theorem det_pairLatticeMatrix (θ η : ℝ) : (pairLatticeMatrix θ η).det = θ * η + 1 := by
  simp [pairLatticeMatrix, Matrix.det_fin_two]

@[simp]
theorem det_thetaMatrix (θ : ℝ) : (thetaMatrix θ).det = θ ^ 2 + 1 := by
  rw [thetaMatrix, det_pairLatticeMatrix, sq]

theorem det_thetaMatrix_pos (θ : ℝ) : 0 < (thetaMatrix θ).det := by
  rw [det_thetaMatrix]
  positivity

/-- Mapping $(x, y) \in \mathbb{Z}^2$ to $(\theta x - y, x + \eta y) \in \mathbb{R}^2$. -/
def pairLatticeVec (θ η : ℝ) (x y : ℤ) : Fin 2 → ℝ :=
  ![θ * (x : ℝ) - (y : ℝ), (x : ℝ) + η * (y : ℝ)]

/-- Mapping $(x, y) \in \mathbb{Z}^2$ to $(\theta x - y, x + \theta y) \in \Lambda_\theta$. -/
def thetaLatticeVec (θ : ℝ) (x y : ℤ) : Fin 2 → ℝ :=
  pairLatticeVec θ θ x y

@[simp]
theorem pairLatticeVec_zero_apply (θ η : ℝ) (x y : ℤ) :
    pairLatticeVec θ η x y 0 = θ * (x : ℝ) - (y : ℝ) :=
  rfl

@[simp]
theorem pairLatticeVec_one_apply (θ η : ℝ) (x y : ℤ) :
    pairLatticeVec θ η x y 1 = (x : ℝ) + η * (y : ℝ) :=
  rfl

@[simp]
theorem thetaLatticeVec_zero_apply (θ : ℝ) (x y : ℤ) :
    thetaLatticeVec θ x y 0 = θ * (x : ℝ) - (y : ℝ) :=
  rfl

@[simp]
theorem thetaLatticeVec_one_apply (θ : ℝ) (x y : ℤ) :
    thetaLatticeVec θ x y 1 = (x : ℝ) + θ * (y : ℝ) :=
  rfl

theorem mem_pairLattice_iff {θ η : ℝ} {z : Fin 2 → ℝ} :
    z ∈ pairLattice θ η ↔ ∃ x y : ℤ, pairLatticeVec θ η x y = z := by
  rw [pairLattice, mem_matrixIntLattice_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u 0, u 1, ?_⟩
    ext i
    fin_cases i <;>
      simp [pairLatticeMatrix, pairLatticeVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · rintro ⟨x, y, rfl⟩
    refine ⟨![x, y], ?_⟩
    ext i
    fin_cases i <;>
      simp [pairLatticeMatrix, pairLatticeVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

theorem pairLatticeVec_mem (θ η : ℝ) (x y : ℤ) :
    pairLatticeVec θ η x y ∈ pairLattice θ η :=
  mem_pairLattice_iff.mpr ⟨x, y, rfl⟩

theorem mem_thetaLattice_iff {θ : ℝ} {z : Fin 2 → ℝ} :
    z ∈ thetaLattice θ ↔ ∃ x y : ℤ, thetaLatticeVec θ x y = z :=
  mem_pairLattice_iff

theorem thetaLatticeVec_mem (θ : ℝ) (x y : ℤ) :
    thetaLatticeVec θ x y ∈ thetaLattice θ :=
  pairLatticeVec_mem θ θ x y

theorem thetaLatticeVec_eq_zero_iff (θ : ℝ) (x y : ℤ) :
    thetaLatticeVec θ x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hz
    have h0 : θ * (x : ℝ) - (y : ℝ) = 0 := by simpa using congr_fun hz 0
    have h1 : (x : ℝ) + θ * (y : ℝ) = 0 := by simpa using congr_fun hz 1
    have hsq : ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) * (θ ^ 2 + 1) = 0 := by
      calc ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) * (θ ^ 2 + 1)
          = (θ * (x : ℝ) - (y : ℝ)) ^ 2 + ((x : ℝ) + θ * (y : ℝ)) ^ 2 := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hxy : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 = 0 :=
      (mul_eq_zero.mp hsq).resolve_right (by positivity)
    have hx0 : (x : ℝ) = 0 := by nlinarith [sq_nonneg (x : ℝ), sq_nonneg (y : ℝ)]
    have hy0 : (y : ℝ) = 0 := by nlinarith [sq_nonneg (x : ℝ), sq_nonneg (y : ℝ)]
    exact ⟨Int.cast_eq_zero.mp hx0, Int.cast_eq_zero.mp hy0⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> simp [thetaLatticeVec, pairLatticeVec]

/-- Counterclockwise $90^\circ$ rotation $R(z_1, z_2) = (-z_2, z_1)$ on $\mathbb{R}^2$. -/
def rot90 (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-z 1, z 0]

@[simp]
theorem rot90_zero_apply (z : Fin 2 → ℝ) : rot90 z 0 = -z 1 :=
  rfl

@[simp]
theorem rot90_one_apply (z : Fin 2 → ℝ) : rot90 z 1 = z 0 :=
  rfl

@[simp]
theorem rot90_rot90 (z : Fin 2 → ℝ) : rot90 (rot90 z) = -z := by
  ext i
  fin_cases i <;> simp [rot90]

@[simp]
theorem rot90_neg (z : Fin 2 → ℝ) : rot90 (-z) = -rot90 z := by
  ext i
  fin_cases i <;> simp [rot90]

@[simp]
theorem rot90_eq_zero_iff {z : Fin 2 → ℝ} : rot90 z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    ext i
    fin_cases i
    · simpa using h1
    · simp only [rot90_zero_apply, Pi.zero_apply, neg_eq_zero] at h0
      exact h0
  · rintro rfl
    ext i
    fin_cases i <;> simp [rot90]

@[simp]
theorem norm_rot90 (z : Fin 2 → ℝ) : ‖rot90 z‖ = ‖z‖ := by
  rw [norm_fin_two, norm_fin_two]
  simp [max_comm]

@[simp]
theorem geomMeanAbs_rot90 (z : Fin 2 → ℝ) : geomMeanAbs (rot90 z) = geomMeanAbs z := by
  have hsq : geomMeanAbs (rot90 z) ^ 2 = geomMeanAbs z ^ 2 := by
    rw [geomMeanAbs_sq_two, geomMeanAbs_sq_two]
    simp [mul_comm]
  nlinarith [geomMeanAbs_nonneg (rot90 z), geomMeanAbs_nonneg z]

theorem rot90_thetaLatticeVec (θ : ℝ) (x y : ℤ) :
    rot90 (thetaLatticeVec θ x y) = thetaLatticeVec θ (-y) x := by
  ext i
  fin_cases i <;> simp [rot90, thetaLatticeVec, pairLatticeVec] <;> ring

/-- **Remark** (`weak_exp_real_number.tex:L381-383`): the lattice $\Lambda_\theta$ is invariant
under $90^\circ$ rotation around the origin. -/
@[simp]
theorem rot90_mem_thetaLattice_iff {θ : ℝ} {z : Fin 2 → ℝ} :
    rot90 z ∈ thetaLattice θ ↔ z ∈ thetaLattice θ := by
  constructor
  · intro h
    have hrot : rot90 (rot90 z) ∈ thetaLattice θ := by
      rcases mem_thetaLattice_iff.mp h with ⟨x, y, hxy⟩
      rw [← hxy, rot90_thetaLatticeVec]
      exact thetaLatticeVec_mem θ (-y) x
    rw [rot90_rot90] at hrot
    exact (thetaLattice θ).neg_mem_iff.mp hrot
  · intro h
    rcases mem_thetaLattice_iff.mp h with ⟨x, y, rfl⟩
    rw [rot90_thetaLatticeVec]
    exact thetaLatticeVec_mem θ (-y) x

theorem discreteTopology_thetaLattice (θ : ℝ) : DiscreteTopology (thetaLattice θ) :=
  discreteTopology_matrixIntLattice (thetaMatrix θ)
    (isUnit_iff_ne_zero.mpr (det_thetaMatrix_pos θ).ne')

theorem isZLattice_thetaLattice (θ : ℝ) :
    let _ : DiscreteTopology (thetaLattice θ) := discreteTopology_thetaLattice θ
    IsZLattice ℝ (thetaLattice θ) :=
  isZLattice_matrixIntLattice (thetaMatrix θ)
    (isUnit_iff_ne_zero.mpr (det_thetaMatrix_pos θ).ne')

/-! ### Section 5: Relative minima, hyperbolic minima, and convergent vectors -/

/-- **Definition 6** (`weak_exp_real_number.tex:L439-447`, `Definition 6`): a point
$\mathbf{z} = (z_1, \ldots, z_d) \in \Lambda$ is a *relative minimum* of $\Lambda$ if $\mathbf{z}
\in \Lambda$ and there exists no nonzero point $\mathbf{w} = (w_1, \ldots, w_d) \in \Lambda$ such
that $|w_i| \le |z_i|$ for all $i = 1, \ldots, d$ and $\sum_{i=1}^d |w_i| < \sum_{i=1}^d |z_i|$. -/
def IsRelativeMinimum {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (z : Fin d → ℝ) : Prop :=
  z ∈ Λ ∧ ¬∃ w ∈ Λ, w ≠ 0 ∧ (∀ i : Fin d, |w i| ≤ |z i|) ∧ ∑ i : Fin d, |w i| < ∑ i : Fin d, |z i|

/-- **Definition 7** (`\label{def:hyperbolic_minimum}`, `weak_exp_real_number.tex:L451-459`): a
point $\mathbf{z} \in \Lambda$ is a *hyperbolic minimum* of $\Lambda$ if $\mathbf{z} \in \Lambda$
and there exists no nonzero point $\mathbf{w} \in \Lambda$ such that $|\mathbf{w}| \le |\mathbf{z}|$
and $\Pi(\mathbf{w}) < \Pi(\mathbf{z})$. -/
def IsHyperbolicMinimum {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (z : Fin d → ℝ) : Prop :=
  z ∈ Λ ∧ ¬∃ w ∈ Λ, w ≠ 0 ∧ ‖w‖ ≤ ‖z‖ ∧ geomMeanAbs w < geomMeanAbs z

/-- Hyperbolic region $\mathcal{H}(\mathbf{z}) = \{\mathbf{w} \in \mathbb{R}^d \mid |\mathbf{w}| \le
|\mathbf{z}|,\ \Pi(\mathbf{w}) < \Pi(\mathbf{z})\}$ (`weak_exp_real_number.tex:L463`). -/
def hyperbolicRegion {d : ℕ} (z : Fin d → ℝ) : Set (Fin d → ℝ) :=
  { w | ‖w‖ ≤ ‖z‖ ∧ geomMeanAbs w < geomMeanAbs z }

/-- Extended hyperbolic region $\hat{\mathcal{H}}(\mathbf{z}_k) = \{\mathbf{w} \in \mathbb{R}^d
\mid |\mathbf{w}| < |\mathbf{z}_{k+1}|,\ \Pi(\mathbf{w}) < \Pi(\mathbf{z}_k)\}$
(`weak_exp_real_number.tex:L481`). -/
def succHyperbolicRegion {d : ℕ} (zk zk1 : Fin d → ℝ) : Set (Fin d → ℝ) :=
  { w | ‖w‖ < ‖zk1‖ ∧ geomMeanAbs w < geomMeanAbs zk }

@[simp]
theorem mem_succHyperbolicRegion_iff {d : ℕ} {zk zk1 w : Fin d → ℝ} :
    w ∈ succHyperbolicRegion zk zk1 ↔ ‖w‖ < ‖zk1‖ ∧ geomMeanAbs w < geomMeanAbs zk :=
  Iff.rfl

/-- Characterization (`weak_exp_real_number.tex:L465`): a point $\mathbf{z} \in \Lambda$ with
$\Pi(\mathbf{z}) > 0$ is a hyperbolic minimum of $\Lambda$ if and only if
$\mathcal{H}(\mathbf{z}) \cap \Lambda = \{\mathbf{0}\}$. -/
theorem isHyperbolicMinimum_iff_hyperbolicRegion_inter_eq_zero {d : ℕ} [NeZero d]
    {Λ : Submodule ℤ (Fin d → ℝ)} {z : Fin d → ℝ} (hz : z ∈ Λ) (hpos : 0 < geomMeanAbs z) :
    IsHyperbolicMinimum Λ z ↔ hyperbolicRegion z ∩ (Λ : Set (Fin d → ℝ)) = {0} := by
  constructor
  · intro h
    ext w
    simp only [Set.mem_inter_iff, hyperbolicRegion, Set.mem_ofPred, SetLike.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hn, hp⟩, hwΛ⟩
      by_contra hw0
      exact h.2 ⟨w, hwΛ, hw0, hn, hp⟩
    · rintro rfl
      exact ⟨⟨by simp, by simpa using hpos⟩, Λ.zero_mem⟩
  · intro h
    refine ⟨hz, ?_⟩
    rintro ⟨w, hwΛ, hw0, hn, hp⟩
    have hw_mem : w ∈ hyperbolicRegion z ∩ (Λ : Set (Fin d → ℝ)) := ⟨⟨hn, hp⟩, hwΛ⟩
    rw [h, Set.mem_singleton_iff] at hw_mem
    exact hw0 hw_mem

/-- Section 5.1 (`weak_exp_real_number.tex:L479-482`): predicate that a 1-indexed sequence
$(\mathbf{z}_k)_{k \ge 1}$ (`z : ℕ → Fin d → ℝ`) is a sequence of successive hyperbolic minima of
$\Lambda$, ordered strictly by $|\mathbf{z}_k| < |\mathbf{z}_{k+1}|$, starting at the minimal
nonzero sup-norm on $\Lambda$, and satisfying $\hat{\mathcal{H}}(\mathbf{z}_k) \cap \Lambda =
\{\mathbf{0}\}$ for every $k \ge 1$. -/
def IsSuccessiveHyperbolicMinimaSeq {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    (z : ℕ → Fin d → ℝ) : Prop :=
  (∀ k ≥ 1, z k ≠ 0 ∧ IsHyperbolicMinimum Λ (z k)) ∧
  (∀ k ≥ 1, ‖z k‖ < ‖z (k + 1)‖) ∧
  (∀ w ∈ Λ, w ≠ 0 → ‖z 1‖ ≤ ‖w‖) ∧
  (∀ k ≥ 1, succHyperbolicRegion (z k) (z (k + 1)) ∩ (Λ : Set (Fin d → ℝ)) = {0})

/-- Convergent lattice vector $\mathbf{v}_k = (q_k\theta - p_k, q_k + p_k\theta) \in \Lambda_\theta$
associated to the $k$-th convergent $p_k / q_k$ of $\theta \in \mathbb{R}$ ($k \ge 0$,
`weak_exp_real_number.tex:L625, L736`). -/
noncomputable def convergentLatticeVec (θ : ℝ) (k : ℕ) : Fin 2 → ℝ :=
  thetaLatticeVec θ ((θ.convergent k).den : ℤ) (θ.convergent k).num

theorem convergentLatticeVec_def (θ : ℝ) (k : ℕ) :
    convergentLatticeVec θ k =
      thetaLatticeVec θ ((θ.convergent k).den : ℤ) (θ.convergent k).num :=
  rfl

theorem convergentLatticeVec_mem (θ : ℝ) (k : ℕ) :
    convergentLatticeVec θ k ∈ thetaLattice θ :=
  thetaLatticeVec_mem θ _ _

@[simp]
theorem convergentLatticeVec_zero_apply (θ : ℝ) (k : ℕ) :
    convergentLatticeVec θ k 0 = ((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ) := by
  simp [convergentLatticeVec, mul_comm]

@[simp]
theorem convergentLatticeVec_one_apply (θ : ℝ) (k : ℕ) :
    convergentLatticeVec θ k 1 = ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ := by
  simp [convergentLatticeVec, mul_comm]

theorem convergentLatticeVec_ne_zero (θ : ℝ) (k : ℕ) :
    convergentLatticeVec θ k ≠ 0 := by
  intro h
  have hden := (thetaLatticeVec_eq_zero_iff θ ((θ.convergent k).den : ℤ) (θ.convergent k).num).mp h
  exact (θ.convergent k).den_nz (Int.ofNat_eq_zero.mp hden.1)

end Papers.arxiv_2507_03554
