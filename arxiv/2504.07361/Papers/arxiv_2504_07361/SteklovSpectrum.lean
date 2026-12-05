module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2504_07361.HarmonicExtension

/-!
# Discrete Steklov Operator, Steklov Spectrum, and Rayleigh Quotient Principle

This module formalizes the discrete Steklov (Dirichlet-to-Neumann) operator $\Lambda$ and its
spectral theory on connected finite weighted graphs with boundary $W = (G, B, m, w)$:

1. **The discrete Steklov operator $\Lambda : \mathbb{R}^B \toₗ[\mathbb{R}] \mathbb{R}^B$**:
   defined by $\Lambda(f) = (\partial u_f / \partial n)|_B$, where $u_f \in A^0(G)$ is the unique
   Dirichlet harmonic extension of $f \in \mathbb{R}^B$. Using the discrete Green's identity, we
   prove $\langle \Lambda f, g \rangle_B = \langle d u_f, d u_g \rangle$, self-adjointness and
   nonnegativity of $\Lambda$, and $\ker \Lambda = \mathbb{R} \cdot \mathbf{1}$.
2. **Ascending Steklov eigenvalues and orthonormal eigenbasis**:
   re-indexing the finite-dimensional spectral theorem in nondecreasing order yields
   `steklovEigenvalueFin` ($0 = \sigma_1 < \sigma_2 \le \cdots \le \sigma_{|B|}$) and the
   orthonormal eigenbasis `steklovEigenbasis`, together with the 1-indexed extended sequence
   `steklovEigenvalue : ℕ → ℝ≥0∞` satisfying $\sigma_i = +\infty$ for $i > |B|$.
3. **Rayleigh quotient variational principle for $\sigma_2$**:
   orthogonality to $\mathbf{1} \in \mathbb{R}^B$ characterizes vanishing of the first eigenbasis
   coordinate, yielding the Rayleigh quotient lower bound, existence of a unit-norm eigenfunction
   for $\sigma_2$, and the `IsLeast` variational characterization
   $\sigma_2 = \min_{0 \neq f \perp \mathbf{1}}
   \langle d u_f, d u_f \rangle / \langle f, f \rangle_B$.

## Main declarations

- `WeightedBoundaryGraph.steklovOp`,
  `WeightedBoundaryGraph.inner_steklovOp_eq_inner_differential`,
  `WeightedBoundaryGraph.isSymmetric_steklovOp`,
  `WeightedBoundaryGraph.steklovOp_eq_zero_iff`.
- `WeightedBoundaryGraph.steklovEigenvalueFin`,
  `WeightedBoundaryGraph.steklovEigenbasis`,
  `WeightedBoundaryGraph.steklovEigenvalue`,
  `WeightedBoundaryGraph.steklovEigenvalueFin_zero`,
  `WeightedBoundaryGraph.steklovEigenvalueFin_pos_of_pos`,
  `WeightedBoundaryGraph.steklovEigenvalueFin_one_pos`.
- `WeightedBoundaryGraph.steklovEigenvalueFin_one_le_rayleigh`,
  `WeightedBoundaryGraph.exists_norm_one_eigenfunction_secondSteklov`,
  `WeightedBoundaryGraph.isLeast_rayleigh_secondSteklov`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`, Section 2,
lines 242–257): Steklov operator $\Lambda(f) = \partial u_f / \partial n$, Dirichlet identity
$\langle \Lambda f, g \rangle_B = \langle d u_f, d u_g \rangle$, self-adjointness, ascending
eigenvalues $0 = \sigma_1 < \sigma_2 \le \cdots \le \sigma_{|B|}$, convention $\sigma_i = +\infty$
for $i > |B|$, and variational Rayleigh quotient for $\sigma_2$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace
attribute [local instance] Classical.propDecidable

namespace Papers.arxiv_2504_07361

open SimpleGraph

namespace WeightedBoundaryGraph

/-! ### 1. The Discrete Steklov Operator -/

section SteklovOperatorFinite

variable {V : Type*} [Finite V]

/-- The discrete Steklov (Dirichlet-to-Neumann) operator
$\Lambda : \mathbb{R}^B \toₗ[\mathbb{R}] \mathbb{R}^B$ on a connected finite weighted graph with
boundary, sending $f \in \mathbb{R}^B$ to the boundary restriction of the outward normal derivative
$\partial u_f / \partial n$ of its harmonic extension $u_f$. -/
noncomputable def steklovOp (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected) :
    W.BoundarySpace →ₗ[ℝ] W.BoundarySpace where
  toFun f :=
    let _ : Fintype V := Fintype.ofFinite V
    W.restrictBoundary (W.normalDeriv (W.harmonicExtension hconn f))
  map_add' f g := by
    let _ : Fintype V := Fintype.ofFinite V
    ext x
    simp only [restrictBoundary_apply, map_add, W.normalDeriv_eq_neg_laplacian,
      ZeroForms.add_apply, BoundarySpace.add_apply]
    ring
  map_smul' c f := by
    let _ : Fintype V := Fintype.ofFinite V
    ext x
    simp only [restrictBoundary_apply, map_smul, W.normalDeriv_eq_neg_laplacian,
      ZeroForms.smul_apply, RingHom.id_apply, BoundarySpace.smul_apply]
    ring

lemma steklovOp_def (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (f : W.BoundarySpace) :
    W.steklovOp hconn f =
      (let _ : Fintype V := Fintype.ofFinite V;
        W.restrictBoundary (W.normalDeriv (W.harmonicExtension hconn f))) := rfl

/-- Pointwise identity $(\Lambda f)(x) = -(\Delta u_f)(x)$ at every boundary vertex $x \in B$. -/
theorem steklovOp_apply_eq_neg_laplacian (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (f : W.BoundarySpace) (x : W.boundary) :
    W.steklovOp hconn f x = -W.laplacian (W.harmonicExtension hconn f) x.1 := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [steklovOp_def, restrictBoundary_apply, W.normalDeriv_eq_neg_laplacian]

end SteklovOperatorFinite

section SteklovOperatorFintype

variable {V : Type*} [Fintype V]

/-- At each boundary vertex $x \in B$, $(\Lambda f)(x)$ equals the outward normal derivative
$\frac{\partial u_f}{\partial n}(x)$ of the harmonic extension $u_f$ of $f$. -/
theorem steklovOp_apply (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (f : W.BoundarySpace) (x : W.boundary) :
    W.steklovOp hconn f x = W.normalDeriv (W.harmonicExtension hconn f) x.1 := by
  rw [W.steklovOp_apply_eq_neg_laplacian hconn f x, W.normalDeriv_eq_neg_laplacian]

end SteklovOperatorFintype

section SteklovProperties

variable {V : Type*} [Finite V]

/-- **Steklov Green identity**: for all $f, g \in \mathbb{R}^B$,
$\langle \Lambda f, g \rangle_B = \langle d u_f, d u_g \rangle$. -/
theorem inner_steklovOp_eq_inner_differential (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (f g : W.BoundarySpace) :
    ⟪W.steklovOp hconn f, g⟫_ℝ =
      ⟪W.differential (W.harmonicExtension hconn f),
        W.differential (W.harmonicExtension hconn g)⟫_ℝ := by
  let _ : Fintype V := Fintype.ofFinite V
  have hgreen := W.green_formula (W.harmonicExtension hconn f) (W.harmonicExtension hconn g)
  have hint : W.setInner W.interior (W.laplacian (W.harmonicExtension hconn f))
      (W.harmonicExtension hconn g) = 0 := by
    rw [setInner_def]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hx
    · rw [W.laplacian_harmonicExtension_of_mem_interior hconn f hx, zero_mul, zero_mul]
    · rfl
  have hbdry : ⟪W.steklovOp hconn f, g⟫_ℝ =
      W.setInner W.boundary (W.normalDeriv (W.harmonicExtension hconn f))
        (W.harmonicExtension hconn g) :=
    W.inner_boundarySpace_eq_setInner_of_eq
      (fun x ↦ (W.steklovOp_apply hconn f x).symm)
      (fun x ↦ W.harmonicExtension_apply_boundary hconn g x)
  linarith

/-- The discrete Steklov operator $\Lambda$ is symmetric (self-adjoint) on $\mathbb{R}^B$. -/
theorem isSymmetric_steklovOp (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected) :
    (W.steklovOp hconn).IsSymmetric := by
  intro f g
  change ⟪W.steklovOp hconn f, g⟫_ℝ = ⟪f, W.steklovOp hconn g⟫_ℝ
  rw [W.inner_steklovOp_eq_inner_differential, real_inner_comm (W.steklovOp hconn g) f,
    W.inner_steklovOp_eq_inner_differential, real_inner_comm]

/-- Nonnegativity $\langle \Lambda f, f \rangle_B \ge 0$ of the discrete Steklov operator. -/
theorem inner_steklovOp_self_nonneg (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (f : W.BoundarySpace) : 0 ≤ ⟪W.steklovOp hconn f, f⟫_ℝ := by
  rw [W.inner_steklovOp_eq_inner_differential]; exact real_inner_self_nonneg

/-- On a connected finite weighted graph with boundary, $\langle \Lambda f, f \rangle_B = 0$ if and
only if $f$ is constant on $B$. -/
theorem inner_steklovOp_self_eq_zero_iff (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (f : W.BoundarySpace) :
    ⟪W.steklovOp hconn f, f⟫_ℝ = 0 ↔ ∃ c : ℝ, f = W.constBoundary c := by
  rw [W.inner_steklovOp_eq_inner_differential, inner_self_eq_zero,
    W.differential_eq_zero_iff_const_of_connected hconn]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · ext x; rw [← W.harmonicExtension_apply_boundary hconn f x, hc x.1, constBoundary_apply]
  · subst hc
    by_cases hB : W.boundary.Nonempty
    · exact ⟨c, W.harmonicExtension_constBoundary hconn hB c⟩
    · have hzero : W.constBoundary c = 0 := by ext x; exact False.elim (hB ⟨x.1, x.2⟩)
      rw [hzero, map_zero]; exact ⟨0, fun _ ↦ rfl⟩

/-- Constant boundary functions lie in the kernel of the Steklov operator $\Lambda$. -/
theorem steklovOp_constBoundary (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (c : ℝ) : W.steklovOp hconn (W.constBoundary c) = 0 := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_zero_left, W.inner_steklovOp_eq_inner_differential]
  have hd : W.differential (W.harmonicExtension hconn (W.constBoundary c)) = 0 := by
    rw [← @inner_self_eq_zero ℝ, ← W.inner_steklovOp_eq_inner_differential]
    exact (W.inner_steklovOp_self_eq_zero_iff hconn (W.constBoundary c)).mpr ⟨c, rfl⟩
  rw [hd, inner_zero_left]

/-- On a connected finite weighted graph with boundary, $\Lambda f = 0$ if and only if $f$ is a
constant function on $B$. -/
theorem steklovOp_eq_zero_iff (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (f : W.BoundarySpace) :
    W.steklovOp hconn f = 0 ↔ ∃ c : ℝ, f = W.constBoundary c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ W.steklovOp_constBoundary hconn c⟩
  exact (W.inner_steklovOp_self_eq_zero_iff hconn f).mp (by rw [h0, inner_zero_left])

/-! ### 2. Steklov Eigenvalues and Extended Spectrum -/

/-- The Steklov eigenvalues of $(G, B, m, w)$ indexed by `Fin W.boundary.ncard` in nondecreasing
order $0 = \sigma_1 < \sigma_2 \le \cdots \le \sigma_{|B|}$, obtained by reversing the decreasing
spectral enumeration of `W.steklovOp hconn`. -/
noncomputable def steklovEigenvalueFin (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (i : Fin W.boundary.ncard) : ℝ :=
  (W.isSymmetric_steklovOp hconn).eigenvalues W.finrank_boundarySpace i.rev

lemma steklovEigenvalueFin_def (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (i : Fin W.boundary.ncard) :
    W.steklovEigenvalueFin hconn i =
      (W.isSymmetric_steklovOp hconn).eigenvalues W.finrank_boundarySpace i.rev := rfl

/-- Orthonormal basis of $\mathbb{R}^B$ consisting of Steklov eigenfunctions ordered consistently
with `W.steklovEigenvalueFin hconn`. -/
noncomputable def steklovEigenbasis (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected) :
    OrthonormalBasis (Fin W.boundary.ncard) ℝ W.BoundarySpace :=
  ((W.isSymmetric_steklovOp hconn).eigenvectorBasis W.finrank_boundarySpace).reindex Fin.revPerm

lemma steklovEigenbasis_def (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected) :
    W.steklovEigenbasis hconn =
      ((W.isSymmetric_steklovOp hconn).eigenvectorBasis W.finrank_boundarySpace).reindex
        Fin.revPerm := rfl

/-- Each basis vector `W.steklovEigenbasis hconn i` is an eigenfunction of `W.steklovOp hconn` with
eigenvalue `W.steklovEigenvalueFin hconn i`. -/
@[simp, grind =]
theorem steklovOp_steklovEigenbasis (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (i : Fin W.boundary.ncard) :
    W.steklovOp hconn (W.steklovEigenbasis hconn i) =
      W.steklovEigenvalueFin hconn i • W.steklovEigenbasis hconn i := by
  rw [steklovEigenbasis_def, OrthonormalBasis.reindex_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, (W.isSymmetric_steklovOp hconn).apply_eigenvectorBasis,
    steklovEigenvalueFin_def]
  rfl

/-- Diagonal action of `W.steklovOp hconn` in coordinates with respect to `W.steklovEigenbasis`. -/
theorem steklovEigenbasis_repr_steklovOp (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (f : W.BoundarySpace) (i : Fin W.boundary.ncard) :
    (W.steklovEigenbasis hconn).repr (W.steklovOp hconn f) i =
      W.steklovEigenvalueFin hconn i * (W.steklovEigenbasis hconn).repr f i := by
  rw [(W.steklovEigenbasis hconn).repr_apply_apply,
    ← (W.isSymmetric_steklovOp hconn) (W.steklovEigenbasis hconn i) f,
    W.steklovOp_steklovEigenbasis, real_inner_smul_left,
    ← (W.steklovEigenbasis hconn).repr_apply_apply]

/-- `W.steklovEigenvalueFin hconn` enumerates the Steklov eigenvalues in nondecreasing order. -/
theorem steklovEigenvalueFin_mono (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected) :
    Monotone (W.steklovEigenvalueFin hconn) := fun _ _ hij ↦
  (W.isSymmetric_steklovOp hconn).eigenvalues_antitone W.finrank_boundarySpace
    (Fin.rev_le_rev.mpr hij)

/-- All Steklov eigenvalues are nonnegative. -/
theorem steklovEigenvalueFin_nonneg (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (i : Fin W.boundary.ncard) :
    0 ≤ W.steklovEigenvalueFin hconn i := by
  let e := W.steklovEigenbasis hconn i
  have hnorm : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (W.steklovEigenbasis hconn).orthonormal.1 i, one_pow]
  have hnn := W.inner_steklovOp_self_nonneg hconn e
  rw [W.steklovOp_steklovEigenbasis, real_inner_smul_left, hnorm, mul_one] at hnn
  exact hnn

/-- On a connected finite weighted graph with nonempty boundary, the smallest Steklov eigenvalue is
$\sigma_1 = 0$. -/
theorem steklovEigenvalueFin_zero (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (hB : 0 < W.boundary.ncard) :
    W.steklovEigenvalueFin hconn ⟨0, hB⟩ = 0 := by
  refine le_antisymm ?_ (W.steklovEigenvalueFin_nonneg hconn ⟨0, hB⟩)
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero hB.ne'
  have hc_ne : W.constBoundary 1 ≠ 0 := fun h0 ↦ by
    have h1 : W.constBoundary 1 ⟨x₀, hx₀⟩ = (0 : W.BoundarySpace) ⟨x₀, hx₀⟩ :=
      DFunLike.congr_fun h0 ⟨x₀, hx₀⟩
    norm_num at h1
  have heig : Module.End.HasEigenvalue (W.steklovOp hconn) 0 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simp [W.steklovOp_constBoundary hconn 1]), hc_ne⟩
  obtain ⟨j, hj⟩ :=
    (W.isSymmetric_steklovOp hconn).exists_eigenvalues_eq W.finrank_boundarySpace heig
  have hj' : W.steklovEigenvalueFin hconn j.rev = 0 := by
    rw [steklovEigenvalueFin_def, Fin.rev_rev]
    simpa using hj
  rw [← hj']
  exact W.steklovEigenvalueFin_mono hconn (Fin.mk_le_of_le_val (Nat.zero_le _))

private lemma exists_ne_zero_steklovEigenbasis_zero_eq_smul (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 0 < W.boundary.ncard) :
    ∃ c₀ : ℝ, c₀ ≠ 0 ∧ W.steklovEigenbasis hconn ⟨0, hB⟩ = c₀ • W.constBoundary 1 := by
  have hker : W.steklovOp hconn (W.steklovEigenbasis hconn ⟨0, hB⟩) = 0 := by
    rw [W.steklovOp_steklovEigenbasis, W.steklovEigenvalueFin_zero hconn hB, zero_smul]
  obtain ⟨c₀, hc₀⟩ := (W.steklovOp_eq_zero_iff hconn _).mp hker
  have hc₀_smul : W.constBoundary c₀ = c₀ • W.constBoundary 1 := by ext x; simp
  rw [hc₀_smul] at hc₀
  refine ⟨c₀, ?_, hc₀⟩
  rintro rfl
  rw [zero_smul] at hc₀
  have hnorm := (W.steklovEigenbasis hconn).orthonormal.1 ⟨0, hB⟩
  rw [hc₀, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- On a connected finite weighted graph, every Steklov eigenvalue of positive index $i > 0$ is
strictly positive. -/
theorem steklovEigenvalueFin_pos_of_pos (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    {i : Fin W.boundary.ncard} (hi : 0 < i.1) :
    0 < W.steklovEigenvalueFin hconn i := by
  refine lt_of_le_of_ne (W.steklovEigenvalueFin_nonneg hconn i) fun hzero ↦ ?_
  have hB : 0 < W.boundary.ncard := Nat.zero_lt_of_lt i.2
  obtain ⟨c₀, hc₀_ne, he₀⟩ := W.exists_ne_zero_steklovEigenbasis_zero_eq_smul hconn hB
  have hker_i : W.steklovOp hconn (W.steklovEigenbasis hconn i) = 0 := by
    rw [W.steklovOp_steklovEigenbasis, ← hzero, zero_smul]
  obtain ⟨c₁, he₁⟩ := (W.steklovOp_eq_zero_iff hconn _).mp hker_i
  have hc₁_smul : W.constBoundary c₁ = c₁ • W.constBoundary 1 := by ext x; simp
  rw [hc₁_smul] at he₁
  have hc₁_ne : c₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at he₁
    have hnorm := (W.steklovEigenbasis hconn).orthonormal.1 i
    rw [he₁, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hne : (⟨0, hB⟩ : Fin W.boundary.ncard) ≠ i := fun h ↦ hi.ne (congrArg Fin.val h)
  have horth : ⟪W.steklovEigenbasis hconn ⟨0, hB⟩, W.steklovEigenbasis hconn i⟫_ℝ = 0 :=
    (W.steklovEigenbasis hconn).orthonormal.2 hne
  rw [he₀, he₁, real_inner_smul_left, real_inner_smul_right] at horth
  have hinner_zero : ⟪W.constBoundary 1, W.constBoundary 1⟫_ℝ = 0 := by
    rcases mul_eq_zero.mp horth with h | h
    · exact absurd h hc₀_ne
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hc₁_ne
      · exact h'
  have hc1_zero : W.constBoundary 1 = 0 := inner_self_eq_zero.mp hinner_zero
  rw [hc1_zero, smul_zero] at he₀
  have hnorm := (W.steklovEigenbasis hconn).orthonormal.1 ⟨0, hB⟩
  rw [he₀, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- On a connected finite weighted graph with $|B| \ge 2$, the second Steklov eigenvalue satisfies
$\sigma_2 > 0$. -/
theorem steklovEigenvalueFin_one_pos (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (hB : 2 ≤ W.boundary.ncard) :
    0 < W.steklovEigenvalueFin hconn ⟨1, hB⟩ :=
  W.steklovEigenvalueFin_pos_of_pos hconn Nat.zero_lt_one

/-- 1-indexed extended Steklov eigenvalue sequence $\sigma_i \in [0, \infty]$ ($i \in \mathbb{N}$),
equal to `0` at `i = 0`, `ENNReal.ofReal (W.steklovEigenvalueFin hconn ⟨i - 1, _⟩)` for
$1 \le i \le |B|$, and `⊤` ($+\infty$) for $i > |B|$. -/
noncomputable def steklovEigenvalue (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (i : ℕ) : ℝ≥0∞ :=
  if h0 : i = 0 then 0
  else if hi : i ≤ W.boundary.ncard then
    ENNReal.ofReal (W.steklovEigenvalueFin hconn ⟨i - 1, by omega⟩)
  else ⊤

lemma steklovEigenvalue_def (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected) (i : ℕ) :
    W.steklovEigenvalue hconn i =
      if h0 : i = 0 then 0
      else if hi : i ≤ W.boundary.ncard then
        ENNReal.ofReal (W.steklovEigenvalueFin hconn ⟨i - 1, by omega⟩)
      else ⊤ := rfl

@[simp, grind =]
theorem steklovEigenvalue_zero (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected) :
    W.steklovEigenvalue hconn 0 = 0 := rfl

/-- For $1 \le i \le |B|$, `W.steklovEigenvalue hconn i` is the coercion of
`W.steklovEigenvalueFin hconn ⟨i - 1, _⟩` into `ℝ≥0∞`. -/
theorem steklovEigenvalue_of_le (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    {i : ℕ} (hi0 : 1 ≤ i) (hi : i ≤ W.boundary.ncard) :
    W.steklovEigenvalue hconn i =
      ENNReal.ofReal (W.steklovEigenvalueFin hconn ⟨i - 1, by omega⟩) := by
  have hne : i ≠ 0 := by omega
  simp only [steklovEigenvalue_def, hne, hi, ↓reduceDIte]

/-- For $i > |B|$, `W.steklovEigenvalue hconn i` equals `⊤` ($+\infty$). -/
theorem steklovEigenvalue_eq_top_of_gt (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    {i : ℕ} (hi : W.boundary.ncard < i) : W.steklovEigenvalue hconn i = ⊤ := by
  have hne : i ≠ 0 := by omega
  have hnot : ¬ i ≤ W.boundary.ncard := by omega
  simp only [steklovEigenvalue_def, hne, hnot, ↓reduceDIte]

/-- When $B$ is nonempty, $\sigma_1 = 0$. -/
theorem steklovEigenvalue_one (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (hB : W.boundary.Nonempty) : W.steklovEigenvalue hconn 1 = 0 := by
  have hpos : 0 < W.boundary.ncard := (Set.ncard_pos W.boundary.toFinite).mpr hB
  rw [W.steklovEigenvalue_of_le hconn le_rfl hpos, W.steklovEigenvalueFin_zero hconn hpos,
    ENNReal.ofReal_zero]

/-- When $|B| \ge 2$, $\sigma_2$ equals `ENNReal.ofReal (W.steklovEigenvalueFin hconn ⟨1, hB⟩)`. -/
theorem steklovEigenvalue_two_of_le (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (hB : 2 ≤ W.boundary.ncard) :
    W.steklovEigenvalue hconn 2 = ENNReal.ofReal (W.steklovEigenvalueFin hconn ⟨1, hB⟩) :=
  W.steklovEigenvalue_of_le hconn (by omega) hB

/-- The extended second Steklov eigenvalue $\sigma_2$ is finite ($\neq \top$) if and only if
$|B| \ge 2$. -/
theorem steklovEigenvalue_two_ne_top_iff (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) :
    W.steklovEigenvalue hconn 2 ≠ ⊤ ↔ 2 ≤ W.boundary.ncard :=
  ⟨fun hne ↦ by_contra fun _ ↦ hne (W.steklovEigenvalue_eq_top_of_gt hconn (by omega)),
    fun hB ↦ W.steklovEigenvalue_two_of_le hconn hB ▸ ENNReal.ofReal_ne_top⟩

/-- When $|B| \ge 2$, `(W.steklovEigenvalue hconn 2).toReal` recovers
`W.steklovEigenvalueFin hconn ⟨1, hB⟩`. -/
theorem toReal_steklovEigenvalue_two (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (hB : 2 ≤ W.boundary.ncard) :
    (W.steklovEigenvalue hconn 2).toReal = W.steklovEigenvalueFin hconn ⟨1, hB⟩ := by
  rw [W.steklovEigenvalue_two_of_le hconn hB,
    ENNReal.toReal_ofReal (W.steklovEigenvalueFin_nonneg hconn ⟨1, hB⟩)]

/-! ### 3. Variational Rayleigh Quotient and Normalized $\sigma_2$-Eigenfunction -/

/-- The first Steklov eigenbasis vector spans the 1-dimensional subspace
$\mathbb{R} \cdot \mathbf{1}$ of constant boundary functions. -/
theorem span_steklovEigenbasis_zero (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (hB : 0 < W.boundary.ncard) :
    Submodule.span ℝ {W.steklovEigenbasis hconn ⟨0, hB⟩} =
      Submodule.span ℝ {W.constBoundary 1} := by
  obtain ⟨c₀, hc₀_ne, he₀⟩ := W.exists_ne_zero_steklovEigenbasis_zero_eq_smul hconn hB
  refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rw [he₀]
    exact Submodule.smul_mem _ c₀ (Submodule.mem_span_singleton_self _)
  · have hinv : W.constBoundary 1 = c₀⁻¹ • W.steklovEigenbasis hconn ⟨0, hB⟩ := by
      rw [he₀, inv_smul_smul₀ hc₀_ne]
    rw [hinv]
    exact Submodule.smul_mem _ c₀⁻¹ (Submodule.mem_span_singleton_self _)

/-- A boundary function $f \in \mathbb{R}^B$ has zero coordinate along the first Steklov eigenbasis
vector if and only if $\langle f, \mathbf{1} \rangle_B = 0$. -/
theorem steklovEigenbasis_repr_zero_eq_zero_iff (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 0 < W.boundary.ncard) (f : W.BoundarySpace) :
    (W.steklovEigenbasis hconn).repr f ⟨0, hB⟩ = 0 ↔ ⟪f, W.constBoundary 1⟫_ℝ = 0 := by
  obtain ⟨c₀, hc₀_ne, he₀⟩ := W.exists_ne_zero_steklovEigenbasis_zero_eq_smul hconn hB
  rw [(W.steklovEigenbasis hconn).repr_apply_apply, he₀, real_inner_smul_left,
    real_inner_comm (W.constBoundary 1) f, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc₀_ne, Or.inr⟩

/-- Multiplicative Rayleigh inequality for $\sigma_2$: for every $f \in \mathbb{R}^B$ orthogonal to
$\mathbf{1}$, $\sigma_2 \langle f, f \rangle_B \le \langle d u_f, d u_f \rangle$. -/
theorem steklovEigenvalueFin_one_le_rayleigh_mul (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) {f : W.BoundarySpace}
    (hf_orth : ⟪f, W.constBoundary 1⟫_ℝ = 0) :
    W.steklovEigenvalueFin hconn ⟨1, hB⟩ * ⟪f, f⟫_ℝ ≤
      ⟪W.differential (W.harmonicExtension hconn f),
        W.differential (W.harmonicExtension hconn f)⟫_ℝ := by
  rw [← W.inner_steklovOp_eq_inner_differential]
  let b := W.steklovEigenbasis hconn
  have hB0 : 0 < W.boundary.ncard := by omega
  have hrepr0 : b.repr f ⟨0, hB0⟩ = 0 :=
    (W.steklovEigenbasis_repr_zero_eq_zero_iff hconn hB0 f).mpr hf_orth
  have hnorm_eq : ⟪f, f⟫_ℝ = ∑ i : Fin W.boundary.ncard, (b.repr f i) ^ 2 := by
    rw [← b.repr.inner_map_map f f, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hquad_eq : ⟪W.steklovOp hconn f, f⟫_ℝ =
      ∑ i : Fin W.boundary.ncard, W.steklovEigenvalueFin hconn i * (b.repr f i) ^ 2 := by
    rw [← b.repr.inner_map_map (W.steklovOp hconn f) f, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, W.steklovEigenbasis_repr_steklovOp]
    ring
  rw [hnorm_eq, hquad_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, hB0⟩ := Fin.ext hi0
    rw [hi_eq, hrepr0]
    ring_nf
    exact le_rfl
  · have hle : (⟨1, hB⟩ : Fin W.boundary.ncard) ≤ i := Fin.mk_le_of_le_val (by omega)
    exact mul_le_mul_of_nonneg_right (W.steklovEigenvalueFin_mono hconn hle) (sq_nonneg _)

/-- **Rayleigh quotient inequality for $\sigma_2$**: for every nonzero $f \in \mathbb{R}^B$
satisfying $\langle f, \mathbf{1} \rangle_B = 0$,
$\sigma_2 \le \langle d u_f, d u_f \rangle / \langle f, f \rangle_B$. -/
theorem steklovEigenvalueFin_one_le_rayleigh (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) {f : W.BoundarySpace}
    (hf : f ≠ 0) (hf_orth : ⟪f, W.constBoundary 1⟫_ℝ = 0) :
    W.steklovEigenvalueFin hconn ⟨1, hB⟩ ≤
      ⟪W.differential (W.harmonicExtension hconn f),
        W.differential (W.harmonicExtension hconn f)⟫_ℝ / ⟪f, f⟫_ℝ := by
  have hpos : 0 < ⟪f, f⟫_ℝ := real_inner_self_pos.mpr hf
  exact (le_div_iff₀ hpos).mpr (W.steklovEigenvalueFin_one_le_rayleigh_mul hconn hB hf_orth)

/-- When $|B| \ge 2$, there exists a Steklov eigenfunction $f \in \mathbb{R}^B$ for $\sigma_2$
satisfying $\langle f, \mathbf{1} \rangle_B = 0$, $\langle f, f \rangle_B = 1$, and
$\langle d u_f, d u_f \rangle = \sigma_2$. -/
theorem exists_norm_one_eigenfunction_secondSteklov (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    ∃ f : W.BoundarySpace,
      W.steklovOp hconn f = W.steklovEigenvalueFin hconn ⟨1, hB⟩ • f ∧
        ⟪f, W.constBoundary 1⟫_ℝ = 0 ∧
        ⟪f, f⟫_ℝ = 1 ∧
        ⟪W.differential (W.harmonicExtension hconn f),
          W.differential (W.harmonicExtension hconn f)⟫_ℝ =
            W.steklovEigenvalueFin hconn ⟨1, hB⟩ := by
  let f := W.steklovEigenbasis hconn ⟨1, hB⟩
  have hB0 : 0 < W.boundary.ncard := by omega
  have horth : ⟪f, W.constBoundary 1⟫_ℝ = 0 := by
    refine (W.steklovEigenbasis_repr_zero_eq_zero_iff hconn hB0 f).mp ?_
    rw [(W.steklovEigenbasis hconn).repr_apply_apply]
    exact (W.steklovEigenbasis hconn).orthonormal.2
      (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h))
  have hnorm : ⟪f, f⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (W.steklovEigenbasis hconn).orthonormal.1 ⟨1, hB⟩, one_pow]
  refine ⟨f, W.steklovOp_steklovEigenbasis hconn ⟨1, hB⟩, horth, hnorm, ?_⟩
  rw [← W.inner_steklovOp_eq_inner_differential, W.steklovOp_steklovEigenbasis,
    real_inner_smul_left, hnorm, mul_one]

/-- **Variational characterization of $\sigma_2$**: when $|B| \ge 2$, $\sigma_2$ is the minimum of
the Rayleigh quotient $\langle d u_f, d u_f \rangle / \langle f, f \rangle_B$ over all nonzero
$f \in \mathbb{R}^B$ orthogonal to $\mathbf{1}$. -/
theorem isLeast_rayleigh_secondSteklov (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    IsLeast
      ((fun f : W.BoundarySpace ↦
          ⟪W.differential (W.harmonicExtension hconn f),
            W.differential (W.harmonicExtension hconn f)⟫_ℝ / ⟪f, f⟫_ℝ) ''
        {f : W.BoundarySpace | f ≠ 0 ∧ ⟪f, W.constBoundary 1⟫_ℝ = 0})
      (W.steklovEigenvalueFin hconn ⟨1, hB⟩) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, _, horth, hnorm, henergy⟩ := W.exists_norm_one_eigenfunction_secondSteklov hconn hB
    have hf_ne : f ≠ 0 := by
      rintro rfl
      rw [inner_zero_left] at hnorm
      exact zero_ne_one hnorm
    exact ⟨f, ⟨hf_ne, horth⟩, by dsimp only; rw [henergy, hnorm, div_one]⟩
  · rintro _ ⟨f, ⟨hf_ne, horth⟩, rfl⟩
    exact W.steklovEigenvalueFin_one_le_rayleigh hconn hB hf_ne horth

end SteklovProperties

end WeightedBoundaryGraph

end Papers.arxiv_2504_07361
