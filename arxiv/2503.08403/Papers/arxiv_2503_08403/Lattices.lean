module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Priestley, Petros Wallden, "A
   Practically Scalable Approach to the Closest Vector Problem for Sieving via QAOA with Fixed
   Angles", arXiv:2503.08403, https://arxiv.org/abs/2503.08403, DOI:
   https://doi.org/10.1088/2058-9565/ae4cc6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.Babai
public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Algorithms.LatticeReduction.NearestPlane
public import CslibFrontier.Algorithms.LatticeReduction.Reduced
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.MetricSpace.Infsep

import CslibFrontier.Algorithms.LatticeReduction.RationalGramSchmidt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Lattices, Lattice Problems, QR/LLL Reduction, and Relative Density

This module formalizes Section 2.2 (`main.tex:172-252`), Section 4.1 (`main.tex:355-361`),
Appendix A (`appendix:lattice-reduction`, `main.tex:654-672`), and Appendix B
(`appendix:density`, `main.tex:674-700`) of Priestley and Wallden (`arXiv:2503.08403`), directly
reusing the canonical lattice, successive-minima, SVP, LLL, and Babai APIs from `CslibFrontier`
and `Mathlib`:

* Definition 2.4 (`main.tex:174-176`): discrete additive subgroups of `ℝ^n` characterized by
  uniform positive separation (`discreteTopology_iff_exists_pos_sep`), basis-generated lattices
  `latticeOfMatrix`, and determinant `latticeDet B = √det(Bᵀ B)`.
* Definition 2.5 (`main.tex:186-188`): successive minima via `ZLattice.successiveMinimum` and
  `ZLattice.minimum`.
* Definition 2.6 (`def:hermite`, `main.tex:192-194`): Hermite constant `hermiteConstant n`,
  proved to satisfy `1 ≤ γ_n ≤ n`, `γ_1 = 1`, and minimality among all universal upper bounds.
* Definition 2.7 (`def:svp`, `main.tex:198-204`): SVP, `α`-SVP, and `r`-Hermite SVP recalled
  from `Cslib.Crypto.SVP.IsSolution` and `Cslib.Crypto.HSVP.IsSolution`.
* Definition 2.8 (`def:cvp`, `main.tex:206-248`): CVP, `α`-CVP, and `r`-AbsCVP via
  `Metric.infDist`, with existence of closest vectors, orthogonal-projection invariance, and
  Babai's `2^{n/2}` (`δ = 3/4`) and `2 (2 / √3)^n` (`δ = 1`, `main.tex:357`) approximation bounds.
* Appendix A (`main.tex:661-671`): existence and uniqueness of the QR decomposition `B = Q R`,
  rationality of Gram-Schmidt coefficients for integer bases, and equivalence of the QR-factor
  `δ`-LLL condition with `Cslib.Algorithms.LatticeReduction.IsReduced`.
* Appendix B (`main.tex:679-698`): Minkowski's first theorem, relative density `relativeDensity`,
  and Schnorr's relative-density bound implication.
-/

public section

namespace Papers.arxiv_2503_08403

open InnerProductSpace ZLattice
open scoped Matrix

/-! ### Definition 2.4: Euclidean lattices and basis-generated lattices -/

/-- Definition 2.4 (`main.tex:174-176`): an additive subgroup `L : Submodule ℤ E` of a normed
space is discrete if and only if there exists `ε > 0` separating every pair of distinct points
`x ≠ y ∈ L` by `‖x - y‖ ≥ ε`. -/
theorem discreteTopology_iff_exists_pos_sep {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) :
    DiscreteTopology L ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ε ≤ ‖x - y‖ := by
  constructor
  · intro hdisc
    have hopen : IsOpen ({(0 : L)} : Set L) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen 0 (Set.mem_singleton 0)
    refine ⟨ε, hε, fun x hx y hy hne => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : (⟨x - y, L.sub_mem hx hy⟩ : L) ∈ Metric.ball (0 : L) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hlt
    have h0 : (⟨x - y, L.sub_mem hx hy⟩ : L) = 0 := Set.mem_singleton_iff.mp (hball hmem)
    exact hne (sub_eq_zero.mp (congrArg Subtype.val h0))
  · rintro ⟨ε, hε, hsep⟩
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Metric.mem_ball] at hy
    by_cases hxy : y = x
    · rwa [hxy]
    · exfalso
      have hne : (y : E) ≠ (x : E) := fun h => hxy (Subtype.ext h)
      have hge := hsep y y.2 x x.2 hne
      have hdist : dist y x = ‖(y : E) - (x : E)‖ :=
        (Subtype.dist_eq y x).trans (dist_eq_norm _ _)
      linarith

/-- The column vectors of a real matrix `B ∈ ℝ^{n × m}` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixCols {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Fin m → EuclideanSpace ℝ (Fin n) :=
  fun j => WithLp.toLp 2 fun i => B i j

@[simp]
theorem matrixCols_apply {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    (matrixCols B j).ofLp i = B i j := by
  simp [matrixCols]

/-- The Euclidean lattice `L(B) = {B x : x ∈ ℤ^m}` generated by the columns of `B ∈ ℝ^{n × m}`
(`main.tex:178`). -/
noncomputable def latticeOfMatrix {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (matrixCols B))

/-- Membership in `latticeOfMatrix B`: integer linear combinations of the columns of `B`. -/
theorem mem_latticeOfMatrix_iff {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ latticeOfMatrix B ↔ ∃ x : Fin m → ℤ, v = ∑ j : Fin m, x j • matrixCols B j := by
  rw [latticeOfMatrix]
  simpa only [eq_comm] using
    (Submodule.mem_span_range_iff_exists_fun ℤ (v := matrixCols B) (x := v))

/-- Column linear combinations agree with matrix-vector multiplication `B *ᵥ x`. -/
theorem sum_zsmul_matrixCols_ofLp {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → ℤ) (i : Fin n) :
    (∑ j : Fin m, x j • matrixCols B j).ofLp i =
      (B.mulVec fun j => (x j : ℝ)) i := by
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A matrix `B ∈ ℝ^{n × m}` with linearly independent columns generates a discrete Euclidean
lattice `L(B) ⊆ ℝ^n` (`main.tex:174-178`). -/
theorem discreteTopology_latticeOfMatrix {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (hli : LinearIndependent ℝ (matrixCols B)) :
    DiscreteTopology (latticeOfMatrix B) := by
  rw [discreteTopology_iff_exists_pos_sep]
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, one_pos, fun x hx y hy hne => ?_⟩
    have hx0 : x = 0 := by
      rw [mem_latticeOfMatrix_iff] at hx
      rcases hx with ⟨c, rfl⟩
      simp
    have hy0 : y = 0 := by
      rw [mem_latticeOfMatrix_iff] at hy
      rcases hy with ⟨c, rfl⟩
      simp
    exact absurd (hx0.trans hy0.symm) hne
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    let ε : ℝ := Finset.univ.inf' hne fun j => ‖gramSchmidt ℝ (matrixCols B) j‖
    have hε : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact norm_pos_iff.mpr (gramSchmidt_ne_zero j hli)
    refine ⟨ε, hε, fun x hx y hy hxy => ?_⟩
    obtain ⟨j, hj⟩ := exists_norm_gramSchmidt_le_of_mem_span_int (𝕜 := ℝ)
      ((latticeOfMatrix B).sub_mem hx hy) (sub_ne_zero.mpr hxy)
    exact (Finset.inf'_le (f := fun j => ‖gramSchmidt ℝ (matrixCols B) j‖)
      (Finset.mem_univ j)).trans hj

/-- A full-rank square matrix `B ∈ ℝ^{n × n}` with linearly independent columns generates a
full-rank `ℤ`-lattice `IsZLattice ℝ (latticeOfMatrix B)` (`main.tex:180`). -/
theorem isZLattice_latticeOfMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ (matrixCols B)) [DiscreteTopology (latticeOfMatrix B)] :
    IsZLattice ℝ (latticeOfMatrix B) := by
  refine ⟨?_⟩
  rw [eq_top_iff]
  cases n with
  | zero =>
    intro v _
    exact (Subsingleton.elim v 0).symm ▸ Submodule.zero_mem _
  | succ m =>
    have hcard :
        Fintype.card (Fin (m + 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    have hspan_top : Submodule.span ℝ (Set.range (matrixCols B)) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank hcard
    rw [← hspan_top]
    exact Submodule.span_mono fun v hv => Submodule.subset_span hv

/-- The Gram matrix identity `Bᵀ * B = Matrix.gram ℝ (matrixCols B)`. -/
theorem transpose_mul_self_eq_gram {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Bᵀ * B = Matrix.gram ℝ (matrixCols B) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.gram_apply, PiLp.inner_apply, matrixCols, mul_comm]

/-- The determinant of a lattice basis matrix `B ∈ ℝ^{n × m}`: `det L(B) = (det (Bᵀ B))^{1/2}`
(`main.tex:193`). -/
noncomputable def latticeDet {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Real.sqrt (Bᵀ * B).det

/-- `(Bᵀ * B).det` equals the product of squared Gram-Schmidt norms of the columns of `B`. -/
theorem det_transpose_mul_self_eq_prod_gramSchmidt {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    (Bᵀ * B).det = ∏ i : Fin m, ‖gramSchmidt ℝ (matrixCols B) i‖ ^ 2 := by
  rw [transpose_mul_self_eq_gram, det_gram_eq_prod_norm_gramSchmidt_sq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- For a square matrix `B ∈ ℝ^{n × n}`, `latticeDet B = |B.det|`. -/
theorem latticeDet_eq_abs_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    latticeDet B = |B.det| := by
  rw [latticeDet, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- For a linearly independent matrix `B ∈ ℝ^{n × m}`, `latticeDet B > 0`. -/
theorem latticeDet_pos {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (hli : LinearIndependent ℝ (matrixCols B)) : 0 < latticeDet B := by
  rw [latticeDet, det_transpose_mul_self_eq_prod_gramSchmidt]
  exact Real.sqrt_pos.mpr (Finset.prod_pos fun i _ =>
    pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero i hli)) 2)

/-- For a full-rank square matrix `B ∈ ℝ^{n × n}` with linearly independent columns, the
measure-theoretic covolume `ZLattice.covolume (latticeOfMatrix B)` equals `latticeDet B`. -/
theorem covolume_latticeOfMatrix_eq_latticeDet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ (matrixCols B))
    [DiscreteTopology (latticeOfMatrix B)] [IsZLattice ℝ (latticeOfMatrix B)] :
    ZLattice.covolume (latticeOfMatrix B) = latticeDet B := by
  let L := latticeOfMatrix B
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let L' : Submodule ℤ (Fin n → ℝ) := ZLattice.comap ℝ L e.toLinearMap
  have hcov : ZLattice.covolume L = ZLattice.covolume L' :=
    (ZLattice.covolume_comap L MeasureTheory.volume MeasureTheory.volume
      (PiLp.volume_preserving_toLp (Fin n))).symm
  let c : Fin n → L' := fun j =>
    ⟨fun i => B i j, by
      change e (fun i => B i j) ∈ L
      exact Submodule.subset_span ⟨j, rfl⟩⟩
  have hc_li : LinearIndependent ℤ c := by
    have hli_int : LinearIndependent ℤ (matrixCols B) := hli.restrict_scalars' ℤ
    refine LinearIndependent.of_comp
      ((e.toLinearMap.restrictScalars ℤ).comp L'.subtype) ?_
    have hcomp :
        (((e.toLinearMap.restrictScalars ℤ).comp L'.subtype) ∘ c) = matrixCols B := by
      funext j
      ext i
      simp [c, e, matrixCols]
    rw [hcomp]
    exact hli_int
  have hc_span : Submodule.span ℤ (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ _
    have hv' : e v ∈ L := hv
    rw [mem_latticeOfMatrix_iff] at hv'
    rcases hv' with ⟨x, hx⟩
    have hv_eq : (⟨v, hv⟩ : L') = ∑ j : Fin n, x j • c j := by
      apply Subtype.ext
      funext i
      have hi := congrFun (congrArg WithLp.ofLp hx) i
      simpa [c, e, matrixCols] using hi
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b : Module.Basis (Fin n) ℤ L' := Module.Basis.mk hc_li hc_span.ge
  rw [hcov, ZLattice.covolume_eq_det L' b, latticeDet_eq_abs_det]
  have hmat : Matrix.of ((↑) ∘ b) = Bᵀ := by
    ext j i
    simp [b, c]
  rw [hmat, Matrix.det_transpose]

/-! ### Definition 2.5, Appendix B (Eq. 14), and Definition 2.6: Successive minima, Minkowski,
and the Hermite constant -/

/-- Definition 2.5 (`main.tex:186-188`): the `k`-th successive minimum `λ_k(L)`, recalled
directly from `CslibFrontier` (`ZLattice.successiveMinimum`). -/
noncomputable abbrev successiveMinimum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (k : ℕ) : ℝ :=
  ZLattice.successiveMinimum L k

/-- First minimum `λ_1(L)` equals the infimum of norms of nonzero lattice vectors (`main.tex:190`),
recalled from `CslibFrontier` (`ZLattice.successiveMinimum_one`). -/
theorem successiveMinimum_one_eq_minimum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L] (hL : L ≠ ⊥) :
    successiveMinimum L 1 = ZLattice.minimum L :=
  ZLattice.successiveMinimum_one L hL

/-- Appendix B, Equation (14) (`main.tex:679-682`), Minkowski's first theorem: for any full-rank
discrete lattice `L ⊆ ℝ^n` (`n ≥ 1`), `λ_1(L)^2 ≤ n * (det L)^{2/n}`. -/
theorem minkowski_first_theorem {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.minimum L ^ 2 ≤ (n : ℝ) * ZLattice.covolume L ^ ((2 : ℝ) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmin := ZLattice.minimum_le_sqrt_mul_covolume_rpow L
  have hcov : 0 ≤ ZLattice.covolume L := (ZLattice.covolume_pos L).le
  have hsq : ZLattice.minimum L ^ 2 ≤
      (Real.sqrt (Fintype.card (Fin n)) *
        ZLattice.covolume L ^ ((Fintype.card (Fin n) : ℝ)⁻¹)) ^ 2 :=
    pow_le_pow_left₀ (ZLattice.minimum_nonneg L) hmin 2
  have hpow : (ZLattice.covolume L ^ ((n : ℝ)⁻¹)) ^ 2 = ZLattice.covolume L ^ ((2 : ℝ) / n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcov]
    congr 1
    push_cast
    ring
  rw [Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hpow] at hsq
  exact hsq

/-- Definition 2.6 (`def:hermite`, `main.tex:192-194`): the `n`-dimensional Hermite constant
`γ_n`, defined as the supremum of `λ_1(L)^2 / (det L)^{2/n}` over all full-rank discrete
lattices `L ⊆ ℝ^n`. -/
noncomputable def hermiteConstant (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    r = ZLattice.minimum L ^ 2 / ZLattice.covolume L ^ ((2 : ℝ) / n) }

private lemma linearIndependent_matrixCols_one (n : ℕ) :
    LinearIndependent ℝ (matrixCols (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hj := congrFun (congrArg WithLp.ofLp hg) j
  simpa [matrixCols, Matrix.one_apply] using hj

private lemma hermiteSet_bddAbove {n : ℕ} (hn : 0 < n) :
    BddAbove { r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      r = ZLattice.minimum L ^ 2 / ZLattice.covolume L ^ ((2 : ℝ) / n) } := by
  refine ⟨(n : ℝ), ?_⟩
  rintro r ⟨L, hdisc, hlat, rfl⟩
  have hcov_pos : 0 < ZLattice.covolume L ^ ((2 : ℝ) / n) :=
    Real.rpow_pos_of_pos (ZLattice.covolume_pos L) _
  exact (div_le_iff₀ hcov_pos).mpr (minkowski_first_theorem hn L)

/-- The standard integer lattice `ℤ^n = latticeOfMatrix 1` has first minimum `1` (`n ≥ 1`). -/
theorem minimum_latticeOfMatrix_one {n : ℕ} (hn : 0 < n) :
    ZLattice.minimum (latticeOfMatrix (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  let L := latticeOfMatrix (1 : Matrix (Fin n) (Fin n) ℝ)
  have h0 : matrixCols (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ∈ L :=
    Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
  have hnorm0 : ‖matrixCols (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [matrixCols, Matrix.one_apply]
  have hne0 : matrixCols (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm0; norm_num at hnorm0
  have hL : L ≠ ⊥ := (Submodule.ne_bot_iff L).mpr ⟨_, h0, hne0⟩
  apply le_antisymm
  · exact (ZLattice.minimum_le_norm h0 hne0).trans hnorm0.le
  · rw [ZLattice.le_minimum_iff hL]
    intro v hv hv0
    rw [mem_latticeOfMatrix_iff] at hv
    rcases hv with ⟨x, rfl⟩
    have hex : ∃ j : Fin n, x j ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hv0
      simp [hno]
    obtain ⟨j, hj⟩ := hex
    have h1 : (1 : ℝ) ≤ |(x j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hcoord : (∑ k : Fin n, x k • matrixCols (1 : Matrix (Fin n) (Fin n) ℝ) k).ofLp j =
        (x j : ℝ) := by
      rw [sum_zsmul_matrixCols_ofLp]
      simp
    calc
      (1 : ℝ) ≤ |(x j : ℝ)| := h1
      _ = ‖(∑ k : Fin n, x k • matrixCols (1 : Matrix (Fin n) (Fin n) ℝ) k).ofLp j‖ := by
          rw [hcoord, Real.norm_eq_abs]
      _ ≤ ‖∑ k : Fin n, x k • matrixCols (1 : Matrix (Fin n) (Fin n) ℝ) k‖ :=
          PiLp.norm_apply_le _ j

/-- Lower bound `1 ≤ γ_n` for all `n ≥ 1`, witnessed by the standard integer lattice `ℤ^n`. -/
theorem one_le_hermiteConstant {n : ℕ} (hn : 0 < n) : 1 ≤ hermiteConstant n := by
  let B : Matrix (Fin n) (Fin n) ℝ := 1
  have hli : LinearIndependent ℝ (matrixCols B) := linearIndependent_matrixCols_one n
  have hdisc : DiscreteTopology (latticeOfMatrix B) := discreteTopology_latticeOfMatrix B hli
  have hlat : IsZLattice ℝ (latticeOfMatrix B) := isZLattice_latticeOfMatrix B hli
  have hcov : ZLattice.covolume (latticeOfMatrix B) = 1 := by
    rw [covolume_latticeOfMatrix_eq_latticeDet B hli, latticeDet_eq_abs_det]
    simp [B]
  have hmin : ZLattice.minimum (latticeOfMatrix B) = 1 := minimum_latticeOfMatrix_one hn
  have hmem :
      (1 : ℝ) ∈ { r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
        (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
        r = ZLattice.minimum L ^ 2 / ZLattice.covolume L ^ ((2 : ℝ) / n) } := by
    refine ⟨latticeOfMatrix B, hdisc, hlat, ?_⟩
    rw [hmin, hcov]
    simp
  exact le_csSup (hermiteSet_bddAbove hn) hmem

/-- `0 < γ_n` for all `n ≥ 1`. -/
theorem hermiteConstant_pos {n : ℕ} (hn : 0 < n) : 0 < hermiteConstant n :=
  lt_of_lt_of_le one_pos (one_le_hermiteConstant hn)

/-- Upper bound `γ_n ≤ n` from Minkowski's first theorem (`main.tex:679-682`). -/
theorem hermiteConstant_le {n : ℕ} (hn : 0 < n) : hermiteConstant n ≤ (n : ℝ) := by
  have hne : { r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      r = ZLattice.minimum L ^ 2 / ZLattice.covolume L ^ ((2 : ℝ) / n) }.Nonempty := by
    let B : Matrix (Fin n) (Fin n) ℝ := 1
    have hli : LinearIndependent ℝ (matrixCols B) := linearIndependent_matrixCols_one n
    have : DiscreteTopology (latticeOfMatrix B) := discreteTopology_latticeOfMatrix B hli
    exact ⟨_, latticeOfMatrix B, inferInstance, isZLattice_latticeOfMatrix B hli, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨L, hdisc, hlat, rfl⟩
  have hcov_pos : 0 < ZLattice.covolume L ^ ((2 : ℝ) / n) :=
    Real.rpow_pos_of_pos (ZLattice.covolume_pos L) _
  exact (div_le_iff₀ hcov_pos).mpr (minkowski_first_theorem hn L)

/-- Definition 2.6 (`def:hermite`, `main.tex:192-194`): `γ_n` satisfies
`λ_1(L)^2 ≤ γ_n (det L)^{2/n}` for every full-rank discrete lattice `L ⊆ ℝ^n`. -/
theorem minimum_sq_le_hermiteConstant {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.minimum L ^ 2 ≤ hermiteConstant n * ZLattice.covolume L ^ ((2 : ℝ) / n) := by
  have hcov_pos : 0 < ZLattice.covolume L ^ ((2 : ℝ) / n) :=
    Real.rpow_pos_of_pos (ZLattice.covolume_pos L) _
  rw [← div_le_iff₀ hcov_pos]
  exact le_csSup (hermiteSet_bddAbove hn) ⟨L, inferInstance, inferInstance, rfl⟩

/-- Minimality of the Hermite constant (`def:hermite`, `main.tex:192-194`): any `γ` satisfying
`λ_1(L)^2 ≤ γ (det L)^{2/n}` for all full-rank discrete lattices `L ⊆ ℝ^n` satisfies
`γ_n ≤ γ`. -/
theorem hermiteConstant_le_of_forall {n : ℕ} {γ : ℝ}
    (hγ : ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
      [DiscreteTopology L] [IsZLattice ℝ L],
      ZLattice.minimum L ^ 2 ≤ γ * ZLattice.covolume L ^ ((2 : ℝ) / n)) :
    hermiteConstant n ≤ γ := by
  have hne : { r : ℝ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      r = ZLattice.minimum L ^ 2 / ZLattice.covolume L ^ ((2 : ℝ) / n) }.Nonempty := by
    let B : Matrix (Fin n) (Fin n) ℝ := 1
    have hli : LinearIndependent ℝ (matrixCols B) := linearIndependent_matrixCols_one n
    have : DiscreteTopology (latticeOfMatrix B) := discreteTopology_latticeOfMatrix B hli
    exact ⟨_, latticeOfMatrix B, inferInstance, isZLattice_latticeOfMatrix B hli, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨L, hdisc, hlat, rfl⟩
  have hcov_pos : 0 < ZLattice.covolume L ^ ((2 : ℝ) / n) :=
    Real.rpow_pos_of_pos (ZLattice.covolume_pos L) _
  exact (div_le_iff₀ hcov_pos).mpr (hγ L)

/-- Exact value `γ_1 = 1` in dimension `1`. -/
theorem hermiteConstant_one : hermiteConstant 1 = 1 :=
  le_antisymm (by simpa using hermiteConstant_le (n := 1) one_pos)
    (one_le_hermiteConstant (n := 1) one_pos)

/-! ### Definition 2.7: SVP, `α`-SVP, and `r`-Hermite SVP -/

/-- Definition 2.7 (`def:svp`, `main.tex:198-200`): exact Shortest Vector Problem (`1`-SVP),
recalled directly from `CslibFrontier` (`Cslib.Crypto.SVP.IsSolution 1`). -/
abbrev IsSVPSolution {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (v : E) : Prop :=
  Cslib.Crypto.SVP.IsSolution 1 L v

/-- Approximate SVP (`α`-SVP, `main.tex:202`), recalled from `Cslib.Crypto.SVP.IsSolution`. -/
abbrev IsApproxSVPSolution {E : Type*} [NormedAddCommGroup E]
    (α : ℝ) (L : Submodule ℤ E) (v : E) : Prop :=
  Cslib.Crypto.SVP.IsSolution α L v

/-- Hermite SVP (`r`-Hermite SVP, `main.tex:204`), recalled from `Cslib.Crypto.HSVP.IsSolution`. -/
abbrev IsHermiteSVPSolution {ι : Type*} [Fintype ι]
    (r : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) : Prop :=
  Cslib.Crypto.HSVP.IsSolution r L v

/-- Characterization of exact SVP (`main.tex:198-200`): `v` solves SVP iff `v ∈ L`, `v ≠ 0`,
and `‖v‖ = λ_1(L)`. -/
theorem isSVPSolution_iff {E : Type*} [NormedAddCommGroup E] {L : Submodule ℤ E} {v : E} :
    IsSVPSolution L v ↔ v ∈ L ∧ v ≠ 0 ∧ ‖v‖ = ZLattice.minimum L := by
  constructor
  · intro h
    refine ⟨h.mem, h.ne_zero, le_antisymm ?_ (ZLattice.minimum_le_norm h.mem h.ne_zero)⟩
    simpa using h.norm_le
  · rintro ⟨hm, h0, hnorm⟩
    exact ⟨hm, h0, by rw [one_mul, hnorm]⟩

/-- Every discrete nonzero lattice in a proper space admits an exact SVP solution, recalled from
`CslibFrontier` (`Cslib.Crypto.SVP.exists_isSolution_one`). -/
theorem exists_isSVPSolution {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {L : Submodule ℤ E} [DiscreteTopology L] (hL : L ≠ ⊥) :
    ∃ v, IsSVPSolution L v :=
  Cslib.Crypto.SVP.exists_isSolution_one hL

/-- Every `α`-SVP solution in `ℝ^n` solves `(α √n)`-Hermite SVP, recalled from `CslibFrontier`
(`Cslib.Crypto.SVP.IsSolution.hsvp`). -/
theorem isHermiteSVPSolution_of_approxSVP {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 ≤ α)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} [DiscreteTopology L] [IsZLattice ℝ L]
    {v : EuclideanSpace ℝ (Fin n)} (hv : IsApproxSVPSolution α L v) :
    IsHermiteSVPSolution (α * Real.sqrt n) L v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using hv.hsvp hα

/-! ### Definition 2.8 & Section 4.1: CVP, `α`-CVP, `r`-AbsCVP, and Babai's approximation bound -/

/-- Distance `dist(L, t)` from a target vector `t` to a lattice `L`, via `Metric.infDist`. -/
noncomputable def latticeDist {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (t : E) : ℝ :=
  Metric.infDist t (L : Set E)

/-- Definition 2.8 (`def:cvp`, `main.tex:206-208`): `v` solves the Closest Vector Problem for
lattice `L` and target `t` when `v ∈ L` and `‖v - t‖ = dist(L, t)`. -/
def IsCVPSolution {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (t v : E) : Prop :=
  v ∈ L ∧ ‖v - t‖ = latticeDist L t

/-- Approximate CVP (`α`-CVP, `main.tex:248`): `v ∈ L` with `‖v - t‖ ≤ α * dist(L, t)`. -/
def IsApproxCVPSolution {E : Type*} [NormedAddCommGroup E]
    (α : ℝ) (L : Submodule ℤ E) (t v : E) : Prop :=
  v ∈ L ∧ ‖v - t‖ ≤ α * latticeDist L t

/-- Any `α`-CVP solution lies in the lattice `L`. -/
theorem IsApproxCVPSolution.mem {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} {L : Submodule ℤ E} {t v : E} (h : IsApproxCVPSolution α L t v) : v ∈ L :=
  h.1

/-- Any `α`-CVP solution satisfies `‖v - t‖ ≤ α * latticeDist L t`. -/
theorem IsApproxCVPSolution.norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} {L : Submodule ℤ E} {t v : E} (h : IsApproxCVPSolution α L t v) :
    ‖v - t‖ ≤ α * latticeDist L t :=
  h.2

/-- Absolute approximate CVP (`r`-AbsCVP, `main.tex:248`): `v ∈ L` with `‖v - t‖ ≤ r`. -/
def IsAbsCVPSolution {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (L : Submodule ℤ E) (t v : E) : Prop :=
  v ∈ L ∧ ‖v - t‖ ≤ r

/-- Characterization of `IsCVPSolution`: `v` is a closest lattice vector to `t` if and only if
`v ∈ L` and `‖v - t‖ ≤ ‖w - t‖` for all `w ∈ L`. -/
theorem isCVPSolution_iff_forall_le {E : Type*} [NormedAddCommGroup E]
    {L : Submodule ℤ E} {t v : E} :
    IsCVPSolution L t v ↔ v ∈ L ∧ ∀ w ∈ L, ‖v - t‖ ≤ ‖w - t‖ := by
  have hne : (L : Set E).Nonempty := ⟨0, L.zero_mem⟩
  constructor
  · rintro ⟨hv, hdist⟩
    refine ⟨hv, fun w hw => ?_⟩
    rw [hdist, latticeDist, ← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem hw
  · rintro ⟨hv, hmin⟩
    refine ⟨hv, le_antisymm ?_ ?_⟩
    · rw [latticeDist, Metric.infDist_eq_iInf]
      refine le_ciInf fun w => ?_
      rw [dist_comm, dist_eq_norm]
      exact hmin w w.2
    · rw [latticeDist, ← dist_eq_norm, dist_comm]
      exact Metric.infDist_le_dist_of_mem hv

/-- Existence of a closest lattice vector in any discrete lattice of a proper normed space. -/
theorem exists_isCVPSolution {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] (t : E) :
    ∃ v, IsCVPSolution L t v := by
  have hclosed : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hne : (L : Set E).Nonempty := ⟨0, L.zero_mem⟩
  obtain ⟨v, hv, hdist⟩ := hclosed.exists_infDist_eq_dist hne t
  refine ⟨v, hv, ?_⟩
  rw [latticeDist, hdist, dist_comm, dist_eq_norm]

/-- Orthogonal-projection invariance of CVP: if a lattice `L` lies in a finite-dimensional real
subspace `S` of an inner product space `E`, then the closest vectors in `L` to an arbitrary
target `t ∈ E` coincide with the closest vectors in `L` to its orthogonal projection `P_S(t)`. -/
theorem isCVPSolution_iff_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Submodule ℤ E} (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (hLS : ∀ v ∈ L, v ∈ S) (t v : E) :
    IsCVPSolution L t v ↔ IsCVPSolution L (S.starProjection t) v := by
  have hpyth : ∀ w ∈ L, ‖w - t‖ ^ 2 =
      ‖w - S.starProjection t‖ ^ 2 + ‖S.starProjection t - t‖ ^ 2 := by
    intro w hw
    have hwS : w - S.starProjection t ∈ S :=
      S.sub_mem (hLS w hw) (Submodule.starProjection_apply_mem S t)
    have horth : S.starProjection t - t ∈ Sᗮ := by
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := S) t
      simpa using Sᗮ.neg_mem hsub
    have h0 : inner ℝ (w - S.starProjection t) (S.starProjection t - t) = 0 :=
      (Submodule.mem_orthogonal S _).mp horth _ hwS
    have hsplit : w - t = (w - S.starProjection t) + (S.starProjection t - t) := by abel
    rw [hsplit, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [isCVPSolution_iff_forall_le, isCVPSolution_iff_forall_le]
  refine and_congr_right fun hv => forall₂_congr fun w hw => ?_
  have hsq_iff : ‖v - t‖ ≤ ‖w - t‖ ↔ ‖v - t‖ ^ 2 ≤ ‖w - t‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  have hsq_iff' : ‖v - S.starProjection t‖ ≤ ‖w - S.starProjection t‖ ↔
      ‖v - S.starProjection t‖ ^ 2 ≤ ‖w - S.starProjection t‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hsq_iff, hsq_iff', hpyth v hv, hpyth w hw]
  constructor <;> intro h <;> linarith

/-- Section 4.1 (`main.tex:357`): for a `(3/4)`-LLL reduced basis `d : Fin n → E`, any output
`bop` of Babai's nearest-plane algorithm solves `(√2)^n`-CVP (via `CslibFrontier`). -/
theorem isApproxCVPSolution_of_isNearestPlane_three_fourths {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {d : Fin n → E}
    (hd : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) d)
    {t bop : E} (hbop : Cslib.Algorithms.LatticeReduction.IsNearestPlane d t bop) :
    IsApproxCVPSolution (Real.sqrt 2 ^ n) (Submodule.span ℤ (Set.range d)) t bop := by
  refine ⟨hbop.mem_span, ?_⟩
  rw [latticeDist, Metric.infDist_eq_iInf]
  have hpos : 0 < Real.sqrt 2 ^ n := by positivity
  rw [← div_le_iff₀' hpos]
  refine le_ciInf fun v => ?_
  rw [div_le_iff₀' hpos, dist_eq_norm, norm_sub_rev bop t]
  exact hbop.norm_le_sqrt_two_pow_mul hd v.2

/-- Section 4.1 (`main.tex:357`): for a `1`-LLL reduced basis `d : Fin n → E`, any output `bop`
of Babai's nearest-plane algorithm approximates `dist(L, t)` within the factor `2 (2 / √3)^n`
(derived from `Cslib.Algorithms.LatticeReduction.IsNearestPlane.norm_sq_le` at `δ = 1`). -/
theorem isApproxCVPSolution_of_isNearestPlane_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {d : Fin n → E}
    (hd : Cslib.Algorithms.LatticeReduction.IsReduced 1 d)
    {t bop : E} (hbop : Cslib.Algorithms.LatticeReduction.IsNearestPlane d t bop) :
    IsApproxCVPSolution (2 * (2 / Real.sqrt 3) ^ n) (Submodule.span ℤ (Set.range d)) t bop := by
  refine ⟨hbop.mem_span, ?_⟩
  have hpt : ∀ v ∈ Submodule.span ℤ (Set.range d),
      ‖t - bop‖ ≤ (2 * (2 / Real.sqrt 3) ^ n) * ‖t - v‖ := by
    intro v hv
    have hfac_nonneg : 0 ≤ 2 * (2 / Real.sqrt 3) ^ n := by positivity
    cases n with
    | zero =>
      have hspan : ∀ w ∈ Submodule.span ℤ (Set.range d), w = 0 := fun w hw => by
        rwa [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hw
      rw [hspan bop hbop.mem_span, hspan v hv, pow_zero, mul_one]
      linarith [norm_nonneg (t - 0)]
    | succ m =>
      have hsq := hbop.norm_sq_le hd (by norm_num) le_rfl hv
      have hα : (4 : ℝ) / (4 * 1 - 1) = 4 / 3 := by norm_num
      rw [hα] at hsq
      have hgeom : ∑ i ∈ Finset.range (m + 1), (4 / 3 : ℝ) ^ i ≤ 4 * (4 / 3 : ℝ) ^ (m + 1) := by
        rw [geom_sum_eq (by norm_num)]
        have hden : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
        rw [hden]
        have hpow_pos : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ (m + 1) := by positivity
        linarith
      have hbound_sq : ‖t - bop‖ ^ 2 ≤ (2 * (2 / Real.sqrt 3) ^ (m + 1) * ‖t - v‖) ^ 2 := by
        have hrhs : (2 * (2 / Real.sqrt 3) ^ (m + 1)) ^ 2 = 4 * (4 / 3 : ℝ) ^ (m + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul, div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        rw [mul_pow, hrhs]
        calc
          ‖t - bop‖ ^ 2 ≤ (∑ i ∈ Finset.range (m + 1), (4 / 3 : ℝ) ^ i) * ‖t - v‖ ^ 2 := hsq
          _ ≤ 4 * (4 / 3 : ℝ) ^ (m + 1) * ‖t - v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg hfac_nonneg (norm_nonneg _)) hbound_sq
  rw [latticeDist, Metric.infDist_eq_iInf]
  have hpos : 0 < 2 * (2 / Real.sqrt 3) ^ n := by positivity
  rw [← div_le_iff₀' hpos]
  refine le_ciInf fun v => ?_
  rw [div_le_iff₀' hpos, dist_eq_norm, norm_sub_rev bop t]
  exact hpt v v.2

/-! ### Appendix A: QR-decomposition and LLL reduction -/

/-- Definition A.1 (`main.tex:661-663`): `B = Q * R` is a QR-decomposition of `B ∈ ℝ^{n × m}`
when `Q ∈ ℝ^{n × m}` has orthonormal columns (`Qᵀ Q = I_m`) and `R ∈ ℝ^{m × m}` is upper
triangular with strictly positive diagonal entries `R i i > 0`. -/
def IsQRDecomposition {n m : ℕ} (B Q : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  B = Q * R ∧ Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ ∀ i : Fin m, 0 < R i i

private noncomputable def gramSchmidtQ {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => (gramSchmidtNormed ℝ (matrixCols B) j).ofLp i

private noncomputable def gramSchmidtR {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => inner ℝ (gramSchmidtNormed ℝ (matrixCols B) i) (matrixCols B j)

private theorem isQRDecomposition_gramSchmidt {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (hli : LinearIndependent ℝ (matrixCols B)) :
    IsQRDecomposition B (gramSchmidtQ B) (gramSchmidtR B) := by
  let q : Fin m → EuclideanSpace ℝ (Fin n) := gramSchmidtNormed ℝ (matrixCols B)
  have hq_orth : Orthonormal ℝ q := gramSchmidtNormed_orthonormal hli
  have hR_diag : ∀ i : Fin m, gramSchmidtR B i i = ‖gramSchmidt ℝ (matrixCols B) i‖ := by
    intro i
    change inner ℝ (q i) (matrixCols B i) = ‖gramSchmidt ℝ (matrixCols B) i‖
    have hpos : 0 < ‖gramSchmidt ℝ (matrixCols B) i‖ :=
      norm_pos_iff.mpr (gramSchmidt_ne_zero i hli)
    simp only [q, gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real,
      inner_gramSchmidt_self_right, RCLike.ofReal_real_eq_id, id_eq]
    field_simp [hpos.ne']
  have hR_upper : (gramSchmidtR B).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    change inner ℝ (q i) (matrixCols B j) = 0
    simp only [q, gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real]
    rw [gramSchmidt_inv_triangular ℝ (matrixCols B) hij', mul_zero]
  refine ⟨?_, ?_, hR_upper, fun i => ?_⟩
  · ext r j
    have hcol : matrixCols B j = ∑ k : Fin m, gramSchmidtR B k j • q k := by
      have hgs := gramSchmidt_add_sum_coeff (𝕜 := ℝ) (matrixCols B) j
      have hterm : ∀ k : Fin m, k < j →
          gramSchmidtCoeff ℝ (matrixCols B) j k • gramSchmidt ℝ (matrixCols B) k =
            gramSchmidtR B k j • q k := by
        intro k _
        have hpos : 0 < ‖gramSchmidt ℝ (matrixCols B) k‖ :=
          norm_pos_iff.mpr (gramSchmidt_ne_zero k hli)
        change (inner ℝ (gramSchmidt ℝ (matrixCols B) k) (matrixCols B j) /
            ‖gramSchmidt ℝ (matrixCols B) k‖ ^ 2) • gramSchmidt ℝ (matrixCols B) k =
          inner ℝ (‖gramSchmidt ℝ (matrixCols B) k‖⁻¹ • gramSchmidt ℝ (matrixCols B) k)
            (matrixCols B j) •
            (‖gramSchmidt ℝ (matrixCols B) k‖⁻¹ • gramSchmidt ℝ (matrixCols B) k)
        rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
        congr 1; field_simp [hpos.ne']
      have hself : gramSchmidt ℝ (matrixCols B) j = gramSchmidtR B j j • q j := by
        have hpos : 0 < ‖gramSchmidt ℝ (matrixCols B) j‖ :=
          norm_pos_iff.mpr (gramSchmidt_ne_zero j hli)
        rw [hR_diag j]
        simp only [q, gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq, smul_smul,
          mul_inv_cancel₀ hpos.ne', one_smul]
      rw [hgs, hself, Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_Iio.mp hk)]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_erase.mpr
        ⟨(Finset.mem_Iio.mp hk).ne, Finset.mem_univ k⟩) ?_
      intro k hk hnot
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      have hlt : j < k := lt_of_le_of_ne (not_lt.mp (by simpa using hnot)) hne.symm
      rw [hR_upper hlt, zero_smul]
    have hr := congrFun (congrArg WithLp.ofLp hcol) r
    simpa [gramSchmidtQ, Matrix.mul_apply, mul_comm] using hr
  · ext i j
    have hinner : ((gramSchmidtQ B)ᵀ * gramSchmidtQ B) i j = inner ℝ (q i) (q j) := by
      simp [gramSchmidtQ, q, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hq_orth i j, Matrix.one_apply]
  · rw [hR_diag i]
    exact norm_pos_iff.mpr (gramSchmidt_ne_zero i hli)

/-- Existence and uniqueness of the QR-decomposition (Definition A.1, `main.tex:661-663`) for any
matrix `B ∈ ℝ^{n × m}` with linearly independent columns. -/
theorem existsUnique_qrDecomposition {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (hli : LinearIndependent ℝ (matrixCols B)) :
    ∃! qr : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ,
      IsQRDecomposition B qr.1 qr.2 := by
  let Q := gramSchmidtQ B
  let R := gramSchmidtR B
  have hqr := isQRDecomposition_gramSchmidt B hli
  rcases hqr with ⟨hBQR, hQTQ, hR_upper, hR_pos⟩
  refine ⟨(Q, R), ⟨hBQR, hQTQ, hR_upper, hR_pos⟩, ?_⟩
  rintro ⟨Q', R'⟩ ⟨hBQR', hQTQ', hR'_upper, hR'_pos⟩
  dsimp only at hBQR' hQTQ' hR'_upper hR'_pos
  have hQ'_orth : ∀ i j : Fin m, inner ℝ (matrixCols Q' i) (matrixCols Q' j) =
      if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hQTQ' i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, matrixCols, mul_comm] using h
  have hQ_orth' : ∀ i j : Fin m, inner ℝ (matrixCols Q i) (matrixCols Q j) =
      if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hQTQ i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, matrixCols, mul_comm] using h
  have hcol_eq : ∀ (M₁ : Matrix (Fin n) (Fin m) ℝ) (M₂ : Matrix (Fin m) (Fin m) ℝ),
      B = M₁ * M₂ → ∀ j : Fin m, matrixCols B j = ∑ k : Fin m, M₂ k j • matrixCols M₁ k := by
    intro M₁ M₂ hM j
    ext r
    have h := congrFun (congrFun hM r) j
    simpa [Matrix.mul_apply, matrixCols, mul_comm] using h
  have hR_inner : ∀ (M₁ : Matrix (Fin n) (Fin m) ℝ) (M₂ : Matrix (Fin m) (Fin m) ℝ),
      B = M₁ * M₂ → (∀ i j, inner ℝ (matrixCols M₁ i) (matrixCols M₁ j) =
        if i = j then 1 else 0) →
      ∀ i j, M₂ i j = inner ℝ (matrixCols M₁ i) (matrixCols B j) := by
    intro M₁ M₂ hM horth i j
    rw [hcol_eq M₁ M₂ hM j, inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, horth i i]; simp
    · intro k _ hki
      rw [inner_smul_right, horth i k]
      simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hind : ∀ k : ℕ, ∀ hk : k < m,
      matrixCols Q' ⟨k, hk⟩ = matrixCols Q ⟨k, hk⟩ ∧
        ∀ i : Fin m, R' i ⟨k, hk⟩ = R i ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let j : Fin m := ⟨k, hk⟩
      have hlt_eq : ∀ i : Fin m, i < j →
          matrixCols Q' i = matrixCols Q i ∧ R' i j = R i j := by
        intro i hij
        have hi_col := (ih i.val hij i.isLt).1
        refine ⟨hi_col, ?_⟩
        rw [hR_inner Q' R' hBQR' hQ'_orth i j, hR_inner Q R hBQR hQ_orth' i j, hi_col]
      have hdiff_eq : R' j j • matrixCols Q' j = R j j • matrixCols Q j := by
        have h1 := hcol_eq Q' R' hBQR' j
        have h2 := hcol_eq Q R hBQR j
        have hsplit : ∀ (M₁ : Matrix (Fin n) (Fin m) ℝ) (M₂ : Matrix (Fin m) (Fin m) ℝ),
            M₂.IsUpperTriangular →
            ∑ i : Fin m, M₂ i j • matrixCols M₁ i =
              M₂ j j • matrixCols M₁ j + ∑ i ∈ Finset.Iio j, M₂ i j • matrixCols M₁ i := by
          intro M₁ M₂ hup
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          congr 1
          symm
          refine Finset.sum_subset (fun i hi => Finset.mem_erase.mpr
            ⟨(Finset.mem_Iio.mp hi).ne, Finset.mem_univ i⟩) ?_
          intro i hi hnot
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          have hgt : j < i := lt_of_le_of_ne (not_lt.mp (by simpa using hnot)) hne.symm
          rw [hup hgt, zero_smul]
        rw [hsplit Q' R' hR'_upper] at h1
        rw [hsplit Q R hR_upper] at h2
        have hsum_eq :
            ∑ i ∈ Finset.Iio j, R' i j • matrixCols Q' i =
              ∑ i ∈ Finset.Iio j, R i j • matrixCols Q i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨hq_eq, hr_eq⟩ := hlt_eq i (Finset.mem_Iio.mp hi)
          rw [hq_eq, hr_eq]
        have hcomb := h1.symm.trans h2
        rw [hsum_eq] at hcomb
        exact add_right_cancel hcomb
      have hnormQ' : ‖matrixCols Q' j‖ = 1 := by
        have h := hQ'_orth j j
        simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
        nlinarith [norm_nonneg (matrixCols Q' j)]
      have hnormQ : ‖matrixCols Q j‖ = 1 := by
        have h := hQ_orth' j j
        simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h
        nlinarith [norm_nonneg (matrixCols Q j)]
      have hRjj : R' j j = R j j := by
        have hn := congrArg norm hdiff_eq
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnormQ', hnormQ,
          mul_one, mul_one, abs_of_pos (hR'_pos j), abs_of_pos (hR_pos j)] at hn
        exact hn
      have hQj : matrixCols Q' j = matrixCols Q j := by
        rw [hRjj] at hdiff_eq
        exact smul_right_injective (EuclideanSpace ℝ (Fin n)) (hR_pos j).ne' hdiff_eq
      refine ⟨hQj, fun i => ?_⟩
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact (hlt_eq i hij).2
      · exact hRjj
      · rw [hR'_upper hij]
        exact (hR_upper hij).symm
  apply Prod.ext
  · ext r j
    exact congrFun (congrArg WithLp.ofLp (hind j.val j.isLt).1) r
  · ext i j
    exact (hind j.val j.isLt).2 i

/-- In the unique QR decomposition `B = Q * R`, the diagonal entries are the Gram-Schmidt norms
`R i i = ‖b*_i‖` and the off-diagonal ratios are the Gram-Schmidt coefficients
`R i j / R i i = μ_{j, i}` (`main.tex:665`). -/
theorem qr_entries_eq_gramSchmidt {n m : ℕ} {B Q : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hli : LinearIndependent ℝ (matrixCols B))
    (hqr : IsQRDecomposition B Q R) :
    (∀ i : Fin m, R i i = ‖gramSchmidt ℝ (matrixCols B) i‖) ∧
      (∀ i j : Fin m, R i j / R i i = gramSchmidtCoeff ℝ (matrixCols B) j i) := by
  obtain ⟨⟨Q₀, R₀⟩, -, huniq⟩ := existsUnique_qrDecomposition B hli
  have heq : (Q, R) = (gramSchmidtQ B, gramSchmidtR B) :=
    (huniq (Q, R) hqr).trans (huniq _ (isQRDecomposition_gramSchmidt B hli)).symm
  have hR_eq : R = gramSchmidtR B := congrArg Prod.snd heq
  subst hR_eq
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have hpos : 0 < ‖gramSchmidt ℝ (matrixCols B) i‖ :=
      norm_pos_iff.mpr (gramSchmidt_ne_zero i hli)
    change inner ℝ (gramSchmidtNormed ℝ (matrixCols B) i) (matrixCols B i) =
      ‖gramSchmidt ℝ (matrixCols B) i‖
    simp only [gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real,
      inner_gramSchmidt_self_right, RCLike.ofReal_real_eq_id, id_eq]
    field_simp [hpos.ne']
  · have hpos : 0 < ‖gramSchmidt ℝ (matrixCols B) i‖ :=
      norm_pos_iff.mpr (gramSchmidt_ne_zero i hli)
    have hdiag : gramSchmidtR B i i = ‖gramSchmidt ℝ (matrixCols B) i‖ := by
      change inner ℝ (gramSchmidtNormed ℝ (matrixCols B) i) (matrixCols B i) =
        ‖gramSchmidt ℝ (matrixCols B) i‖
      simp only [gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real,
        inner_gramSchmidt_self_right, RCLike.ofReal_real_eq_id, id_eq]
      field_simp [hpos.ne']
    rw [hdiag]
    change inner ℝ (gramSchmidtNormed ℝ (matrixCols B) i) (matrixCols B j) /
        ‖gramSchmidt ℝ (matrixCols B) i‖ = gramSchmidtCoeff ℝ (matrixCols B) j i
    simp only [gramSchmidtNormed, gramSchmidtCoeff, inner_smul_left, RCLike.conj_to_real,
      RCLike.ofReal_real_eq_id, id_eq]
    field_simp [hpos.ne']

/-- Appendix A (`main.tex:665`): for any integer basis matrix `B ∈ ℤ^{n × m}`, every
Gram-Schmidt coefficient `μ_{j, i}` is rational (proved via `CslibFrontier`'s exact rational
Gram-Schmidt `Cslib.Algorithms.LatticeReduction.gramSchmidtRowsAux`). -/
theorem gramSchmidtCoeff_rat_of_int {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℤ) (j i : Fin m) :
    ∃ q : ℚ, gramSchmidtCoeff ℝ (matrixCols (B.map (Int.cast : ℤ → ℝ))) j i = (q : ℝ) := by
  let bq : Vector (Vector ℚ n) m := Vector.ofFn fun col => Vector.ofFn fun row => (B row col : ℚ)
  let G : Vector (Vector ℚ n) m := Cslib.Algorithms.LatticeReduction.gramSchmidtRowsAux bq m
  refine ⟨Cslib.Algorithms.LatticeReduction.projCoeff
    (fun row : Fin n => G[i][row]) (fun row : Fin n => bq[j][row]), ?_⟩
  rw [Cslib.Algorithms.LatticeReduction.cast_projCoeff]
  have hcol_eq : (fun l : Fin m => Cslib.Algorithms.LatticeReduction.ratToEuclidean
      fun k : Fin n => bq[l][k]) = matrixCols (B.map (Int.cast : ℤ → ℝ)) := by
    funext l
    ext k
    change (Cslib.Algorithms.LatticeReduction.ratToEuclidean fun k : Fin n => bq[l][k]) k = _
    rw [Cslib.Algorithms.LatticeReduction.ratToEuclidean_apply]
    simp [bq, matrixCols]
  have hG : Cslib.Algorithms.LatticeReduction.ratToEuclidean (fun row : Fin n => G[i][row]) =
      gramSchmidt ℝ (matrixCols (B.map (Int.cast : ℤ → ℝ))) i := by
    have hspec := Cslib.Algorithms.LatticeReduction.gramSchmidtRowsAux_spec bq m i i.isLt
    rw [hcol_eq] at hspec
    exact hspec
  have hbj : Cslib.Algorithms.LatticeReduction.ratToEuclidean (fun row : Fin n => bq[j][row]) =
      matrixCols (B.map (Int.cast : ℤ → ℝ)) j := by
    exact congrFun hcol_eq j
  rw [hG, hbj, gramSchmidtCoeff]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Definition A.2 (`main.tex:667-669`): for a linearly independent matrix `B ∈ ℝ^{n × m}` with
QR-decomposition `B = Q * R`, the columns of `B` are `δ`-LLL reduced
(`Cslib.Algorithms.LatticeReduction.IsReduced δ (matrixCols B)`) if and only if the size
condition `|R i j / R i i| ≤ 1/2` holds for all `i < j` and the Lovász condition
`δ R_{i,i}^2 ≤ R_{i,i+1}^2 + R_{i+1,i+1}^2` holds for all `i + 1 < m`. -/
theorem isReduced_iff_qr {n m : ℕ} {δ : ℝ} {B Q : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hli : LinearIndependent ℝ (matrixCols B))
    (hqr : IsQRDecomposition B Q R) :
    Cslib.Algorithms.LatticeReduction.IsReduced δ (matrixCols B) ↔
      (∀ i j : Fin m, i < j → |R i j / R i i| ≤ 1 / 2) ∧
      (∀ (i : Fin m) (h : i.val + 1 < m),
        δ * R i i ^ 2 ≤ R i ⟨i.val + 1, h⟩ ^ 2 + R ⟨i.val + 1, h⟩ ⟨i.val + 1, h⟩ ^ 2) := by
  obtain ⟨hdiag, hcoeff⟩ := qr_entries_eq_gramSchmidt hli hqr
  constructor
  · intro hred
    refine ⟨fun i j hij => ?_, fun i h => ?_⟩
    · rw [hcoeff i j]
      exact hred.sizeReduced j i hij
    · let j : Fin m := ⟨i.val + 1, h⟩
      have hij : i < j := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
      have hex := hred.exchange i j rfl
      rw [Cslib.Algorithms.LatticeReduction.ExchangeCondAt,
        Cslib.Algorithms.LatticeReduction.norm_sq_gramSchmidt_add_smul (matrixCols B) hij] at hex
      rw [← hdiag i, ← hdiag j, ← hcoeff i j] at hex
      have hpos : R i i ≠ 0 := (hqr.2.2.2 i).ne'
      have hmul : (R i j / R i i) ^ 2 * R i i ^ 2 = R i j ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hpos)]
      rw [hmul, add_comm] at hex
      exact hex
  · rintro ⟨hsize, hlov⟩
    refine ⟨fun j i hij => ?_, fun i j hj => ?_⟩
    · rw [← hcoeff i j]
      exact hsize i j hij
    · have hj_lt : i.val + 1 < m := hj ▸ j.isLt
      have hj_eq : j = ⟨i.val + 1, hj_lt⟩ := Fin.ext hj
      have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
      rw [Cslib.Algorithms.LatticeReduction.ExchangeCondAt,
        Cslib.Algorithms.LatticeReduction.norm_sq_gramSchmidt_add_smul (matrixCols B) hij,
        ← hdiag i, ← hdiag j, ← hcoeff i j]
      have hpos : R i i ≠ 0 := (hqr.2.2.2 i).ne'
      have hmul : (R i j / R i i) ^ 2 * R i i ^ 2 = R i j ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hpos)]
      rw [hmul, add_comm, hj_eq]
      exact hlov i hj_lt

/-! ### Appendix B: Relative density and Schnorr's assumption -/

/-- Appendix B, Equation (15) (`main.tex:684-688`): the relative density `rd(L)` of a
lattice `L ⊆ ℝ^n` (`n ≥ 1`), defined as `λ_1(L) / (√γ_n * (det L)^{1/n})`. -/
noncomputable def relativeDensity {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ZLattice.minimum L /
    (Real.sqrt (hermiteConstant n) * ZLattice.covolume L ^ ((1 : ℝ) / n))

/-- The relative density of any full-rank discrete lattice in `ℝ^n` (`n ≥ 1`) is positive. -/
theorem relativeDensity_pos {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < relativeDensity L := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hL : L ≠ ⊥ := by
    obtain ⟨v, hv, hv0, _⟩ := ZLattice.exists_ne_zero_mem_norm_le_sqrt_mul_covolume_rpow L
    exact (Submodule.ne_bot_iff L).mpr ⟨v, hv, hv0⟩
  have hnum : 0 < ZLattice.minimum L := ZLattice.minimum_pos hL
  have hden : 0 < Real.sqrt (hermiteConstant n) * ZLattice.covolume L ^ ((1 : ℝ) / n) :=
    mul_pos (Real.sqrt_pos.mpr (hermiteConstant_pos hn))
      (Real.rpow_pos_of_pos (ZLattice.covolume_pos L) _)
  exact div_pos hnum hden

/-- The relative density of any full-rank discrete lattice in `ℝ^n` (`n ≥ 1`) is at most `1`. -/
theorem relativeDensity_le_one {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    relativeDensity L ≤ 1 := by
  have hcov : 0 ≤ ZLattice.covolume L := (ZLattice.covolume_pos L).le
  have hden : 0 < Real.sqrt (hermiteConstant n) * ZLattice.covolume L ^ ((1 : ℝ) / n) :=
    mul_pos (Real.sqrt_pos.mpr (hermiteConstant_pos hn))
      (Real.rpow_pos_of_pos (ZLattice.covolume_pos L) _)
  rw [relativeDensity, div_le_one hden]
  have hsq : ZLattice.minimum L ^ 2 ≤
      (Real.sqrt (hermiteConstant n) * ZLattice.covolume L ^ ((1 : ℝ) / n)) ^ 2 := by
    have hpow : (ZLattice.covolume L ^ ((1 : ℝ) / n)) ^ 2 =
        ZLattice.covolume L ^ ((2 : ℝ) / n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcov]
      congr 1
      push_cast
      ring
    rw [mul_pow, Real.sq_sqrt (hermiteConstant_pos hn).le, hpow]
    exact minimum_sq_le_hermiteConstant hn L
  exact le_of_pow_le_pow_left₀ two_ne_zero hden.le hsq

/-- Appendix B, Equations (16)-(17) (`eq:relative-density-assumption`, `main.tex:690-698`):
for any full-rank discrete lattice `L ⊆ ℝ^n` (`n ≥ 1`) and any nonzero lattice vector `b₁ ∈ L`,
we have `λ_1(L) / ‖b₁‖ ≤ 1`, and Schnorr's relative-density hypothesis (Eq. 16) implies
`rd(L) ≤ (e * π / (2 * n))^{1/4}` (Eq. 17). -/
theorem relativeDensity_le_of_schnorr_assumption {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {b₁ : EuclideanSpace ℝ (Fin n)} (hb₁ : b₁ ∈ L) (hb₁0 : b₁ ≠ 0)
    (hschnorr : relativeDensity L ≤
      (Real.sqrt (Real.exp 1 * Real.pi / (2 * n)) * (ZLattice.minimum L / ‖b₁‖)) ^ ((1 : ℝ) / 2)) :
    ZLattice.minimum L / ‖b₁‖ ≤ 1 ∧
      relativeDensity L ≤ (Real.exp 1 * Real.pi / (2 * n)) ^ ((1 : ℝ) / 4) := by
  have hnorm_pos : 0 < ‖b₁‖ := norm_pos_iff.mpr hb₁0
  have hratio : ZLattice.minimum L / ‖b₁‖ ≤ 1 :=
    (div_le_one hnorm_pos).mpr (ZLattice.minimum_le_norm hb₁ hb₁0)
  have hconst_nonneg : 0 ≤ Real.exp 1 * Real.pi / (2 * n) := by positivity
  refine ⟨hratio, hschnorr.trans ?_⟩
  have hmul_le :
      Real.sqrt (Real.exp 1 * Real.pi / (2 * n)) * (ZLattice.minimum L / ‖b₁‖) ≤
        Real.sqrt (Real.exp 1 * Real.pi / (2 * n)) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg (Real.exp 1 * Real.pi / (2 * n)))
  have hinner_nonneg :
      0 ≤ Real.sqrt (Real.exp 1 * Real.pi / (2 * n)) * (ZLattice.minimum L / ‖b₁‖) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (ZLattice.minimum_nonneg L) hnorm_pos.le)
  calc
    (Real.sqrt (Real.exp 1 * Real.pi / (2 * n)) * (ZLattice.minimum L / ‖b₁‖)) ^ ((1 : ℝ) / 2)
      ≤ (Real.sqrt (Real.exp 1 * Real.pi / (2 * n))) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hinner_nonneg hmul_le (by norm_num)
    _ = ((Real.exp 1 * Real.pi / (2 * n)) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
    _ = (Real.exp 1 * Real.pi / (2 * n)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul hconst_nonneg]
        norm_num

/-! ### Non-degenerate witnesses and Section 4.1 Babai-loop note -/

/-- Non-degenerate 2D witness verifying `IsQRDecomposition`, `IsReduced`, and `IsCVPSolution`
on the sheared lattice generated by `B = !![2, 1; 0, 2]` with target `t = (2, 1)`. -/
theorem lattice_nonvacuity_witness_2d :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 2)
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    LinearIndependent ℝ (matrixCols B) ∧
      IsQRDecomposition B (1 : Matrix (Fin 2) (Fin 2) ℝ) B ∧
      Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) (matrixCols B) ∧
      IsCVPSolution (latticeOfMatrix B) t (matrixCols B 0) := by
  intro B t
  have hB_upper : B.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [B]
  have hB_pos : ∀ i : Fin 2, 0 < B i i := by
    intro i; fin_cases i <;> simp [B]
  have hqr : IsQRDecomposition B (1 : Matrix (Fin 2) (Fin 2) ℝ) B :=
    ⟨by simp, by simp, hB_upper, hB_pos⟩
  have hli : LinearIndependent ℝ (matrixCols B) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun (congrArg WithLp.ofLp hg) 0
    have h1 := congrFun (congrArg WithLp.ofLp hg) 1
    simp [Fin.sum_univ_two, B, matrixCols] at h0 h1
    intro i
    fin_cases i
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
  refine ⟨hli, hqr, ?_, ?_⟩
  · rw [isReduced_iff_qr hli hqr]
    refine ⟨fun i j hij => ?_, fun i h => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [B]
    · fin_cases i
      · simp [B]; norm_num
      · simp at h
  · rw [isCVPSolution_iff_forall_le]
    refine ⟨Submodule.subset_span ⟨0, rfl⟩, fun w hw => ?_⟩
    rw [mem_latticeOfMatrix_iff] at hw
    rcases hw with ⟨x, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have h0 : (∑ j : Fin 2, x j • matrixCols B j).ofLp 0 = 2 * (x 0 : ℝ) + (x 1 : ℝ) := by
      simp [Fin.sum_univ_two, B, matrixCols]; ring
    have h1 : (∑ j : Fin 2, x j • matrixCols B j).ofLp 1 = 2 * (x 1 : ℝ) := by
      simp [Fin.sum_univ_two, B, matrixCols]; ring
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [h0, h1]
    have ht0 : t.ofLp 0 = 2 := rfl
    have ht1 : t.ofLp 1 = 1 := rfl
    have hb0 : (matrixCols B 0).ofLp 0 = 2 := by simp [B]
    have hb1 : (matrixCols B 0).ofLp 1 = 0 := by simp [B]
    rw [ht0, ht1, hb0, hb1]
    have hx1 : (x 1 : ℝ) ≤ 0 ∨ 1 ≤ (x 1 : ℝ) := by
      rcases le_or_gt (x 1) 0 with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    rcases hx1 with hle | hge <;> nlinarith [sq_nonneg (2 * (x 0 : ℝ) + (x 1 : ℝ) - 2)]

/-- Formalization note witness for `main.tex:359`: computing Babai's Gram-Schmidt coefficients
against the un-updated target `t` (rather than the updated residual) fails the nearest-plane
condition `IsNearestPlane` on the non-orthogonal basis `d_0 = (1, 0)`, `d_1 = (1, 2)` and
target `t = (1, 2)`. -/
theorem unupdated_babai_fails_isNearestPlane :
    let d : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 2]]
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let c₀ : ℤ := round (inner ℝ (gramSchmidt ℝ d 0) t / ‖gramSchmidt ℝ d 0‖ ^ 2)
    let c₁ : ℤ := round (inner ℝ (gramSchmidt ℝ d 1) t / ‖gramSchmidt ℝ d 1‖ ^ 2)
    ¬ Cslib.Algorithms.LatticeReduction.IsNearestPlane d t (c₀ • d 0 + c₁ • d 1) := by
  intro d t c₀ c₁ hnp
  have hg0 : gramSchmidt ℝ d 0 = WithLp.toLp 2 ![1, 0] := by
    rw [← bot_eq_zero, gramSchmidt_bot]
    rfl
  have hg1 : gramSchmidt ℝ d 1 = WithLp.toLp 2 ![0, 2] := by
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
      (ι := Fin 2) ?_ ?_
    · have hsub : WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ) - d 1 = (-1 : ℝ) • d 0 := by
        ext i; fin_cases i <;> simp [d]
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
    · rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, hj, rfl⟩
        have hj0 : j = 0 := by fin_cases j <;> simp_all
        subst hj0
        simp [PiLp.inner_apply, Fin.sum_univ_two, d]
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro a x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hc0 : c₀ = 1 := by
    have hin : inner ℝ (gramSchmidt ℝ d 0) t = 1 := by
      rw [hg0]; simp [PiLp.inner_apply, Fin.sum_univ_two, t]
    have hno : ‖gramSchmidt ℝ d 0‖ ^ 2 = 1 := by
      rw [hg0, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    simp only [c₀, hin, hno, div_one]
    norm_num
  have hc1 : c₁ = 1 := by
    have hin : inner ℝ (gramSchmidt ℝ d 1) t = 4 := by
      rw [hg1]; simp [PiLp.inner_apply, Fin.sum_univ_two, t]; norm_num
    have hno : ‖gramSchmidt ℝ d 1‖ ^ 2 = 4 := by
      rw [hg1, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
    simp only [c₁, hin, hno, div_self (by norm_num : (4 : ℝ) ≠ 0)]
    norm_num
  have hbad := hnp.abs_inner_le 0
  rw [hc0, hc1, hg0] at hbad
  have hin_bad :
      inner ℝ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) (t - ((1 : ℤ) • d 0 + (1 : ℤ) • d 1)) =
        -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [t, d]
  have hno_bad : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [hin_bad, hno_bad] at hbad
  norm_num at hbad

end Papers.arxiv_2503_08403
