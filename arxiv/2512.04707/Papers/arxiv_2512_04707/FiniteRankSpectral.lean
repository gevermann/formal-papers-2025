module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04707.SpectralDecomposition
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Finite-Rank Octonionic Spectral Decomposition

This module formalizes Subsection 10.3 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.04707».IsRightOctClosedRange`,
  `Papers.«arxiv-2512.04707».rangeReSubmodule`, `Papers.«arxiv-2512.04707».IsFiniteRank`:
  Definition 10.4 specifying when `Ran T` is closed under right octonionic multiplication
  (`y ◃ p ∈ Ran T`) and has finite octonionic rank `dim_ℝ Re(Ran T) = n`.
- `Papers.«arxiv-2512.04707».octSMulLeft_mem_range_of_isRightOctClosedRange`,
  `Papers.«arxiv-2512.04707».reProj_mem_range_of_isRightOctClosedRange`,
  `Papers.«arxiv-2512.04707».rangeTensorEquiv`,
  `Papers.«arxiv-2512.04707».finrank_range_eq_eight_mul`: proves that whenever `Ran T` is a right
  `𝕆`-submodule with `dim_ℝ Re(Ran T) = n`, `Ran T` is closed under left `𝕆`-multiplication,
  satisfies `Re(Ran T) ⊗_ℝ 𝕆 ≃ₗ[ℝ] Ran T`, has real dimension `8 * n`, and makes `T` compact.
- `Papers.«arxiv-2512.04707».finiteRank_spectral_decomp`: repaired Theorem 10.5 proving that if a
  para-linear self-adjoint operator `T` has octonionic rank `n` and admits `n` unit-norm
  octonionically orthogonal slice strong eigenvectors `z : Fin n → H` with nonzero real
  eigenvalues `T (z k) = lam k • z k`, then `z` is weak associative orthonormal, octonionically
  spans `Ran T`, and `T = ∑ k : Fin n, lam k • sliceProj (z k) (hz_slice k)`.
- `Papers.«arxiv-2512.04707».finiteRank_spectral_decomp_distinct`: repaired Corollary 10.6 for `n`
  unit-norm slice strong eigenvectors with pairwise distinct nonzero real eigenvalues.
- `Papers.«arxiv-2512.04707».finiteRank_unnormalized_counterexample`,
  `Papers.«arxiv-2512.04707».finiteRank_zero_eigenvalue_counterexample`: Erratum #9b witnesses on
  `EuclideanOctSpace 2` showing that omitting either unit-norm normalization `‖z k‖ = 1` or
  `lam k ≠ 0` refutes both Theorem 10.5 and Corollary 10.6.
- `Papers.«arxiv-2512.04707».isFiniteRank_hermitianMat2Op`: non-vacuity check verifying that
  `hermitianMat2Op t s p` has octonionic rank `2` whenever `p ≠ 0` and `t * s ≠ ‖p‖ ^ 2`.

## Source correspondence (`arXiv:2512.04707v1`)

- Subsection 10.3 (`251103Oselfadjoint.tex:1884-1910`):
  - Definition 10.4 (`:1887-1889`): `IsRightOctClosedRange`, `rangeReSubmodule`, `IsFiniteRank`.
  - Theorem 10.5 (`:1891-1905`, `\label{thm:finite-rank}`): `finiteRank_spectral_decomp`.
  - Corollary 10.6 (`:1907-1909`): `finiteRank_spectral_decomp_distinct`.
- See `README.md#formalization-notes` for details on the omitted unit-norm and nonzero-eigenvalue
  hypotheses (`Erratum #9b`).
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped InnerProductSpace TensorProduct

section FiniteRankDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [OctBimodule H]

/-- The range of `T` is closed under right octonionic scalar multiplication (making `Ran T` a right
`𝕆`-submodule of `H`). -/
def IsRightOctClosedRange (T : ContinuousRightParaLinearMap H H) : Prop :=
  ∀ y ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H),
    ∀ p : DivisionOctonionReal, y ◃ p ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)

theorem isRightOctClosedRange_def (T : ContinuousRightParaLinearMap H H) :
    IsRightOctClosedRange T ↔
      ∀ y ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H),
        ∀ p : DivisionOctonionReal,
          y ◃ p ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) :=
  Iff.rfl

/-- Real-part submodule `Re(Ran T) = reSubmodule H ⊓ range T`. -/
def rangeReSubmodule (T : ContinuousRightParaLinearMap H H) : Submodule ℝ H :=
  reSubmodule H ⊓ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)

theorem mem_rangeReSubmodule_iff {T : ContinuousRightParaLinearMap H H} {y : H} :
    y ∈ rangeReSubmodule T ↔
      y ∈ reSubmodule H ∧ y ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) :=
  Iff.rfl

/-- Definition 10.4 (`251103Oselfadjoint.tex:1887-1889`): `T` has octonionic rank `n` if `Ran T`
is closed under right `𝕆`-multiplication, `Re(Ran T)` is finite-dimensional over `ℝ`, and
`Module.finrank ℝ (rangeReSubmodule T) = n`. -/
def IsFiniteRank (T : ContinuousRightParaLinearMap H H) (n : ℕ) : Prop :=
  IsRightOctClosedRange T ∧ FiniteDimensional ℝ (rangeReSubmodule T) ∧
    Module.finrank ℝ (rangeReSubmodule T) = n

theorem isFiniteRank_def (T : ContinuousRightParaLinearMap H H) (n : ℕ) :
    IsFiniteRank T n ↔
      IsRightOctClosedRange T ∧ FiniteDimensional ℝ (rangeReSubmodule T) ∧
        Module.finrank ℝ (rangeReSubmodule T) = n :=
  Iff.rfl

/-! ### Left-Action Closure and `dim_ℝ(Ran T) = 8 * dim_ℝ(Re(Ran T))` -/

private theorem kleinfeld_mem_of_right_closed (W : Submodule ℝ H)
    (hclosed : ∀ y ∈ W, ∀ p : DivisionOctonionReal, y ◃ p ∈ W)
    {a b c : DivisionOctonionReal} (x : H) (hx : x ∈ W) :
    x ◃ associator a b c - associator a b c ▹ x ∈ W := by
  have hrm : ∀ p q : DivisionOctonionReal, rightAssoc x p q ∈ W := fun p q ↦
    W.sub_mem (hclosed _ (hclosed x hx p) q) (hclosed x hx (p * q))
  have hlm : ∀ p q : DivisionOctonionReal, leftAssoc p q x ∈ W := fun p q ↦ by
    rw [leftAssoc_eq_rightAssoc]; exact hrm p q
  have hk := kleinfeld_octBimodule a b c x
  rw [← hk]
  exact W.add_mem (W.add_mem (hlm a (b * c)) (hlm b (c * a))) (hlm c (a * b))

private theorem octSMulLeft_mem_of_right_closed (W : Submodule ℝ H)
    (hclosed : ∀ y ∈ W, ∀ p : DivisionOctonionReal, y ◃ p ∈ W)
    {x : H} (hx : x ∈ W) (p : DivisionOctonionReal) :
    p ▹ x ∈ W := by
  have hcomm_assoc : ∀ a b c : DivisionOctonionReal,
      associator a b c ▹ x ∈ W := fun a b c ↦ by
    have hdiff := kleinfeld_mem_of_right_closed W hclosed x hx (a := a) (b := b) (c := c)
    have hr := hclosed x hx (associator a b c)
    have hneg := W.sub_mem hr hdiff
    simpa [sub_sub_cancel] using hneg
  have hsucc : ∀ k : Fin 7, octBasis k.succ ▹ x ∈ W := by
    intro k
    have h2 : ∀ {q a b c : DivisionOctonionReal},
        associator a b c = (-2 : ℝ) • q → q ▹ x ∈ W := fun {q a b c} ha ↦ by
      have hm := hcomm_assoc a b c
      rw [ha, octSMulLeft_smul_left] at hm
      simpa [smul_smul] using W.smul_mem (-2 : ℝ)⁻¹ hm
    rcases octBasis_mul_fano with ⟨f123, f145, f176, f246, f257, f347, f365⟩
    have r123 := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) f123
    have r145 := octBasis_fano_line_rels (i := 0) (j := 3) (k := 4) f145
    have r176 := octBasis_fano_line_rels (i := 0) (j := 6) (k := 5) f176
    have r246 := octBasis_fano_line_rels (i := 1) (j := 3) (k := 5) f246
    have r257 := octBasis_fano_line_rels (i := 1) (j := 4) (k := 6) f257
    have r347 := octBasis_fano_line_rels (i := 2) (j := 3) (k := 6) f347
    have r365 := octBasis_fano_line_rels (i := 2) (j := 5) (k := 4) f365
    have triad : ∀ {q a b c ab bc : DivisionOctonionReal},
        a * b = ab → b * c = bc → ab * c = -q → a * bc = q →
        associator a b c = (-2 : ℝ) • q := fun hab hbc habc ha_bc ↦ by
      rw [associator_apply, hab, hbc, habc, ha_bc, show (-2 : ℝ) = -(1 + 1) by norm_num,
        neg_smul, add_smul, one_smul]
      abel
    have triad_neg : ∀ {q a b c ab bc : DivisionOctonionReal},
        a * b = ab → b * c = bc → ab * c = q → a * bc = -q →
        (-2 : ℝ) • q = -associator a b c := fun hab hbc habc ha_bc ↦ by
      rw [associator_apply, hab, hbc, habc, ha_bc, show (-2 : ℝ) = -(1 + 1) by norm_num,
        neg_smul, add_smul, one_smul]
      abel
    fin_cases k
    · -- e₁ (k=0): a = e₂, b = e₄, c = e₇
      exact h2 (triad f246 r347.2.2.2.2 r176.2.2.2.1 r123.2.2.2.2)
    · -- e₂ (k=1): a = e₃, b = e₄, c = e₅
      exact h2 (triad f347 r145.2.2.2.2 r257.2.2.2.1 r123.2.2.1)
    · -- e₃ (k=2): a = e₁, b = e₄, c = e₆
      exact h2 (triad f145 r246.2.2.2.2 r365.2.2.2.1 f123)
    · -- e₄ (k=3): a = e₅, b = e₇, c = e₆
      exact h2 (triad r257.2.2.2.2 r176.2.2.2.2 r246.2.1 r145.2.2.1)
    · -- e₅ (k=4): a = e₁, b = e₇, c = e₃
      exact h2 (triad f176 r347.2.2.1 r365.1 f145)
    · -- e₆ (k=5): a = e₁, b = e₂, c = e₅
      exact h2 (triad f123 f257 r365.2.1 f176)
    · -- e₇ (k=6): a = e₂, b = e₃, c = e₆
      exact h2 (triad r123.2.2.2.2 f365 r176.2.1 f257)
  rw [oct_eq_sum_octBasis p, Fin.sum_univ_succ, octBasis_zero, star_one, mul_one, map_add,
    map_sum, LinearMap.add_apply, LinearMap.sum_apply, octSMulLeft_smul_left, octSMulLeft_one]
  refine W.add_mem (W.smul_mem _ hx) (W.sum_mem fun k _ ↦ ?_)
  rw [octSMulLeft_smul_left]
  exact W.smul_mem _ (hsucc k)

/-- If `Ran T` is closed under right `𝕆`-multiplication, then `Ran T` is also closed under left
`𝕆`-multiplication (`p ▹ y ∈ Ran T`). -/
theorem octSMulLeft_mem_range_of_isRightOctClosedRange
    {T : ContinuousRightParaLinearMap H H} (hclosed : IsRightOctClosedRange T)
    {y : H} (hy : y ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H))
    (p : DivisionOctonionReal) :
    p ▹ y ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) :=
  octSMulLeft_mem_of_right_closed (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H))
    hclosed hy p

/-- If `Ran T` is closed under right `𝕆`-multiplication, then `reProj y ∈ rangeReSubmodule T` for
every `y ∈ Ran T`. -/
theorem reProj_mem_rangeReSubmodule_of_isRightOctClosedRange
    {T : ContinuousRightParaLinearMap H H} (hclosed : IsRightOctClosedRange T)
    {y : H} (hy : y ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)) :
    reProj y ∈ rangeReSubmodule T := by
  refine ⟨reProj_mem y, ?_⟩
  rw [reProj_eq_formula]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hy)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_))
  exact hclosed _ (octSMulLeft_mem_range_of_isRightOctClosedRange hclosed hy _) _

/-- Canonical `ℝ`-linear isomorphism `rangeReSubmodule T ⊗[ℝ] DivisionOctonionReal ≃ₗ[ℝ] range T`
whenever `Ran T` is closed under right `𝕆`-multiplication. -/
noncomputable def rangeTensorEquiv {T : ContinuousRightParaLinearMap H H}
    (hclosed : IsRightOctClosedRange T) :
    (rangeReSubmodule T ⊗[ℝ] DivisionOctonionReal) ≃ₗ[ℝ]
      LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) :=
  let R := LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)
  let fwd : (rangeReSubmodule T ⊗[ℝ] DivisionOctonionReal) →ₗ[ℝ] R :=
    TensorProduct.lift
      { toFun u :=
          { toFun p := ⟨(u : H) ◃ p, hclosed u.1 u.2.2 p⟩
            map_add' p q := Subtype.ext (octSMulRight_add_right u.1 p q)
            map_smul' r p := Subtype.ext (octSMulRight_smul_right r u.1 p) }
        map_add' u v := LinearMap.ext fun p ↦ Subtype.ext (octSMulRight_add_left u.1 v.1 p)
        map_smul' r u := LinearMap.ext fun p ↦ Subtype.ext (octSMulRight_smul_left r u.1 p) }
  let bwd : R →ₗ[ℝ] (rangeReSubmodule T ⊗[ℝ] DivisionOctonionReal) :=
    { toFun y := ∑ j : Fin 8,
        ⟨reProj (y.1 ◃ star (octBasis j)),
          reProj_mem_rangeReSubmodule_of_isRightOctClosedRange hclosed
            (hclosed y.1 y.2 (star (octBasis j)))⟩ ⊗ₜ[ℝ] octBasis j
      map_add' x y := by
        simp only [Submodule.coe_add, map_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← TensorProduct.add_tmul]
        congr 1
        ext
        simp
      map_smul' r x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have htm :
            (⟨reProj (((r • x : R) : H) ◃ star (octBasis j)),
                reProj_mem_rangeReSubmodule_of_isRightOctClosedRange hclosed
                  (hclosed ((r • x : R) : H) (r • x).2 (star (octBasis j)))⟩ :
                rangeReSubmodule T) =
              r • ⟨reProj (x.1 ◃ star (octBasis j)),
                reProj_mem_rangeReSubmodule_of_isRightOctClosedRange hclosed
                  (hclosed x.1 x.2 (star (octBasis j)))⟩ := Subtype.ext <| by
          simp [SetLike.val_smul]
        change _ ⊗ₜ[ℝ] octBasis j = (RingHom.id ℝ) r • _
        rw [htm, RingHom.id_apply, TensorProduct.smul_tmul'] }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, TensorProduct.lift.tmul, Submodule.coe_sum]
      exact (eq_sum_reProj_octBasis y.1).symm)
    (TensorProduct.ext' fun u p ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk,
        AddHom.coe_mk, TensorProduct.lift.tmul]
      have hterm : ∀ j : Fin 8,
          (⟨reProj (((u : H) ◃ p) ◃ star (octBasis j)),
              reProj_mem_rangeReSubmodule_of_isRightOctClosedRange hclosed
                (hclosed _ (hclosed u.1 u.2.2 p) (star (octBasis j)))⟩ :
              rangeReSubmodule T) =
            octRe (p * star (octBasis j)) • u := fun j ↦ Subtype.ext <| by
        change reProj (((u : H) ◃ p) ◃ star (octBasis j)) = octRe (p * star (octBasis j)) • u.1
        rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule u.2.1 p (star (octBasis j))),
          reProj_octSMulRight_of_mem u.2.1]
      simp only [hterm, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
      rw [← oct_eq_sum_octBasis p])

/-- Real-dimension identity `dim_ℝ(Ran T) = 8 * n` for any operator of octonionic rank `n`. -/
theorem finrank_range_eq_eight_mul {T : ContinuousRightParaLinearMap H H} {n : ℕ}
    (hT : IsFiniteRank T n) :
    FiniteDimensional ℝ (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)) ∧
      Module.finrank ℝ (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)) = 8 * n := by
  have : FiniteDimensional ℝ (rangeReSubmodule T) := hT.2.1
  let bRe := Module.finBasis ℝ (rangeReSubmodule T)
  have : Module.Finite ℝ (rangeReSubmodule T ⊗[ℝ] DivisionOctonionReal) :=
    Module.Finite.of_basis (bRe.tensorProduct octOrthonormalBasis.toBasis)
  have h8 : Module.finrank ℝ DivisionOctonionReal = 8 := by
    rw [DivisionOctonionReal.linearIsometryEquivTuple.toLinearEquiv.finrank_eq,
      finrank_euclideanSpace_fin]
  have e := rangeTensorEquiv hT.1
  have hfd : FiniteDimensional ℝ (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)) :=
    e.finiteDimensional
  have hrank :
      Module.finrank ℝ (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)) = 8 * n := by
    rw [← e.finrank_eq, Module.finrank_tensorProduct, hT.2.2, h8, mul_comm]
  exact ⟨hfd, hrank⟩

/-- Every operator `T` with finite octonionic rank `IsFiniteRank T n` is compact. -/
theorem IsFiniteRank.isCompactOperator {T : ContinuousRightParaLinearMap H H} {n : ℕ}
    (hT : IsFiniteRank T n) :
    IsCompactOperator T.toContinuousLinearMap := by
  have : FiniteDimensional ℝ (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)) :=
    (finrank_range_eq_eight_mul hT).1
  exact LinearMap.HasFiniteRange.isCompactOperator
    (T := T.toContinuousLinearMap)
    (LinearMap.hasFiniteRange_iff_range.mpr
      ((Submodule.fg_iff_finiteDimensional _).mpr inferInstance))

end FiniteRankDefs

/-! ### Subsection 10.3: Repaired Theorem 10.5 & Corollary 10.6 -/

section FiniteRankSpectralTheorem

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isWeakAssocOrthonormal_of_fin_eigenpairs
    {n : ℕ} {z : Fin n → H}
    (hz_slice : ∀ k, z k ∈ sliceCone H) (hz_norm : ∀ k, ‖z k‖ = 1)
    (hz_orth : Pairwise fun j k ↦ octInner (z j) (z k) = 0) :
    IsWeakAssocOrthonormal z := by
  rw [isWeakAssocOrthonormal_iff, isOctOrthonormal_def]
  refine ⟨⟨hz_norm, hz_orth⟩, fun p j k hjk ↦ ?_⟩
  exact octInnerAssoc_eq_zero_of_mem_sliceCone_ortho (hz_slice j) (hz_slice k) (hz_orth hjk) p

omit [CompleteSpace H] in
private theorem octSpan_range_eq_top_of_finrank
    {T : ContinuousRightParaLinearMap H H} {n : ℕ}
    (hT_fin : IsFiniteRank T n)
    {z : Fin n → H} (hz_wao : IsWeakAssocOrthonormal z)
    {lam : Fin n → ℝ} (hz_eig : ∀ k, T (z k) = lam k • z k) (hlam_ne : ∀ k, lam k ≠ 0) :
    octSpan z = LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) := by
  have hz_in_ran : ∀ k, z k ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) := fun k ↦
    ⟨(lam k)⁻¹ • z k, by
      change T ((lam k)⁻¹ • z k) = z k
      rw [map_smul, hz_eig k, smul_smul, inv_mul_cancel₀ (hlam_ne k), one_smul]⟩
  have hle : octSpan z ≤ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) := by
    rw [octSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, p, rfl⟩
    exact hT_fin.1 (z k) (hz_in_ran k) p
  obtain ⟨hfd, hdim⟩ := finrank_range_eq_eight_mul hT_fin
  have : FiniteDimensional ℝ (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H)) := hfd
  have hli : LinearIndependent ℝ (fun q : Fin n × Fin 8 ↦ z q.1 ◃ octBasis q.2) :=
    (orthonormal_real_of_isWeakAssocOrthonormal hz_wao).linearIndependent
  have hdim_span : Module.finrank ℝ (octSpan z) = 8 * n := by
    rw [octSpan_eq_span_octBasis, finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, mul_comm]
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_span, hdim])

private theorem ker_orthogonal_range_of_isParaSelfAdjoint
    {T : ContinuousRightParaLinearMap H H} (hT_sa : IsParaSelfAdjoint T) :
    (LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H))ᗮ =
      LinearMap.ker (T.toContinuousLinearMap : H →ₗ[ℝ] H) := by
  ext x
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
  constructor
  · intro hx
    refine ext_inner_left ℝ fun y ↦ ?_
    have hy : T y ∈ LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) := ⟨y, rfl⟩
    change ⟪y, T x⟫_ℝ = ⟪y, 0⟫_ℝ
    rw [← isParaSelfAdjoint_iff_real_inner_eq.mp hT_sa y x]
    exact (hx (T y) hy).trans (inner_zero_right y).symm
  · rintro hx _ ⟨y, rfl⟩
    change ⟪T y, x⟫_ℝ = 0
    rw [isParaSelfAdjoint_iff_real_inner_eq.mp hT_sa y x]
    change ⟪y, (T.toContinuousLinearMap : H →ₗ[ℝ] H) x⟫_ℝ = 0
    rw [hx, inner_zero_right]

/-- **Theorem 10.5** (`251103Oselfadjoint.tex:1891-1905`, `\label{thm:finite-rank}`, repaired
with unit-norm and nonzero-eigenvalue conditions per Erratum #9b):
Let `T` be a para-linear self-adjoint operator on a complete Hilbert `𝕆`-bimodule `H` of
octonionic rank `n` (`IsFiniteRank T n`). If `z : Fin n → H` is an octonionically orthonormal
family of slice strong eigenvectors (`z k ∈ sliceCone H`, `‖z k‖ = 1`,
`Pairwise (fun j k ↦ octInner (z j) (z k) = 0)`) with nonzero real eigenvalues
(`T (z k) = lam k • z k`, `lam k ≠ 0`), then:
1. `z` is weak associative orthonormal and `octSpan z = range T`;
2. `T = ∑ k : Fin n, lam k • sliceProj (z k) (hz_slice k)`. -/
theorem finiteRank_spectral_decomp (T : ContinuousRightParaLinearMap H H)
    (hT_sa : IsParaSelfAdjoint T) {n : ℕ} (hT_fin : IsFiniteRank T n)
    {z : Fin n → H} (hz_slice : ∀ k, z k ∈ sliceCone H) (hz_norm : ∀ k, ‖z k‖ = 1)
    (hz_orth : Pairwise fun j k ↦ octInner (z j) (z k) = 0)
    {lam : Fin n → ℝ} (hz_eig : ∀ k, T (z k) = lam k • z k) (hlam_ne : ∀ k, lam k ≠ 0) :
    IsWeakAssocOrthonormal z ∧
      octSpan z = LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) ∧
      T = ∑ k : Fin n, lam k • sliceProj (z k) (hz_slice k) := by
  have hz_wao : IsWeakAssocOrthonormal z :=
    isWeakAssocOrthonormal_of_fin_eigenpairs hz_slice hz_norm hz_orth
  have hspan : octSpan z = LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) :=
    octSpan_range_eq_top_of_finrank hT_fin hz_wao hz_eig hlam_ne
  have hT_z : ∀ (k : Fin n) {u : H}, u ∈ reSubmodule H →
      T (sliceProj (z k) (hz_slice k) u) = lam k • sliceProj (z k) (hz_slice k) u := by
    intro k u hu
    have hpair : IsStrongEigenpair T (z k) (lam k • (1 : DivisionOctonionReal)) :=
      (isStrongEigenpair_iff).mpr
        ⟨hz_slice k, hz_wao.isOctOrthonormal.ne_zero k, by rw [hz_eig k, octSMulRight_smul_one]⟩
    have hcomm := congr_arg (fun S : ContinuousRightParaLinearMap H H ↦ S u)
      (hT_sa.regComp_sliceProj_eq_smul hpair)
    simpa [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      octRe_smul_one] using hcomm
  have hT_eq : T = ∑ k : Fin n, lam k • sliceProj (z k) (hz_slice k) := by
    refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
    let s : H := ∑ k : Fin n, sliceProj (z k) (hz_slice k) u
    have hs_inner : ∀ q : Fin n × Fin 8, ⟪z q.1 ◃ octBasis q.2, u - s⟫_ℝ = 0 := by
      rintro ⟨k, j⟩
      rw [inner_sub_right, sub_eq_zero]
      change ⟪z k ◃ octBasis j, u⟫_ℝ =
        ⟪z k ◃ octBasis j, ∑ m : Fin n, sliceProj (z m) (hz_slice m) u⟫_ℝ
      rw [inner_sum]
      have hterm : ∀ m : Fin n,
          ⟪z k ◃ octBasis j, sliceProj (z m) (hz_slice m) u⟫_ℝ =
            if m = k then ⟪z k ◃ octBasis j, u⟫_ℝ else 0 := fun m ↦ by
        rw [sliceProj_apply]
        have horth := orthonormal_real_of_isWeakAssocOrthonormal hz_wao
        rw [← sum_real_inner_octBasis_smul (z m) u, inner_sum]
        split_ifs with hmk
        · subst hmk
          have ht : ∀ l : Fin 8,
              ⟪z m ◃ octBasis j, ⟪z m ◃ octBasis l, u⟫_ℝ • (z m ◃ octBasis l)⟫_ℝ =
                if l = j then ⟪z m ◃ octBasis j, u⟫_ℝ else 0 := fun l ↦ by
            rw [real_inner_smul_right]
            split_ifs with hlj
            · subst hlj
              have h1 := horth.1 (m, l)
              dsimp only at h1
              rw [real_inner_self_eq_norm_sq, h1, one_pow, mul_one]
            · have h2 : ⟪z m ◃ octBasis j, z m ◃ octBasis l⟫_ℝ = 0 :=
                horth.2 (i := (m, j)) (j := (m, l)) (fun h ↦ hlj (Prod.ext_iff.mp h).2.symm)
              rw [h2, mul_zero]
          simp [ht]
        · refine Finset.sum_eq_zero fun l _ ↦ ?_
          have h2 : ⟪z k ◃ octBasis j, z m ◃ octBasis l⟫_ℝ = 0 :=
            horth.2 (i := (k, j)) (j := (m, l)) (fun h ↦ hmk (Prod.ext_iff.mp h).1.symm)
          rw [real_inner_smul_right, h2, mul_zero]
      rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq']
      simp
    have hdiff_ker : u - s ∈ LinearMap.ker (T.toContinuousLinearMap : H →ₗ[ℝ] H) := by
      rw [← ker_orthogonal_range_of_isParaSelfAdjoint hT_sa, ← hspan, octSpan_eq_span_octBasis,
        Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.span_induction
        (fun x hx ↦ by
          rcases hx with ⟨q, rfl⟩
          exact hs_inner q)
        (inner_zero_left _)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero])
        hy
    have hTu_eq_s : T u = T s := by
      have h0 : (T.toContinuousLinearMap : H →ₗ[ℝ] H) (u - s) = 0 := hdiff_ker
      change T (u - s) = 0 at h0
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hsum_eval : (∑ k : Fin n, lam k • sliceProj (z k) (hz_slice k)) u =
        ∑ k : Fin n, lam k • sliceProj (z k) (hz_slice k) u := by
      let ev : ContinuousRightParaLinearMap H H →+ H :=
        { toFun S := S u
          map_zero' := rfl
          map_add' _ _ := rfl }
      exact map_sum ev _ Finset.univ
    rw [hTu_eq_s]
    dsimp only [s]
    rw [map_sum, hsum_eval]
    exact Finset.sum_congr rfl fun k _ ↦ hT_z k hu
  exact ⟨hz_wao, hspan, hT_eq⟩

/-- **Corollary 10.6** (`251103Oselfadjoint.tex:1907-1909`, repaired with unit-norm and
nonzero-eigenvalue conditions per Erratum #9b):
if `T` is para-linear self-adjoint of octonionic rank `n` and admits `n` unit-norm slice strong
eigenvectors `z : Fin n → H` with pairwise distinct nonzero real eigenvalues `lam : Fin n → ℝ`,
then `T = ∑ k : Fin n, lam k • sliceProj (z k) (hz_slice k)`. -/
theorem finiteRank_spectral_decomp_distinct (T : ContinuousRightParaLinearMap H H)
    (hT_sa : IsParaSelfAdjoint T) {n : ℕ} (hT_fin : IsFiniteRank T n)
    {z : Fin n → H} (hz_slice : ∀ k, z k ∈ sliceCone H) (hz_norm : ∀ k, ‖z k‖ = 1)
    {lam : Fin n → ℝ} (hz_eig : ∀ k, T (z k) = lam k • z k)
    (hlam_ne : ∀ k, lam k ≠ 0) (hlam_inj : Function.Injective lam) :
    IsWeakAssocOrthonormal z ∧
      octSpan z = LinearMap.range (T.toContinuousLinearMap : H →ₗ[ℝ] H) ∧
      T = ∑ k : Fin n, lam k • sliceProj (z k) (hz_slice k) := by
  have hz_ne : ∀ k, z k ≠ 0 := fun k hk ↦ by
    have hn := hz_norm k; rw [hk, norm_zero] at hn; exact zero_ne_one hn
  have hpair : ∀ k, IsStrongEigenpair T (z k) (lam k • (1 : DivisionOctonionReal)) := fun k ↦
    (isStrongEigenpair_iff).mpr ⟨hz_slice k, hz_ne k, by rw [hz_eig k, octSMulRight_smul_one]⟩
  have hz_orth : Pairwise fun j k ↦ octInner (z j) (z k) = 0 := by
    intro j k hjk
    refine eigenpair_octInner_eq_zero hT_sa (hpair j) (hpair k) ?_
    intro heq
    have hre := congr_arg octRe heq
    rw [octRe_smul_one, octRe_smul_one] at hre
    exact hjk (hlam_inj hre)
  exact finiteRank_spectral_decomp T hT_sa hT_fin hz_slice hz_norm hz_orth hz_eig hlam_ne

end FiniteRankSpectralTheorem

/-! ### Erratum #9b Counterexamples & `hermitianMat2Op` Finite-Rank Check -/

section Erratum9bAndExamples

private theorem isFiniteRank_diag10 :
    let z₀ : EuclideanOctSpace 2 := WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]
    have hz₀ : z₀ ∈ sliceCone (EuclideanOctSpace 2) :=
      reSubmodule_subset_sliceCone ((piLp2_mem_reSubmodule_iff).mpr fun i ↦ by
        fin_cases i
        · exact one_mem_reSubmodule_oct
        · exact zero_mem _)
    let T := sliceProj z₀ hz₀
    IsParaSelfAdjoint T ∧ IsFiniteRank T 1 ∧
      ∀ x : EuclideanOctSpace 2, T x = WithLp.toLp 2 ![x 0, 0] := by
  intro z₀ hz₀ T
  have hT_eq : ∀ x : EuclideanOctSpace 2, T x = WithLp.toLp 2 ![x 0, 0] := fun x ↦ by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;>
      simp [T, sliceProj_apply, z₀, piLp2_octSMulRight_apply, octInner_piLp2_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hclosed : IsRightOctClosedRange T := by
    intro y hy p
    rcases hy with ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 ![x 0 * p, 0], ?_⟩
    change T (WithLp.toLp 2 ![x 0 * p, 0]) = (T x) ◃ p
    rw [hT_eq, hT_eq]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [piLp2_octSMulRight_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hre_ran : rangeReSubmodule T =
      Submodule.span ℝ ({(WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0] :
        EuclideanOctSpace 2)} : Set (EuclideanOctSpace 2)) := by
    apply le_antisymm
    · rintro y ⟨hy_re, x, hx⟩
      have hy_val : y = WithLp.toLp 2 ![x 0, 0] := by rw [← hx]; exact hT_eq x
      have hy0_re : y 0 ∈ reSubmodule DivisionOctonionReal :=
        piLp2_mem_reSubmodule_iff.mp hy_re 0
      obtain ⟨r, hr⟩ := mem_reSubmodule_oct_iff_exists_smul_one.mp hy0_re
      rw [Submodule.mem_span_singleton]
      refine ⟨r, PiLp.ext fun i ↦ ?_⟩
      fin_cases i
      · simp [← hr]
      · have hy1 : y 1 = 0 := by rw [hy_val]; rfl
        simp [hy1]
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      refine ⟨(piLp2_mem_reSubmodule_iff).mpr fun i ↦ ?_, z₀, ?_⟩
      · fin_cases i
        · exact one_mem_reSubmodule_oct
        · exact zero_mem _
      · change T z₀ = z₀
        rw [hT_eq]
        rfl
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun w : EuclideanOctSpace 2 ↦ w 0) h0
    simp only [z₀, Matrix.cons_val_zero, WithLp.ofLp_zero, Pi.zero_apply] at hc
    have hre := congr_arg octRe hc
    rw [octRe_one, map_zero] at hre
    exact one_ne_zero hre
  have hfin_dim : Module.finrank ℝ (rangeReSubmodule T) = 1 := by
    rw [hre_ran, finrank_span_singleton hz₀_ne]
  exact ⟨isParaSelfAdjoint_sliceProj z₀ hz₀,
    ⟨hclosed, (hre_ran ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)), hfin_dim⟩,
    hT_eq⟩

/-- **Erratum #9b(1) counterexample (`251103Oselfadjoint.tex:1893,1908`)**:
on `EuclideanOctSpace 2`, `T = P_{e_0}` (`diag(1, 0)`) is para-linear self-adjoint of octonionic
rank `1`, and `z = (2, 0) ∈ ℂ(𝕆^2) \ {0}` is a `1`-family of strong eigenvectors (`T z = 1 • z`,
pairwise orthogonal and distinct eigenvalues vacuously for `Fin 1`), yet `1 • P_z = 4 • T ≠ T`
because `‖z‖ = 2 ≠ 1`. -/
theorem finiteRank_unnormalized_counterexample :
    let z₀ : EuclideanOctSpace 2 := WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]
    let z : EuclideanOctSpace 2 := (2 : ℝ) • z₀
    ∃ (hz₀ : z₀ ∈ sliceCone (EuclideanOctSpace 2)) (hz : z ∈ sliceCone (EuclideanOctSpace 2)),
      let T := sliceProj z₀ hz₀
      IsParaSelfAdjoint T ∧ IsFiniteRank T 1 ∧
        IsStrongEigenpair T z 1 ∧ T z = (1 : ℝ) • z ∧
        (1 : ℝ) • sliceProj z hz ≠ T := by
  intro z₀ z
  have hz₀ : z₀ ∈ sliceCone (EuclideanOctSpace 2) :=
    reSubmodule_subset_sliceCone ((piLp2_mem_reSubmodule_iff).mpr fun i ↦ by
      fin_cases i
      · exact one_mem_reSubmodule_oct
      · exact zero_mem _)
  have hz : z ∈ sliceCone (EuclideanOctSpace 2) := smul_mem_sliceCone 2 hz₀
  obtain ⟨hsa, hfin, _⟩ := isFiniteRank_diag10
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [norm_eq_sqrt_octRe_octInner, octInner_piLp2_apply, Fin.sum_univ_two]
    simp [z₀]
  have hz₀_eig : IsStrongEigenpair (sliceProj z₀ hz₀) z₀ 1 :=
    (isStrongEigenpair_iff).mpr
      ⟨hz₀, fun h0 ↦ by have hn := hz₀_norm; rw [h0, norm_zero] at hn; exact zero_ne_one hn,
        by rw [octSMulRight_one, sliceProj_apply_of_norm_eq_one hz₀ hz₀_norm]⟩
  have hz_eig : IsStrongEigenpair (sliceProj z₀ hz₀) z 1 := hz₀_eig.smul two_ne_zero
  have hTz : sliceProj z₀ hz₀ z = (1 : ℝ) • z := by
    have h := hz_eig.map_eq
    rw [octSMulRight_one] at h
    rw [one_smul]
    exact h
  refine ⟨hz₀, hz, hsa, hfin, hz_eig, hTz, fun heq ↦ ?_⟩
  have hnorm := congr_arg norm heq
  have hz_norm : ‖z‖ = 2 := by
    rw [show z = (2 : ℝ) • z₀ from rfl, norm_smul, Real.norm_of_nonneg (by norm_num),
      hz₀_norm, mul_one]
  rw [one_smul, norm_sliceProj, norm_sliceProj, hz₀_norm, one_pow, hz_norm] at hnorm
  norm_num at hnorm

/-- **Erratum #9b(2) counterexample (`251103Oselfadjoint.tex:1893,1908`)**:
on `EuclideanOctSpace 2`, `T = P_{e_0}` (`diag(1, 0)`) is para-linear self-adjoint of octonionic
rank `1`, and `z = (0, 1) ∈ ℂ(𝕆^2)` is a unit strong eigenvector (`‖z‖ = 1`, `T z = 0 • z`,
pairwise orthogonal and distinct eigenvalues vacuously for `Fin 1`), yet `0 • P_z = 0 ≠ T`
because `λ = 0`. -/
theorem finiteRank_zero_eigenvalue_counterexample :
    let z₀ : EuclideanOctSpace 2 := WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]
    let z : EuclideanOctSpace 2 := WithLp.toLp 2 ![0, (1 : DivisionOctonionReal)]
    ∃ (hz₀ : z₀ ∈ sliceCone (EuclideanOctSpace 2)) (hz : z ∈ sliceCone (EuclideanOctSpace 2)),
      let T := sliceProj z₀ hz₀
      IsParaSelfAdjoint T ∧ IsFiniteRank T 1 ∧
        ‖z‖ = 1 ∧ IsStrongEigenpair T z 0 ∧ T z = (0 : ℝ) • z ∧
        (0 : ℝ) • sliceProj z hz ≠ T := by
  intro z₀ z
  have hz₀ : z₀ ∈ sliceCone (EuclideanOctSpace 2) :=
    reSubmodule_subset_sliceCone ((piLp2_mem_reSubmodule_iff).mpr fun i ↦ by
      fin_cases i
      · exact one_mem_reSubmodule_oct
      · exact zero_mem _)
  have hz : z ∈ sliceCone (EuclideanOctSpace 2) :=
    reSubmodule_subset_sliceCone ((piLp2_mem_reSubmodule_iff).mpr fun i ↦ by
      fin_cases i
      · exact zero_mem _
      · exact one_mem_reSubmodule_oct)
  obtain ⟨hsa, hfin, hT_eq⟩ := isFiniteRank_diag10
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_eq_sqrt_octRe_octInner, octInner_piLp2_apply, Fin.sum_univ_two]
    simp [z]
  have hTz : sliceProj z₀ hz₀ z = 0 := by
    rw [hT_eq]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> rfl
  have hz_eig : IsStrongEigenpair (sliceProj z₀ hz₀) z 0 :=
    (isStrongEigenpair_iff).mpr
      ⟨hz, fun h0 ↦ by have hn := hz_norm; rw [h0, norm_zero] at hn; exact zero_ne_one hn,
        by rw [hTz, octSMulRight_zero_right]⟩
  refine ⟨hz₀, hz, hsa, hfin, hz_norm, hz_eig, by simp [hTz], fun heq ↦ ?_⟩
  rw [zero_smul] at heq
  have hnorm := congr_arg norm heq.symm
  rw [norm_sliceProj, norm_zero, show ‖z₀‖ = 1 by
    rw [norm_eq_sqrt_octRe_octInner, octInner_piLp2_apply, Fin.sum_univ_two]; simp [z₀]] at hnorm
  norm_num at hnorm

/-- Non-vacuity check on `EuclideanOctSpace 2`: whenever `p ≠ 0` and `t * s ≠ ‖p‖ ^ 2`,
`hermitianMat2Op t s p` has octonionic rank `2` (`IsFiniteRank (hermitianMat2Op t s p) 2`) and
satisfies `finiteRank_spectral_decomp_distinct` on its normalized strong eigenvectors `u₊, u₋`,
recovering `hermitianMat2Op t s p = λ₊ • P_{u₊} + λ₋ • P_{u₋}`. -/
theorem isFiniteRank_hermitianMat2Op (t s : ℝ) {p : DivisionOctonionReal} (hp : p ≠ 0)
    (hdet : t * s ≠ ‖p‖ ^ 2) :
    IsFiniteRank (hermitianMat2Op t s p) 2 ∧
      ∃ (uPlus uMinus : EuclideanOctSpace 2)
        (huP : uPlus ∈ sliceCone (EuclideanOctSpace 2))
        (huM : uMinus ∈ sliceCone (EuclideanOctSpace 2)),
        ‖uPlus‖ = 1 ∧ ‖uMinus‖ = 1 ∧
        hermitianMat2Op t s p =
          hermitianMat2EigenvalPlus t s p • sliceProj uPlus huP +
            hermitianMat2EigenvalMinus t s p • sliceProj uMinus huM := by
  set zPlus := hermitianMat2EigenvectorPlus t s p
  set zMinus := hermitianMat2EigenvectorMinus t s p
  set rPlus := hermitianMat2EigenvalPlus t s p
  set rMinus := hermitianMat2EigenvalMinus t s p
  have hPlus := isStrongEigenpair_hermitianMat2Op_plus t s hp
    (sliceUnitOfOct_mem_unitImaginarySphere p) (oct_mem_span_one_sliceUnitOfOct p)
  have hMinus := isStrongEigenpair_hermitianMat2Op_minus t s hp
    (sliceUnitOfOct_mem_unitImaginarySphere p) (oct_mem_span_one_sliceUnitOfOct p)
  let uPlus : EuclideanOctSpace 2 := ‖zPlus‖⁻¹ • zPlus
  let uMinus : EuclideanOctSpace 2 := ‖zMinus‖⁻¹ • zMinus
  have huPlus_eig := hPlus.2.norm_inv_smul.1
  have huMinus_eig := hMinus.2.norm_inv_smul.1
  have huPlus_norm : ‖uPlus‖ = 1 := hPlus.2.norm_inv_smul.2
  have huMinus_norm : ‖uMinus‖ = 1 := hMinus.2.norm_inv_smul.2
  have hlt : rMinus < rPlus := hermitianMat2EigenvalMinus_lt_plus t s hp
  have hr_prod : rPlus * rMinus = t * s - ‖p‖ ^ 2 := by
    have hΔ : 0 ≤ (t - s) ^ 2 + 4 * ‖p‖ ^ 2 := by positivity
    have hsq := Real.sq_sqrt hΔ
    dsimp only [rPlus, rMinus]
    rw [hermitianMat2EigenvalPlus_def, hermitianMat2EigenvalMinus_def]
    nlinarith
  have hrP_ne : rPlus ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hr_prod; exact hdet (sub_eq_zero.mp hr_prod.symm)
  have hrM_ne : rMinus ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr_prod; exact hdet (sub_eq_zero.mp hr_prod.symm)
  have hT_surj : Function.Surjective (hermitianMat2Op t s p) := by
    intro y
    set d : ℝ := t * s - ‖p‖ ^ 2
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hdet
    have hmul_ps : ∀ q : DivisionOctonionReal, p * (star p * q) = ‖p‖ ^ 2 • q := fun q ↦ by
      rw [← octSMulLeft_oct_apply, ← octSMulLeft_oct_apply, octSMulLeft_mul_star]
    have hmul_sp : ∀ q : DivisionOctonionReal, star p * (p * q) = ‖p‖ ^ 2 • q := fun q ↦ by
      rw [← octSMulLeft_oct_apply, ← octSMulLeft_oct_apply, octSMulLeft_star_mul]
    let x₀ : DivisionOctonionReal := d⁻¹ • (s • y 0 - p * y 1)
    let x₁ : DivisionOctonionReal := d⁻¹ • (t • y 1 - star p * y 0)
    refine ⟨WithLp.toLp 2 ![x₀, x₁], PiLp.ext fun i ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, hermitianMat2Op_apply_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, x₀, x₁, smul_sub, mul_smul_comm, mul_sub, hmul_ps, smul_smul]
      have hl : (t * (d⁻¹ * s)) • y 0 - (t * d⁻¹) • (p * y 1) +
          ((d⁻¹ * t) • (p * y 1) - (d⁻¹ * ‖p‖ ^ 2) • y 0) =
          ((t * (d⁻¹ * s) - d⁻¹ * ‖p‖ ^ 2) • y 0) +
            ((d⁻¹ * t - t * d⁻¹) • (p * y 1)) := by
        rw [sub_smul, sub_smul]; abel
      rw [hl]
      have hc0 : t * (d⁻¹ * s) - d⁻¹ * ‖p‖ ^ 2 = 1 := by
        dsimp only [d]; field_simp [hd_ne]
      have hc1 : d⁻¹ * t - t * d⁻¹ = 0 := by ring
      rw [hc0, one_smul, hc1, zero_smul, add_zero]
    · simp only [Fin.mk_one, hermitianMat2Op_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, x₀, x₁, smul_sub, mul_smul_comm, mul_sub, hmul_sp, smul_smul]
      have hl : (d⁻¹ * s) • (star p * y 0) - (d⁻¹ * ‖p‖ ^ 2) • y 1 +
          ((s * (d⁻¹ * t)) • y 1 - (s * d⁻¹) • (star p * y 0)) =
          ((s * (d⁻¹ * t) - d⁻¹ * ‖p‖ ^ 2) • y 1) +
            ((d⁻¹ * s - s * d⁻¹) • (star p * y 0)) := by
        rw [sub_smul, sub_smul]; abel
      rw [hl]
      have hc1 : s * (d⁻¹ * t) - d⁻¹ * ‖p‖ ^ 2 = 1 := by
        dsimp only [d]
        field_simp [hd_ne]
        rw [mul_comm s t]
        exact div_self hd_ne
      have hc0 : d⁻¹ * s - s * d⁻¹ = 0 := by ring
      rw [hc1, one_smul, hc0, zero_smul, add_zero]
  have hran_top : LinearMap.range
      ((hermitianMat2Op t s p).toContinuousLinearMap :
        EuclideanOctSpace 2 →ₗ[ℝ] EuclideanOctSpace 2) = ⊤ :=
    LinearMap.range_eq_top.mpr hT_surj
  have hre_ran_eq : rangeReSubmodule (hermitianMat2Op t s p) =
      reSubmodule (EuclideanOctSpace 2) := by
    rw [rangeReSubmodule, hran_top, inf_top_eq]
  have hdim_re : Module.finrank ℝ (reSubmodule (EuclideanOctSpace 2)) = 2 := by
    have : Module.Finite ℝ (reSubmodule (EuclideanOctSpace 2)) :=
      Submodule.finiteDimensional_of_le (le_top : reSubmodule (EuclideanOctSpace 2) ≤ ⊤)
    have : Module.Finite ℝ DivisionOctonionReal :=
      Module.Finite.of_basis octOrthonormalBasis.toBasis
    have h8 : Module.finrank ℝ DivisionOctonionReal = 8 := by
      rw [DivisionOctonionReal.linearIsometryEquivTuple.toLinearEquiv.finrank_eq,
        finrank_euclideanSpace_fin]
    have h16 : Module.finrank ℝ (EuclideanOctSpace 2) = 16 := by
      rw [(WithLp.linearEquiv 2 ℝ (Fin 2 → DivisionOctonionReal)).finrank_eq,
        Module.finrank_pi_fintype, h8]
      simp
    have heq := (octBimoduleTensorEquiv (M := EuclideanOctSpace 2)).finrank_eq
    rw [Module.finrank_tensorProduct, h8, h16] at heq
    omega
  have hfin : IsFiniteRank (hermitianMat2Op t s p) 2 := by
    refine ⟨fun y _ q ↦ hT_surj _, ?_, by rw [hre_ran_eq, hdim_re]⟩
    rw [hre_ran_eq]
    have : FiniteDimensional ℝ (EuclideanOctSpace 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → DivisionOctonionReal)).symm.finiteDimensional
    infer_instance
  let z : Fin 2 → EuclideanOctSpace 2 := ![uPlus, uMinus]
  let lam : Fin 2 → ℝ := ![rPlus, rMinus]
  have hz_slice : ∀ k : Fin 2, z k ∈ sliceCone (EuclideanOctSpace 2) := fun k ↦ by
    fin_cases k
    · exact huPlus_eig.mem_sliceCone
    · exact huMinus_eig.mem_sliceCone
  have hz_norm : ∀ k : Fin 2, ‖z k‖ = 1 := fun k ↦ by
    fin_cases k
    · exact huPlus_norm
    · exact huMinus_norm
  have hz_eig : ∀ k : Fin 2, hermitianMat2Op t s p (z k) = lam k • z k := fun k ↦ by
    fin_cases k
    · have := huPlus_eig.map_eq; rwa [octSMulRight_smul_one] at this
    · have := huMinus_eig.map_eq; rwa [octSMulRight_smul_one] at this
  have hlam_ne : ∀ k : Fin 2, lam k ≠ 0 := fun k ↦ by
    fin_cases k
    · exact hrP_ne
    · exact hrM_ne
  have hlam_inj : Function.Injective lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (ne_of_gt hlt) |
      exact absurd hij (ne_of_lt hlt)
  obtain ⟨_, _, hdecomp⟩ := finiteRank_spectral_decomp_distinct (hermitianMat2Op t s p)
    (isParaSelfAdjoint_hermitianMat2Op t s p) hfin hz_slice hz_norm hz_eig hlam_ne hlam_inj
  refine ⟨hfin, uPlus, uMinus, huPlus_eig.mem_sliceCone, huMinus_eig.mem_sliceCone,
    huPlus_norm, huMinus_norm, ?_⟩
  simpa [Fin.sum_univ_two, z, lam] using hdecomp

end Erratum9bAndExamples

end Papers.arxiv_2512_04707
