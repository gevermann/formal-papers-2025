module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27540.Defs
public import Papers.arxiv_2510_27540.PiecewiseLinear
public import Papers.arxiv_2510_27540.PolyhedralGeometry

import PaperLib.Optimization.GameTheory.VariationalInequality
import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Piecewise Affineness of PLQ Gradients, Proximal Operators, and Fenchel Conjugates

PLQ operator geometry for Section 4.2 of *Linear Convergence and Error Bounds for Optimization
Without Strong Convexity* (`arXiv:2510.27540v1`) (Rockafellar--Wets Propositions 10.21, 11.14,
and 12.30(d)):

- Piecewise affineness of gradients, proximal operators, reflectors, and polyhedral projections
  (`isPiecewiseAffine_gradient_of_isPLQ`, `isPiecewiseAffine_proxOp_of_isPLQ`,
  `isPiecewiseAffine_reflectOp_of_isPLQ`, `isPLQFunction_charIndicator`,
  `isPiecewiseAffine_projPoly`).
- Closure under Fenchel conjugation, affine precomposition, affine tilting, and ADMM dual
  constructions (`isPLQFunction_fenchelConjugate`, `IsPLQFunction.comp_continuousAffineMap`,
  `IsPLQFunction.add_affine`, `inGamma0_comp_continuousAffineMap`, `IsPLQFunction.admmDualF`,
  `IsPLQFunction.admmDualG`, `inGamma0_admmDualF`, `inGamma0_admmDualG`).

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`), Section 4.2
  (`\label{sec:algs}`, Proof of `\label{prop:linconv}`, Rockafellar--Wets Prop.
  10.21/11.14/12.30(d)).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### Piecewise Affineness of Gradients of Differentiable Convex PLQ Functions -/

private theorem isPiecewiseAffine_of_finite_cover {n : ℕ} {ι : Type*} [Finite ι]
    {T : Euc n → Euc n} (Q : ι → Set (Euc n)) (A : ι → (Euc n →ᴬ[ℝ] Euc n))
    (hQ_poly : ∀ idx : ι, TauCeti.IsConvexPolyhedron (Q idx))
    (hQ_cover : (⋃ idx : ι, Q idx) = Set.univ) (hQA : ∀ idx : ι, ∀ x ∈ Q idx, T x = A idx x) :
    IsPiecewiseAffine T := by
  classical
  let : Fintype ι := Fintype.ofFinite ι; let S := {idx : ι // (Q idx).Nonempty}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let P' (i : Fin (Fintype.card S)) := Q (e i).1
  let F' (i : Fin (Fintype.card S)) := A (e i).1
  have hcomp : IsCompatiblePolyhedralCollection P' F' := by
    refine ⟨fun i ↦ ⟨(e i).2, hQ_poly (e i).1⟩, Set.eq_univ_of_forall fun x ↦ ?_,
      fun i j x hxi hxj ↦ by rw [← hQA (e i).1 x hxi, ← hQA (e j).1 x hxj]⟩
    obtain ⟨idx, hx_idx⟩ := Set.mem_iUnion.mp (hQ_cover ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr
      ⟨(Fintype.equivFin S) ⟨idx, ⟨x, hx_idx⟩⟩, by simpa [P', e] using hx_idx⟩
  refine ⟨Fintype.card S, P', F', hcomp, funext fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcomp.2.1 ▸ Set.mem_univ x)
  rw [piecewiseAffineOp_apply_of_mem hcomp hxi]; exact hQA (e i).1 x hxi

private lemma tendsto_one_sub_smul_add_smul {n : ℕ} (x y : Euc n) :
    Tendsto (fun k : ℕ ↦ (1 - (1 / (k + 2 : ℝ))) • x + (1 / (k + 2 : ℝ)) • y) atTop (𝓝 x) := by
  have hz : Tendsto (fun k : ℕ ↦ (1 / (k + 2 : ℝ))) atTop (𝓝 0) :=
    Tendsto.congr (fun k ↦ by dsimp; push_cast; ring)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).smul_const x |>.add (hz.smul_const y)

private lemma hasGradientAt_quadratic {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (c : Euc n) (b : ℝ) (y : Euc n) :
    HasGradientAt (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ + b)
      (Q.toEuclideanLin y + c) y := by
  let Qclm := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have h2 : HasFDerivAt (fun x : Euc n ↦ Q.toEuclideanLin x) Qclm y :=
    Qclm.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (Matrix.toEuclideanCLM_apply Q x).symm)
  have hQ_fderiv : HasFDerivAt (fun x : Euc n ↦ ⟪x, Q.toEuclideanLin x⟫_ℝ)
      ((2 : ℝ) • (InnerProductSpace.toDual ℝ (Euc n)) (Q.toEuclideanLin y)) y := by
    refine ((hasFDerivAt_id y).inner ℝ h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, smul_apply, id_eq,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, Qclm, Matrix.toEuclideanCLM_apply]
    rw [inner_toEuclideanLin_symm hQ y v, real_inner_comm v (Q.toEuclideanLin y)]; ring
  have htot := ((hQ_fderiv.const_mul (1 / 2 : ℝ)).add (innerSL ℝ c).hasFDerivAt).add_const b
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, inner_add_left]; ring

/-- The gradient of a globally differentiable convex PLQ function on $\mathbb{R}^n$ is piecewise
affine (Rockafellar--Wets, Proposition 10.21). -/
theorem isPiecewiseAffine_gradient_of_isPLQ {n : ℕ} {fReal : Euc n → ℝ}
    (hf_diff : Differentiable ℝ fReal) (hf_conv : ConvexOn ℝ Set.univ fReal)
    (hf_plq : IsPLQFunction (fun x : Euc n ↦ (fReal x : EReal))) :
    IsPiecewiseAffine (gradient fReal) := by
  classical
  rcases hf_plq with ⟨_, k, P, Q, c, b, hP, hdom, heval⟩
  have hcover_all : (⋃ i : Fin k, P i) = Set.univ := by rw [← hdom]; ext x; simp
  let I : Set (Fin k) := {i : Fin k | (interior (P i)).Nonempty}
  have hcover_int : (⋃ i ∈ I, P i) = Set.univ := by
    apply Set.eq_univ_of_forall; intro x; by_contra hx
    have hU_open : IsOpen (⋃ i ∈ I, P i)ᶜ :=
      ((Set.toFinite I).isClosed_biUnion fun i _ ↦ (hP i).2.1.isClosed).isOpen_compl
    have hV_dense : Dense (⋂ i ∈ {i : Fin k | i ∉ I}, (P i)ᶜ) := by
      have hd : Dense (⋂₀ ((fun i : Fin k ↦ (P i)ᶜ) '' {i : Fin k | i ∉ I})) :=
        ((Set.toFinite {i : Fin k | i ∉ I}).image _).dense_sInter
          (by rintro _ ⟨i, _, rfl⟩; exact (hP i).2.1.isClosed.isOpen_compl)
          (by rintro _ ⟨i, hiJ, rfl⟩; rw [← interior_eq_empty_iff_dense_compl]
              exact Set.not_nonempty_iff_eq_empty.mp hiJ)
      simpa [Set.sInter_image] using hd
    obtain ⟨y, hyU, hyV⟩ := hV_dense.inter_open_nonempty _ hU_open ⟨x, hx⟩
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (hcover_all ▸ Set.mem_univ y)
    by_cases hi : i ∈ I
    · exact hyU (Set.mem_iUnion₂.mpr ⟨i, hi, hyi⟩)
    · exact (Set.mem_iInter₂.mp hyV i hi) hyi
  let A : Fin k → (Euc n →ᴬ[ℝ] Euc n) := fun i ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (Euc n) (c i)
  have hgrad_piece : ∀ i ∈ I, ∀ x ∈ P i, gradient fReal x = A i x := by
    intro i ⟨z₀, hz₀⟩ x hxP
    have hgrad_int : ∀ y ∈ interior (P i), gradient fReal y = A i y := fun y hy ↦ by
      have heq : fReal =ᶠ[𝓝 y] fun z ↦
          (1 / 2 : ℝ) * ⟪z, (Q i).toEuclideanLin z⟫_ℝ + ⟪c i, z⟫_ℝ + b i := by
        filter_upwards [isOpen_interior.mem_nhds hy] with z hz
        exact EReal.coe_eq_coe_iff.mp (heval i z (interior_subset hz))
      simpa [A] using
        ((hasGradientAt_quadratic (hP i).2.2 (c i) (b i) y).congr_of_eventuallyEq heq).gradient
    have h_f_epi : Convex ℝ {p : Euc n × ℝ | (fReal p.1 : EReal) ≤ (p.2 : EReal)} := by
      simpa using TauCeti.convexOn_iff_convex_epigraph_ite.mp hf_conv
    have h_sub_x : ∀ ε : ℝ, 0 < ε → ‖A i x - gradient fReal x‖ ≤ ε := fun ε hε ↦ by
      have hev := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le
        (f := fun z : Euc n ↦ (fReal z : EReal)) (x := x) (y := gradient fReal x)
        (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
        (by simpa using (hf_diff x).hasGradientAt) hε
      have htend := tendsto_one_sub_smul_add_smul x z₀
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually hev)
      let x_k (k : ℕ) := (1 - (1 / (k + 2 : ℝ))) • x + (1 / (k + 2 : ℝ)) • z₀
      have hxk_sub (k : ℕ) : A i (x_k k) ∈
          TauCeti.subdifferential (innerₗ (Euc n)) (fun z ↦ (fReal z : EReal)) (x_k k) := by
        have hk_pos : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
        have hk_lt : (1 / (k + 2 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hxk_int : x_k k ∈ interior (P i) :=
          (hP i).2.1.convex.openSegment_interior_self_subset_interior hz₀ hxP
            ⟨1 / (k + 2 : ℝ), 1 - 1 / (k + 2 : ℝ), hk_pos, sub_pos.mpr hk_lt, by ring,
              by simp [x_k, add_comm]⟩
        rw [← hgrad_int (x_k k) hxk_int]
        simpa using TauCeti.gradient_toReal_mem_subdifferential h_f_epi
          (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) (hf_diff (x_k k))
      have htend_A : Tendsto (fun k : ℕ ↦ ‖A i (x_k k) - gradient fReal x‖) atTop
          (𝓝 ‖A i x - gradient fReal x‖) :=
        (((A i).continuous.tendsto x).comp htend).sub tendsto_const_nhds |>.norm
      exact le_of_tendsto htend_A (eventually_atTop.mpr ⟨N, fun k hk ↦ hN k hk _ (hxk_sub k)⟩)
    rw [eq_comm, ← sub_eq_zero, ← norm_eq_zero]
    exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using h_sub_x ε hε)
      (norm_nonneg _)
  refine isPiecewiseAffine_of_finite_cover (ι := {i : Fin k // i ∈ I})
    (fun idx ↦ P idx.1) (fun idx ↦ A idx.1) (fun idx ↦ (hP idx.1).2.1)
    (by ext x; simp [hcover_int]) (fun idx x hx ↦ hgrad_piece idx.1 idx.2 x hx)

/-! ### Factored Chamber Decomposition for the Proximal Operator of a Convex PLQ Function -/

private structure PLQChamberSetup (n : ℕ) where
  f : Euc n → EReal
  γ : ℝ
  k : ℕ
  P : Fin k → Set (Euc n)
  Q : Fin k → Matrix (Fin n) (Fin n) ℝ
  c : Fin k → Euc n
  b : Fin k → ℝ
  m : Fin k → ℕ
  a : (i : Fin k) → Fin (m i) → Euc n
  rhs : (i : Fin k) → Fin (m i) → ℝ
  hf_g0 : VariationalAnalysis.InGamma0 f
  hγ : 0 < γ
  hP_ne : ∀ i : Fin k, (P i).Nonempty
  hP_poly : ∀ i : Fin k, TauCeti.IsConvexPolyhedron (P i)
  hQ_psd : ∀ i : Fin k, (Q i).PosSemidef
  hdom : {x : Euc n | f x ≠ ⊤} = (⋃ i : Fin k, P i)
  heval : ∀ i : Fin k, ∀ x ∈ P i,
    f x = (((1 / 2 : ℝ) * ⟪x, (Q i).toEuclideanLin x⟫_ℝ + ⟪c i, x⟫_ℝ + b i : ℝ) : EReal)
  hP_eq : ∀ i : Fin k, P i = {x : Euc n | ∀ r : Fin (m i), ⟪a i r, x⟫_ℝ ≤ rhs i r}

private lemma PLQChamberSetup.qSymm {n : ℕ} (d : PLQChamberSetup n) (i : Fin d.k) :
    (d.Q i).IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (d.hQ_psd i).isHermitian.eq

private abbrev SignIdx {n : ℕ} (d : PLQChamberSetup n) : Type := Σ i : Fin d.k, Fin (d.m i)
private abbrev SignPat {n : ℕ} (d : PLQChamberSetup n) : Type := SignIdx d → Fin 3
private abbrev LambdaVec {n : ℕ} (d : PLQChamberSetup n) : Type :=
  Fin (Fintype.card (SignIdx d)) → ℝ

private noncomputable def signIdxEquiv {n : ℕ} (d : PLQChamberSetup n) :
    Fin (Fintype.card (SignIdx d)) ≃ SignIdx d :=
  (Fintype.equivFin (SignIdx d)).symm

private noncomputable def chamberForm {n : ℕ} (d : PLQChamberSetup n) (idx : SignIdx d) :
    Euc n →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (d.a idx.1 idx.2)).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (Euc n) (d.rhs idx.1 idx.2)

private lemma chamberForm_apply {n : ℕ} (d : PLQChamberSetup n) (idx : SignIdx d) (x : Euc n) :
    chamberForm d idx x = ⟪d.a idx.1 idx.2, x⟫_ℝ - d.rhs idx.1 idx.2 := rfl

private lemma mem_piece_iff_chamberForm {n : ℕ} (d : PLQChamberSetup n) (i : Fin d.k)
    (x : Euc n) : x ∈ d.P i ↔ ∀ r : Fin (d.m i), chamberForm d ⟨i, r⟩ x ≤ 0 := by
  rw [d.hP_eq i]; simp [chamberForm]

private noncomputable def signConstr {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d)
    (p : SignIdx d × Bool) : Euc n →ᴬ[ℝ] ℝ :=
  if σ p.1 = 0 then (if p.2 then chamberForm d p.1 else 0)
  else if σ p.1 = 1 then (if p.2 then chamberForm d p.1 else -(chamberForm d p.1))
  else (if p.2 then -(chamberForm d p.1) else 0)

private def chamberCell {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) : Set (Euc n) :=
  {x : Euc n | ∀ p, signConstr d σ p x ≤ 0}

private lemma isConvexPolyhedron_chamberCell {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) :
    TauCeti.IsConvexPolyhedron (chamberCell d σ) :=
  TauCeti.isConvexPolyhedron_setOf_forall (signConstr d σ)

private lemma mem_chamberCell_iff {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) (x : Euc n) :
    x ∈ chamberCell d σ ↔ ∀ idx : SignIdx d,
      (σ idx = 0 → chamberForm d idx x ≤ 0) ∧
      (σ idx = 1 → chamberForm d idx x = 0) ∧
      (σ idx = 2 → 0 ≤ chamberForm d idx x) := by
  simp only [chamberCell, Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool, signConstr]
  refine forall_congr' fun idx ↦ ?_
  rcases (by omega : σ idx = 0 ∨ σ idx = 1 ∨ σ idx = 2) with h | h | h
  · simp [h]
  · simp only [h, Fin.isValue, one_ne_zero, ↓reduceIte, Bool.false_eq_true,
      ContinuousAffineMap.neg_apply, neg_nonpos]
    rw [and_comm, ← le_antisymm_iff]
    exact ⟨fun hx ↦ ⟨False.elim, fun _ ↦ hx, fun h12 ↦ absurd h12 (by decide)⟩,
      fun ⟨_, ht, _⟩ ↦ ht trivial⟩
  · simp [h]

private noncomputable def signPatOf {n : ℕ} (d : PLQChamberSetup n) (u : Euc n) : SignPat d :=
  fun idx ↦ if chamberForm d idx u < 0 then 0 else if chamberForm d idx u = 0 then 1 else 2

private lemma mem_intrinsicInterior_chamberCell_self {n : ℕ} (d : PLQChamberSetup n)
    (u : Euc n) : u ∈ intrinsicInterior ℝ (chamberCell d (signPatOf d u)) := by
  dsimp only [chamberCell]
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt (signConstr d (signPatOf d u)) rfl]
  refine ⟨(mem_chamberCell_iff d _ u).mpr fun idx ↦ ?_, ?_⟩
  · dsimp only [signPatOf]; split_ifs with hlt heq
    · exact ⟨fun _ ↦ hlt.le, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ heq, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
        fun _ ↦ (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)).le⟩
  · rintro ⟨idx, bflag⟩ ⟨p, hpC, hpg⟩
    have hp := (mem_chamberCell_iff d _ p).mp hpC idx
    rcases lt_trichotomy (chamberForm d idx u) 0 with hlt | heq | hgt
    · have hσ : signPatOf d u idx = 0 := by simp [signPatOf, hlt]
      simp only [signConstr, hσ, ↓reduceIte] at hpg ⊢; cases bflag <;> simp_all
    · have hσ : signPatOf d u idx = 1 := by simp [signPatOf, heq]
      have hp0 : chamberForm d idx p = 0 := hp.2.1 hσ
      simp only [signConstr, hσ] at hpg ⊢; cases bflag <;> simp [hp0] at hpg
    · have hσ : signPatOf d u idx = 2 := by simp [signPatOf, not_lt_of_gt hgt, ne_of_gt hgt]
      simp only [signConstr, hσ] at hpg ⊢; cases bflag <;> [simp at hpg; simpa using hgt]

private noncomputable def activePieces {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) :
    Finset (Fin d.k) := by
  classical
  exact Finset.univ.filter fun i ↦ chamberCell d σ ⊆ d.P i

private noncomputable def activeFaces {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d)
    (i : Fin d.k) : Finset (Fin (d.m i)) := by
  classical
  exact Finset.univ.filter fun r ↦ ∀ p ∈ chamberCell d σ, chamberForm d ⟨i, r⟩ p = 0

private lemma mem_piece_iff_mem_activePieces {n : ℕ} (d : PLQChamberSetup n) {σ : SignPat d}
    {u : Euc n} (hu : u ∈ intrinsicInterior ℝ (chamberCell d σ)) (i : Fin d.k) :
    u ∈ d.P i ↔ i ∈ activePieces d σ := by
  classical
  refine ⟨fun huP ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, fun p hpC ↦ (mem_piece_iff_chamberForm d i p).mpr fun r ↦ ?_⟩,
    fun hi ↦ (Finset.mem_filter.mp hi).2 (intrinsicInterior_subset hu)⟩
  by_contra! hgt
  have hpC' := (mem_chamberCell_iff d σ p).mp hpC ⟨i, r⟩
  have hσ2 : σ ⟨i, r⟩ = 2 := by
    rcases (by omega : σ ⟨i, r⟩ = 0 ∨ σ ⟨i, r⟩ = 1 ∨ σ ⟨i, r⟩ = 2) with hσ | hσ | hσ
    · linarith [hpC'.1 hσ]
    · linarith [hpC'.2.1 hσ]
    · exact hσ
  have hlt := ((TauCeti.mem_intrinsicInterior_iff_forall_lt (signConstr d σ) rfl).mp hu).2
    (⟨i, r⟩, true) ⟨p, hpC, by simp [signConstr, hσ2, hgt]⟩
  simp [signConstr, hσ2] at hlt; linarith [((mem_piece_iff_chamberForm d i u).mp huP) r]

private lemma chamberForm_eq_zero_iff_mem_activeFaces {n : ℕ} (d : PLQChamberSetup n)
    {σ : SignPat d} {u : Euc n} (hu : u ∈ intrinsicInterior ℝ (chamberCell d σ))
    {i : Fin d.k} (hi : i ∈ activePieces d σ) (r : Fin (d.m i)) :
    chamberForm d ⟨i, r⟩ u = 0 ↔ r ∈ activeFaces d σ i := by
  classical
  refine ⟨fun hu0 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun p hpC ↦ ?_⟩,
    fun hr ↦ (Finset.mem_filter.mp hr).2 u (intrinsicInterior_subset hu)⟩
  have hnn : ∀ p ∈ chamberCell d σ, 0 ≤ (-chamberForm d ⟨i, r⟩).toAffineMap p := fun p hp ↦ by
    simpa using (mem_piece_iff_chamberForm d i p).mp ((Finset.mem_filter.mp hi).2 hp) r
  simpa using TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hnn hu (by simp [hu0]) hpC

private lemma mem_subdifferential_iff_of_ri {n : ℕ} (d : PLQChamberSetup n) {σ : SignPat d}
    {u : Euc n} (hu : u ∈ intrinsicInterior ℝ (chamberCell d σ))
    (hSne : (activePieces d σ).Nonempty) (v : Euc n) :
    v ∈ TauCeti.subdifferential (innerₗ (Euc n)) d.f u ↔
      ∀ i ∈ activePieces d σ, ∃ lam : Fin (d.m i) → ℝ, (∀ r, 0 ≤ lam r) ∧
        (∀ r, r ∉ activeFaces d σ i → lam r = 0) ∧
        v - ((d.Q i).toEuclideanLin u + d.c i) = ∑ r : Fin (d.m i), lam r • d.a i r := by
  classical
  have hu_dom : d.f u ≠ ⊤ := by
    obtain ⟨i₀, hi₀⟩ := hSne
    exact show u ∈ {x : Euc n | d.f x ≠ ⊤} from
      d.hdom ▸ Set.mem_iUnion.mpr ⟨i₀, (mem_piece_iff_mem_activePieces d hu i₀).mpr hi₀⟩
  constructor
  · intro hv i hi
    have huP : u ∈ d.P i := (mem_piece_iff_mem_activePieces d hu i).mpr hi
    have hfu : (d.f u).toReal = (1 / 2 : ℝ) * ⟪u, (d.Q i).toEuclideanLin u⟫_ℝ +
        ⟪d.c i, u⟫_ℝ + d.b i := by rw [d.heval i u huP, EReal.toReal_coe]
    have hv_normal : ∀ y : Euc n, (∀ r, ⟪d.a i r, y⟫_ℝ ≤ d.rhs i r) →
        ⟪v - ((d.Q i).toEuclideanLin u + d.c i), y - u⟫_ℝ ≤ 0 := by
      intro y hy; have hyP : y ∈ d.P i := (d.hP_eq i).symm ▸ hy
      have h_lim : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          ⟪v - ((d.Q i).toEuclideanLin u + d.c i), y - u⟫_ℝ ≤
            (1 / 2 : ℝ) * t * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ := fun t ⟨ht0, ht1⟩ ↦ by
        let z := (1 - t) • u + t • y
        have hzP : z ∈ d.P i := (d.hP_poly i).convex huP hyP (by linarith) ht0.le (by ring)
        have hsub_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc n)) hv
          (show z ∈ {x | d.f x ≠ ⊤} from d.hdom ▸ Set.mem_iUnion.mpr ⟨i, hzP⟩)
        have hfz : (d.f z).toReal = (1 / 2 : ℝ) * ⟪z, (d.Q i).toEuclideanLin z⟫_ℝ +
            ⟪d.c i, z⟫_ℝ + d.b i := by rw [d.heval i z hzP, EReal.toReal_coe]
        rw [hfu, hfz, innerₗ_apply_apply, show z - u = t • (y - u) by dsimp [z]; module,
          real_inner_smul_left] at hsub_le
        have hq_exp : ((1 / 2 : ℝ) * ⟪u + t • (y - u), (d.Q i).toEuclideanLin (u + t • (y - u))⟫_ℝ +
            ⟪d.c i, u + t • (y - u)⟫_ℝ + d.b i) -
            ((1 / 2 : ℝ) * ⟪u, (d.Q i).toEuclideanLin u⟫_ℝ + ⟪d.c i, u⟫_ℝ + d.b i) =
            t * ⟪(d.Q i).toEuclideanLin u + d.c i, y - u⟫_ℝ +
              (1 / 2 : ℝ) * t ^ 2 * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ := by
          simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right]
          rw [inner_toEuclideanLin_symm (d.qSymm i) u (y - u),
            real_inner_comm (y - u) ((d.Q i).toEuclideanLin u)]; ring
        rw [show z = u + t • (y - u) by dsimp [z]; module] at hsub_le
        have hmul : t * ⟪v - ((d.Q i).toEuclideanLin u + d.c i), y - u⟫_ℝ ≤
            t * ((1 / 2 : ℝ) * t * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ) := by
          have h1 : t * ⟪v, y - u⟫_ℝ ≤ t * ⟪(d.Q i).toEuclideanLin u + d.c i, y - u⟫_ℝ +
              (1 / 2 : ℝ) * t ^ 2 * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ := by
            rw [real_inner_comm]; linarith [hq_exp]
          rw [inner_sub_left, mul_sub]; linarith [h1,
            show t * ((1 / 2 : ℝ) * t * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ) =
              (1 / 2 : ℝ) * t ^ 2 * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ by ring]
        exact le_of_mul_le_mul_left hmul ht0
      have htend : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t *
          ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦
          (1 / 2 : ℝ) * t * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ).tendsto 0).mono_left
          nhdsWithin_le_nhds
      exact ge_of_tendsto htend <| by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht; exact h_lim t ht
    obtain ⟨lam, hlam_nn, hlam_lt, hv_sum⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero (d.a i) (d.rhs i)
        ((d.hP_eq i).subset huP) hv_normal
    exact ⟨lam, hlam_nn, fun r hr ↦ hlam_lt r (lt_of_le_of_ne ((d.hP_eq i).subset huP r)
      fun heq ↦ hr ((chamberForm_eq_zero_iff_mem_activeFaces d hu hi r).mp (sub_eq_zero.mpr heq))),
      hv_sum⟩
  · intro hcone
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (Euc n))
      d.hf_g0.ne_bot hu_dom]
    intro x hx_dom
    have hP_sub : ∀ i ∈ activePieces d σ, ∀ y ∈ d.P i,
        (d.f u).toReal + ⟪v, y - u⟫_ℝ ≤ (d.f y).toReal := by
      intro i hi y hyP
      obtain ⟨lam, hlam_nn, hlam_supp, hv_sum⟩ := hcone i hi
      have huP : u ∈ d.P i := (mem_piece_iff_mem_activePieces d hu i).mpr hi
      have hfu : (d.f u).toReal = (1 / 2 : ℝ) * ⟪u, (d.Q i).toEuclideanLin u⟫_ℝ +
          ⟪d.c i, u⟫_ℝ + d.b i := by rw [d.heval i u huP, EReal.toReal_coe]
      have hfy : (d.f y).toReal = (1 / 2 : ℝ) * ⟪y, (d.Q i).toEuclideanLin y⟫_ℝ +
          ⟪d.c i, y⟫_ℝ + d.b i := by rw [d.heval i y hyP, EReal.toReal_coe]
      have hnorm_le : ⟪v - ((d.Q i).toEuclideanLin u + d.c i), y - u⟫_ℝ ≤ 0 := by
        rw [hv_sum, sum_inner]
        refine Finset.sum_nonpos fun r _ ↦ ?_; rw [real_inner_smul_left]
        by_cases hr : r ∈ activeFaces d σ i
        · have hru := (chamberForm_eq_zero_iff_mem_activeFaces d hu hi r).mpr hr
          have hry := (mem_piece_iff_chamberForm d i y).mp hyP r
          rw [chamberForm_apply] at hru hry; rw [inner_sub_right]
          exact mul_nonpos_of_nonneg_of_nonpos (hlam_nn r) (by linarith)
        · rw [hlam_supp r hr, zero_mul]
      have hquad_nn : 0 ≤ (1 / 2 : ℝ) * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ := by
        have hd := (d.hQ_psd i).dotProduct_mulVec_nonneg (WithLp.ofLp (y - u))
        rw [dotProduct_mulVec_eq_inner_toEuclideanLin] at hd; exact mul_nonneg (by norm_num) hd
      have hq_diff : (1 / 2 : ℝ) * ⟪y, (d.Q i).toEuclideanLin y⟫_ℝ + ⟪d.c i, y⟫_ℝ + d.b i -
          ((1 / 2 : ℝ) * ⟪u, (d.Q i).toEuclideanLin u⟫_ℝ + ⟪d.c i, u⟫_ℝ + d.b i) =
          ⟪(d.Q i).toEuclideanLin u + d.c i, y - u⟫_ℝ +
            (1 / 2 : ℝ) * ⟪y - u, (d.Q i).toEuclideanLin (y - u)⟫_ℝ := by
        conv_lhs => rw [show y = u + (y - u) by abel]
        simp only [map_add, inner_add_left, inner_add_right]
        rw [inner_toEuclideanLin_symm (d.qSymm i) u (y - u),
          real_inner_comm (y - u) ((d.Q i).toEuclideanLin u)]; ring
      rw [hfu, hfy]; rw [inner_sub_left] at hnorm_le; linarith
    let Cbad : Set (Euc n) := ⋃ j ∈ {j : Fin d.k | j ∉ activePieces d σ}, d.P j
    have hu_not_bad : u ∉ Cbad := fun h ↦ by
      simp only [Cbad, Set.mem_iUnion, Set.mem_ofPred_eq] at h
      obtain ⟨j, hj, huP⟩ := h; exact hj ((mem_piece_iff_mem_activePieces d hu j).mp huP)
    have hopen : Cbadᶜ ∈ 𝓝 u := ((Set.toFinite _).isClosed_biUnion fun j _ ↦
      (d.hP_poly j).isClosed).isOpen_compl.mem_nhds hu_not_bad
    have htend : Tendsto (fun t : ℝ ↦ (1 - t) • u + t • x) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        (1 - t) • u + t • x).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht_good, ht_pos, ht_lt⟩ :=
      ((htend.eventually hopen).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
    let y := (1 - t) • u + t • x
    have hy_dom : y ∈ {z : Euc n | d.f z ≠ ⊤} :=
      (TauCeti.convex_setOf_ne_top d.hf_g0.convex_epigraph) hu_dom hx_dom
        (by linarith) ht_pos.le (by ring)
    rw [d.hdom, Set.mem_iUnion] at hy_dom; obtain ⟨i, hyP⟩ := hy_dom
    have hiS : i ∈ activePieces d σ := by
      by_contra hnot; exact ht_good (Set.mem_iUnion₂.mpr ⟨i, hnot, hyP⟩)
    have hlin := hP_sub i hiS y hyP
    have hconv_le := (TauCeti.convexOn_toReal d.hf_g0.convex_epigraph d.hf_g0.ne_bot).2
      hu_dom hx_dom (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
    rw [show y - u = t • (x - u) by dsimp [y]; module, real_inner_smul_right] at hlin
    simp only [smul_eq_mul] at hconv_le
    have hdiv := le_of_mul_le_mul_left
      (by linarith : t * ⟪v, x - u⟫_ℝ ≤ t * ((d.f x).toReal - (d.f u).toReal)) ht_pos
    simp only [innerₗ_apply_apply]; linarith [real_inner_comm v (x - u)]

private noncomputable def liftCell {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) :
    Set ((Euc n × Euc n) × LambdaVec d) :=
  {q | q.1.2 ∈ chamberCell d σ ∧
    (∀ s : Fin (Fintype.card (SignIdx d)), 0 ≤ q.2 s) ∧
    (∀ i ∈ activePieces d σ, ∀ r : Fin (d.m i), r ∉ activeFaces d σ i →
      q.2 ((signIdxEquiv d).symm ⟨i, r⟩) = 0) ∧
    ∀ i ∈ activePieces d σ,
      d.γ⁻¹ • (q.1.1 - q.1.2) - ((d.Q i).toEuclideanLin q.1.2 + d.c i) =
        ∑ r : Fin (d.m i), q.2 ((signIdxEquiv d).symm ⟨i, r⟩) • d.a i r}

private lemma isConvexPolyhedron_liftCell {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) :
    TauCeti.IsConvexPolyhedron (liftCell d σ) := by
  let eIdx := signIdxEquiv d
  let p_u := ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
    (ContinuousLinearMap.fst ℝ (Euc n × Euc n) (LambdaVec d))).toContinuousAffineMap
  let p_z := ((ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp
    (ContinuousLinearMap.fst ℝ (Euc n × Euc n) (LambdaVec d))).toContinuousAffineMap
  let p_lam := (ContinuousLinearMap.snd ℝ (Euc n × Euc n) (LambdaVec d)).toContinuousAffineMap
  have h2 : TauCeti.IsConvexPolyhedron
      {q : (Euc n × Euc n) × LambdaVec d | ∀ s, 0 ≤ q.2 s} := by
    convert TauCeti.isConvexPolyhedron_setOf_forall (fun s : Fin (Fintype.card (SignIdx d)) ↦
      -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) s).toContinuousAffineMap.comp
        p_lam)) using 1
    ext q; simp [p_lam]
  have h3 : TauCeti.IsConvexPolyhedron {q : (Euc n × Euc n) × LambdaVec d |
      ∀ i ∈ activePieces d σ, ∀ r : Fin (d.m i), r ∉ activeFaces d σ i →
        q.2 (eIdx.symm ⟨i, r⟩) = 0} := by
    convert isConvexPolyhedron_setOf_forall_eq
      (fun idx : SignIdx d ↦ idx.1 ∈ activePieces d σ ∧ idx.2 ∉ activeFaces d σ idx.1)
      (fun idx ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        (eIdx.symm idx)).toContinuousAffineMap.comp p_lam)
      using 1
    ext q
    simp only [Set.mem_ofPred_eq, ContinuousAffineMap.coe_comp,
      ContinuousLinearMap.coe_toContinuousAffineMap, Function.comp_apply,
      ContinuousLinearMap.proj_apply, p_lam, ContinuousLinearMap.coe_snd', SignIdx, Sigma.forall,
      and_imp]
    exact ⟨fun h a b ha hb ↦ h a ha b hb, fun h a ha b hb ↦ h a b ha hb⟩
  let sumLam (i : Fin d.k) : ((Euc n × Euc n) × LambdaVec d) →L[ℝ] Euc n :=
    ∑ r : Fin (d.m i), ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
      (eIdx.symm ⟨i, r⟩)).comp
      (ContinuousLinearMap.snd ℝ (Euc n × Euc n) (LambdaVec d))).smulRight (d.a i r)
  let kktMap (i : Fin d.k) : (Euc n × Euc n) × LambdaVec d →ᴬ[ℝ] Euc n :=
    (d.γ⁻¹ • (p_z - p_u) - ((Matrix.toEuclideanCLM (𝕜 := ℝ) (d.Q i)).toContinuousAffineMap.comp
      p_u + ContinuousAffineMap.const ℝ _ (d.c i))) - (sumLam i).toContinuousAffineMap
  have h4 : TauCeti.IsConvexPolyhedron {q : (Euc n × Euc n) × LambdaVec d |
      ∀ i ∈ activePieces d σ,
        d.γ⁻¹ • (q.1.1 - q.1.2) - ((d.Q i).toEuclideanLin q.1.2 + d.c i) =
          ∑ r : Fin (d.m i), q.2 (eIdx.symm ⟨i, r⟩) • d.a i r} := by
    convert isConvexPolyhedron_setOf_forall_eq_euc
      (fun i : Fin d.k ↦ i ∈ activePieces d σ) kktMap using 1
    ext q; simp only [Set.mem_ofPred_eq]; refine forall₂_congr fun i _ ↦ ?_
    simp [kktMap, sumLam, p_z, p_u, sub_eq_zero]
  convert (((isConvexPolyhedron_chamberCell d σ).preimage p_u |>.inter h2).inter h3).inter h4
    using 1
  ext q; simp [liftCell, p_u, eIdx, and_assoc]

private noncomputable def zuCell {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) :
    Set (Euc n × Euc n) :=
  Prod.fst '' liftCell d σ

private lemma isConvexPolyhedron_zuCell {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) :
    TauCeti.IsConvexPolyhedron (zuCell d σ) :=
  isConvexPolyhedron_prod_fst_pi (Fintype.card (SignIdx d)) (isConvexPolyhedron_liftCell d σ)

private noncomputable def zCell {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) : Set (Euc n) :=
  Prod.fst '' zuCell d σ

private lemma isConvexPolyhedron_zCell {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d) :
    TauCeti.IsConvexPolyhedron (zCell d σ) :=
  isConvexPolyhedron_image_affineMap_of_finiteDimensional
    (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).toContinuousAffineMap
    (isConvexPolyhedron_zuCell d σ)

private abbrev chamberActive {n : ℕ} (d : PLQChamberSetup n) : Type :=
  {σ : SignPat d // (activePieces d σ).Nonempty ∧
    ∃ p ∈ zuCell d σ, p.2 ∈ intrinsicInterior ℝ (chamberCell d σ)}

private lemma zuCell_snd_mem_chamberCell {n : ℕ} (d : PLQChamberSetup n) {σ : SignPat d}
    {z u : Euc n} (hzu : (z, u) ∈ zuCell d σ) : u ∈ chamberCell d σ := by
  rcases hzu with ⟨p_lift, hl, hp_eq⟩
  have h : p_lift.1.2 = u := congrArg Prod.snd hp_eq
  exact h ▸ hl.1

private lemma iUnion_zCell_eq_univ {n : ℕ} (d : PLQChamberSetup n) :
    (⋃ σ : chamberActive d, zCell d σ.1) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall; intro z; let u := proxOp d.f d.γ z
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    d.hf_g0.isProperPotential d.hf_g0.convex_epigraph d.hf_g0.lowerSemicontinuous
    (show (0 : ℝ≥0) < ⟨d.γ, d.hγ.le⟩ from d.hγ) z
  rw [← proxOp_apply_of_pos d.f d.hγ] at hsub
  change d.γ⁻¹ • (z - u) ∈ TauCeti.subdifferential (innerₗ (Euc n)) d.f u at hsub
  have hu_dom : u ∈ {x : Euc n | d.f x ≠ ⊤} :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (Euc n)) hsub
  rw [d.hdom, Set.mem_iUnion] at hu_dom; obtain ⟨i₀, hi₀⟩ := hu_dom
  let σ := signPatOf d u; have hu_ri := mem_intrinsicInterior_chamberCell_self d u
  have hSne : (activePieces d σ).Nonempty :=
    ⟨i₀, (mem_piece_iff_mem_activePieces d hu_ri i₀).mp hi₀⟩
  have hcone := (mem_subdifferential_iff_of_ri d hu_ri hSne (d.γ⁻¹ • (z - u))).mp hsub
  choose lam_act hlam_act using fun i : {i : Fin d.k // i ∈ activePieces d σ} ↦ hcone i.1 i.2
  let eIdx := signIdxEquiv d
  let lam_vec : LambdaVec d := fun s ↦
    if hi : (eIdx s).1 ∈ activePieces d σ then lam_act ⟨(eIdx s).1, hi⟩ (eIdx s).2 else 0
  have hlam_eq (i : Fin d.k) (hi : i ∈ activePieces d σ) (r : Fin (d.m i)) :
      lam_vec (eIdx.symm ⟨i, r⟩) = lam_act ⟨i, hi⟩ r := by
    dsimp only [lam_vec]
    suffices ∀ p : SignIdx d, p = ⟨i, r⟩ →
        (if h : p.1 ∈ activePieces d σ then lam_act ⟨p.1, h⟩ p.2 else 0) = lam_act ⟨i, hi⟩ r from
      this _ (eIdx.apply_symm_apply ⟨i, r⟩)
    rintro p rfl; simp [hi]
  have hmem_lift : ((z, u), lam_vec) ∈ liftCell d σ := by
    refine ⟨intrinsicInterior_subset hu_ri, fun s ↦ ?_, fun i hi r hr ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hi : (eIdx s).1 ∈ activePieces d σ
      · simp only [lam_vec, hi, ↓reduceDIte]; exact (hlam_act ⟨(eIdx s).1, hi⟩).1 (eIdx s).2
      · simp [lam_vec, hi]
    · dsimp only; rw [hlam_eq i hi r]; exact (hlam_act ⟨i, hi⟩).2.1 r hr
    · dsimp only; simp only [show signIdxEquiv d = eIdx from rfl, hlam_eq i hi]
      exact (hlam_act ⟨i, hi⟩).2.2
  exact Set.mem_iUnion.mpr ⟨⟨σ, hSne, (z, u), ⟨((z, u), lam_vec), hmem_lift, rfl⟩, hu_ri⟩,
    ⟨(z, u), ⟨((z, u), lam_vec), hmem_lift, rfl⟩, rfl⟩⟩

private lemma chamberCell_orth {n : ℕ} (d : PLQChamberSetup n) (σ : SignPat d)
    {i₀ : Fin d.k} (hi₀ : i₀ ∈ activePieces d σ) {p : Euc n × Euc n} (hp : p ∈ zuCell d σ) :
    d.γ⁻¹ • (p.1 - p.2) - ((d.Q i₀).toEuclideanLin p.2 + d.c i₀) ∈
      (affineSpan ℝ (chamberCell d σ)).directionᗮ := by
  classical
  let W := (affineSpan ℝ (chamberCell d σ)).direction
  have ha_orth {r : Fin (d.m i₀)} (hr : r ∈ activeFaces d σ i₀) : d.a i₀ r ∈ Wᗮ := by
    rw [W.mem_orthogonal]; intro v hv
    have hker : W ≤ LinearMap.ker (innerSL ℝ (d.a i₀ r)).toLinearMap := by
      rw [show W = Submodule.span ℝ (chamberCell d σ -ᵥ chamberCell d σ) from
        (direction_affineSpan ℝ (chamberCell d σ)).trans (vectorSpan_def ℝ (chamberCell d σ)),
        Submodule.span_le]
      rintro w ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      have h1 := (Finset.mem_filter.mp hr).2 p₁ hp₁
      have h2 := (Finset.mem_filter.mp hr).2 p₂ hp₂
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, vsub_eq_sub, inner_sub_right]
      rw [chamberForm_apply] at h1 h2; linarith
    rw [real_inner_comm]; exact hker hv
  rcases hp with ⟨lam, hp, rfl⟩; rw [hp.2.2.2 i₀ hi₀]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  by_cases hr : r ∈ activeFaces d σ i₀
  · exact Wᗮ.smul_mem _ (ha_orth hr)
  · rw [hp.2.2.1 i₀ hi₀ r hr, zero_smul]; exact Wᗮ.zero_mem

private lemma chamberCell_affine_data {n : ℕ} (d : PLQChamberSetup n) (σ : chamberActive d) :
    ∃ (A_σ : Euc n →ᴬ[ℝ] Euc n) (Q_σ : Matrix (Fin n) (Fin n) ℝ)
      (c_σ : Euc n) (b_σ : ℝ) (W_σ : Submodule ℝ (Euc n)),
      Q_σ.PosSemidef ∧ (∀ z ∈ zCell d σ.1, proxOp d.f d.γ z = A_σ z) ∧
      (∀ z ∈ zCell d σ.1, d.f (A_σ z) = (((1 / 2 : ℝ) * ⟪A_σ z, Q_σ.toEuclideanLin (A_σ z)⟫_ℝ +
        ⟪c_σ, A_σ z⟫_ℝ + b_σ : ℝ) : EReal)) ∧
      (∀ z ∈ zCell d σ.1, (d.γ⁻¹ • (z - A_σ z) - (Q_σ.toEuclideanLin (A_σ z) + c_σ)) ∈ W_σᗮ) ∧
      (∃ u₀ : Euc n, ∀ z ∈ zCell d σ.1, A_σ z - u₀ ∈ W_σ) := by
  classical
  let σ₀ := σ.1; let i₀ := σ.2.1.choose; have hi₀ : i₀ ∈ activePieces d σ₀ := σ.2.1.choose_spec
  let p₀ := σ.2.2.choose; have hp₀_zu := σ.2.2.choose_spec.1; have hp₀_ri := σ.2.2.choose_spec.2
  let W : Submodule ℝ (Euc n) := (affineSpan ℝ (chamberCell d σ₀)).direction
  have hdiff_W {u₁ u₂ : Euc n} (h₁ : u₁ ∈ chamberCell d σ₀) (h₂ : u₂ ∈ chamberCell d σ₀) :
      u₁ - u₂ ∈ W := by
    rw [show W = vectorSpan ℝ (chamberCell d σ₀) from direction_affineSpan ℝ (chamberCell d σ₀)]
    exact vsub_mem_vectorSpan ℝ h₁ h₂
  let P_W := W.starProjection; let Q_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (d.Q i₀)
  let M : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) + d.γ • (P_W.comp (Q_clm.comp P_W))
  have hM_quad (x : Euc n) : ‖x‖ ^ 2 ≤ ⟪x, M x⟫_ℝ := by
    simp only [M, add_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hpw : ⟪x, P_W (Q_clm (P_W x))⟫_ℝ = ⟪P_W x, Q_clm (P_W x)⟫_ℝ :=
      (real_inner_comm _ _).trans ((W.inner_starProjection_left_eq_right _ _).trans
        (real_inner_comm _ _))
    have hpsd := (d.hQ_psd i₀).dotProduct_mulVec_nonneg (WithLp.ofLp (P_W x))
    rw [dotProduct_mulVec_eq_inner_toEuclideanLin] at hpsd
    rw [hpw, Matrix.toEuclideanCLM_apply]; nlinarith [mul_nonneg d.hγ.le hpsd]
  have hM_inj : Function.Injective M.toLinearMap := by
    rw [injective_iff_map_eq_zero]; intro x hx; change M x = 0 at hx
    have h0 := hM_quad x; rw [hx, inner_zero_right] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  have hM_bij : Function.Bijective M.toLinearMap :=
    ⟨hM_inj, LinearMap.surjective_of_injective hM_inj⟩
  let M_inv : Euc n →L[ℝ] Euc n :=
    (LinearEquiv.ofBijective M.toLinearMap hM_bij).symm.toLinearMap.toContinuousLinearMap
  let A_σ : Euc n →ᴬ[ℝ] Euc n := (M_inv.comp P_W).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Euc n) (p₀.2 - M_inv (P_W (p₀.2 + d.γ • (Q_clm p₀.2 + d.c i₀))))
  have hp_A : ∀ p ∈ zuCell d σ₀, p.2 = A_σ p.1 := by
    intro p hp; obtain ⟨lam, hp_lift, hp_eq⟩ := hp
    have hp_C : p.2 ∈ chamberCell d σ₀ := by rw [← hp_eq]; exact hp_lift.1
    let dv := p.2 - p₀.2
    have hPWd : P_W dv = dv :=
      W.starProjection_eq_self_iff.mpr (hdiff_W hp_C (intrinsicInterior_subset hp₀_ri))
    have hPW0 : P_W (d.γ • (d.γ⁻¹ • (p.1 - p.2) - (Q_clm p.2 + d.c i₀))) = 0 :=
      W.eq_starProjection_of_mem_orthogonal W.zero_mem
        (by rw [sub_zero]; exact Wᗮ.smul_mem d.γ (chamberCell_orth d σ₀ hi₀ ⟨lam, hp_lift, hp_eq⟩))
    have hid : d.γ • (d.γ⁻¹ • (p.1 - p.2) - (Q_clm p.2 + d.c i₀)) =
        (p.1 - (p₀.2 + d.γ • (Q_clm p₀.2 + d.c i₀))) - (dv + d.γ • Q_clm dv) := by
      have hqp : Q_clm p.2 = Q_clm p₀.2 + Q_clm dv := by rw [← map_add]; congr 1; dsimp [dv]; abel
      rw [smul_sub, smul_smul, mul_inv_cancel₀ d.hγ.ne', one_smul, hqp]
      simp only [dv, smul_add]; abel
    rw [hid, map_sub, sub_eq_zero] at hPW0
    have hMd : M dv = P_W (dv + d.γ • Q_clm dv) := by
      simp only [M, add_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, hPWd]
    have hd_eq : dv = M_inv (P_W (p.1 - (p₀.2 + d.γ • (Q_clm p₀.2 + d.c i₀)))) := by
      rw [hPW0, ← hMd]; exact ((LinearEquiv.ofBijective M.toLinearMap hM_bij).left_inv dv).symm
    simp only [A_σ, ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearMap.comp_apply]
    rw [map_sub, map_sub] at hd_eq
    calc p.2 = p₀.2 + dv := by dsimp [dv]; abel
      _ = M_inv (P_W p.1) + (p₀.2 - M_inv (P_W (p₀.2 + d.γ • (Q_clm p₀.2 + d.c i₀)))) := by
          rw [hd_eq]; abel
  refine ⟨A_σ, d.Q i₀, d.c i₀, d.b i₀, W, d.hQ_psd i₀, ?_, ?_, ?_, p₀.2, ?_⟩
  · rintro _ ⟨⟨z, u⟩, hzu, rfl⟩
    have huA : u = A_σ z := hp_A (z, u) hzu; subst huA
    let z_seq : ℕ → Euc n := fun t ↦ (1 - (1 / (t + 2 : ℝ))) • z + (1 / (t + 2 : ℝ)) • p₀.1
    let u_seq : ℕ → Euc n := fun t ↦ (1 - (1 / (t + 2 : ℝ))) • A_σ z + (1 / (t + 2 : ℝ)) • p₀.2
    have hp_seq (t : ℕ) : (z_seq t, u_seq t) ∈ zuCell d σ₀ :=
      (isConvexPolyhedron_zuCell d σ₀).convex hzu hp₀_zu
        (sub_nonneg.mpr (by rw [div_le_one (by positivity)]; linarith)) (by positivity) (by ring)
    have hu_ri (t : ℕ) : u_seq t ∈ intrinsicInterior ℝ (chamberCell d σ₀) := by
      have ht_pos : (0 : ℝ) < 1 / (t + 2 : ℝ) := by positivity
      have ht_lt : (1 / (t + 2 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      refine (isConvexPolyhedron_chamberCell d σ₀).convex
        |>.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hp₀_ri (subset_intrinsicClosure (zuCell_snd_mem_chamberCell d hzu)) ?_
      exact ⟨1 / (t + 2 : ℝ), 1 - 1 / (t + 2 : ℝ), ht_pos, sub_pos.mpr ht_lt, by ring,
        by dsimp only [u_seq]; rw [add_comm]⟩
    have hprox_seq (t : ℕ) : proxOp d.f d.γ (z_seq t) = u_seq t := by
      obtain ⟨p_lift, hp_lift, hp_eq⟩ := hp_seq t
      have h1 : p_lift.1.1 = z_seq t := congrArg Prod.fst hp_eq
      have h2 : p_lift.1.2 = u_seq t := congrArg Prod.snd hp_eq
      have hsub : d.γ⁻¹ • (z_seq t - u_seq t) ∈
          TauCeti.subdifferential (innerₗ (Euc n)) d.f (u_seq t) :=
        (mem_subdifferential_iff_of_ri d (hu_ri t) ⟨i₀, hi₀⟩ _).mpr fun i hi ↦
          ⟨fun r ↦ p_lift.2 ((signIdxEquiv d).symm ⟨i, r⟩), fun r ↦ hp_lift.2.1 _,
            fun r hr ↦ hp_lift.2.2.1 i hi r hr, by rw [← h1, ← h2]; exact hp_lift.2.2.2 i hi⟩
      rw [proxOp_apply_of_pos d.f d.hγ]
      exact (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential d.hf_g0.isProperPotential
        d.hf_g0.convex_epigraph d.hf_g0.lowerSemicontinuous
        (show (0 : ℝ≥0) < ⟨d.γ, d.hγ.le⟩ from d.hγ)).mpr hsub |>.symm
    have hlip : LipschitzWith 1 (proxOp d.f d.γ) := by
      rw [show proxOp d.f d.γ = VariationalAnalysis.proximalOp d.f ⟨d.γ, d.hγ.le⟩ from
        funext fun x ↦ proxOp_apply_of_pos d.f d.hγ x]
      exact VariationalAnalysis.lipschitzWith_one_proximalOp d.hf_g0.isProperPotential
        d.hf_g0.convex_epigraph d.hf_g0.lowerSemicontinuous
        (show (0 : ℝ≥0) < ⟨d.γ, d.hγ.le⟩ from d.hγ)
    exact tendsto_nhds_unique ((hlip.continuous.tendsto z).comp
        (tendsto_one_sub_smul_add_smul z p₀.1))
      ((tendsto_one_sub_smul_add_smul (A_σ z) p₀.2).congr fun t ↦ (hprox_seq t).symm)
  · rintro _ ⟨⟨z, u⟩, hzu, rfl⟩
    exact hp_A (z, u) hzu ▸ d.heval i₀ (A_σ z)
      ((Finset.mem_filter.mp hi₀).2 (hp_A (z, u) hzu ▸ zuCell_snd_mem_chamberCell d hzu))
  · rintro _ ⟨⟨z, u⟩, hzu, rfl⟩
    rw [← hp_A (z, u) hzu]; exact chamberCell_orth d σ₀ hi₀ hzu
  · rintro _ ⟨⟨z, u⟩, hzu, rfl⟩
    exact hdiff_W (hp_A (z, u) hzu ▸ zuCell_snd_mem_chamberCell d hzu)
      (intrinsicInterior_subset hp₀_ri)

private theorem plq_proxOp_chamber_data {n : ℕ} {f : Euc n → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Set (Euc n)) (A : ι → (Euc n →ᴬ[ℝ] Euc n))
      (Qmat : ι → Matrix (Fin n) (Fin n) ℝ) (cvec : ι → Euc n) (bval : ι → ℝ)
      (W : ι → Submodule ℝ (Euc n)),
      (∀ idx : ι, (Z idx).Nonempty ∧ TauCeti.IsConvexPolyhedron (Z idx)) ∧
      (⋃ idx : ι, Z idx) = Set.univ ∧ (∀ idx : ι, (Qmat idx).PosSemidef) ∧
      (∀ idx : ι, ∀ z ∈ Z idx, proxOp f γ z = A idx z) ∧
      (∀ idx : ι, ∀ z ∈ Z idx,
        f (A idx z) = (((1 / 2 : ℝ) * ⟪A idx z, (Qmat idx).toEuclideanLin (A idx z)⟫_ℝ +
          ⟪cvec idx, A idx z⟫_ℝ + bval idx : ℝ) : EReal)) ∧
      (∀ idx : ι, ∀ z ∈ Z idx,
        (γ⁻¹ • (z - A idx z) - ((Qmat idx).toEuclideanLin (A idx z) + cvec idx)) ∈ (W idx)ᗮ) ∧
      (∀ idx : ι, ∃ u₀ : Euc n, ∀ z ∈ Z idx, A idx z - u₀ ∈ W idx) := by
  classical
  obtain ⟨k, P, Q, c, b, hP, hdom, heval⟩ :=
    exists_isPLQFunction_posSemidef_rep hf_plq hf_g0.convex_epigraph
  have hhalf : ∀ i : Fin k, ∃ (m : ℕ) (a : Fin m → Euc n) (rhs : Fin m → ℝ),
      P i = {x : Euc n | ∀ r, ⟪a r, x⟫_ℝ ≤ rhs r} := fun i ↦
    TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp (hP i).2.1
  choose m a rhs hP_eq using hhalf
  let d : PLQChamberSetup n :=
    { f := f, γ := γ, k := k, P := P, Q := Q, c := c, b := b, m := m, a := a, rhs := rhs,
      hf_g0 := hf_g0, hγ := hγ, hP_ne := fun i ↦ (hP i).1, hP_poly := fun i ↦ (hP i).2.1,
      hQ_psd := fun i ↦ (hP i).2.2, hdom := hdom, heval := heval, hP_eq := hP_eq }
  choose A_σ Q_σ c_σ b_σ W_σ hQ_σ hprox_σ hf_σ horth_σ hW_σ using chamberCell_affine_data d
  exact ⟨chamberActive d, inferInstance, fun σ ↦ zCell d σ.1, A_σ, Q_σ, c_σ, b_σ, W_σ,
    fun σ ↦ ⟨⟨σ.2.2.choose.1, ⟨σ.2.2.choose, σ.2.2.choose_spec.1, rfl⟩⟩,
      isConvexPolyhedron_zCell d σ.1⟩,
    iUnion_zCell_eq_univ d, hQ_σ, hprox_σ, hf_σ, horth_σ, hW_σ⟩

/-- The proximal operator `proxOp f γ` of a convex PLQ function `f` with `γ > 0` is piecewise
affine (Rockafellar--Wets, Proposition 12.30(d)). -/
theorem isPiecewiseAffine_proxOp_of_isPLQ {n : ℕ} {f : Euc n → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f)
    {γ : ℝ} (hγ : 0 < γ) : IsPiecewiseAffine (proxOp f γ) := by
  obtain ⟨ι, _, Z, A, _, _, _, _, hZ, hcover, _, hprox, _, _, _⟩ :=
    plq_proxOp_chamber_data hf_g0 hf_plq hγ
  exact isPiecewiseAffine_of_finite_cover Z A (fun i ↦ (hZ i).2) hcover hprox

/-- The reflector operator `reflectOp f γ` of a convex PLQ function `f` with `γ > 0` is piecewise
affine. -/
theorem isPiecewiseAffine_reflectOp_of_isPLQ {n : ℕ} {f : Euc n → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f)
    {γ : ℝ} (hγ : 0 < γ) : IsPiecewiseAffine (reflectOp f γ) := by
  rw [show reflectOp f γ = (2 : ℝ) • proxOp f γ - id from funext fun x ↦ reflectOp_apply f γ x]
  exact ((isPiecewiseAffine_proxOp_of_isPLQ hf_g0 hf_plq hγ).smul (2 : ℝ)).sub
    (isPiecewiseAffine_id n)

/-- The characteristic indicator `VariationalAnalysis.charIndicator S` of a nonempty convex
polyhedron is PLQ. -/
theorem isPLQFunction_charIndicator {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_poly : TauCeti.IsConvexPolyhedron S) :
    IsPLQFunction (VariationalAnalysis.charIndicator S) := by
  classical
  refine ⟨VariationalAnalysis.charIndicator_ne_bot S, 1, fun _ ↦ S, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ 0, fun _ ↦ ⟨hS_ne, hS_poly, Matrix.isSymm_zero⟩, ?_, fun _ x hx ↦ by simp [hx]⟩
  rw [VariationalAnalysis.setOf_charIndicator_ne_top, Set.iUnion_const]

/-- The Euclidean orthogonal projection `projPoly` onto a nonempty convex polyhedron is piecewise
affine. -/
theorem isPiecewiseAffine_projPoly {n : ℕ} {S : Set (Euc n)} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_poly : TauCeti.IsConvexPolyhedron S) :
    IsPiecewiseAffine (projPoly S hS_ne hS_closed hS_conv) := by
  have hg0 : VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator S) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.mpr ⟨hS_ne, hS_closed, hS_conv⟩
  have heq :
      projPoly S hS_ne hS_closed hS_conv = proxOp (VariationalAnalysis.charIndicator S) 1 := by
    funext x; rw [proxOp_apply_of_pos _ zero_lt_one]
    change projPoly S hS_ne hS_closed hS_conv x =
      VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator S) 1 x
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hg0.isProperPotential
      hg0.convex_epigraph hg0.lowerSemicontinuous (zero_lt_one : (0 : ℝ≥0) < 1),
      VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    have hp := (GameTheory.eq_hilbertProjection_iff hS_ne hS_closed.isComplete hS_conv).mp
      (projPoly_def S hS_ne hS_closed hS_conv x)
    refine ⟨hp.1, fun z hz ↦ ?_⟩
    rw [NNReal.coe_one, inv_one, one_smul, innerₗ_apply_apply, real_inner_comm]; exact hp.2 z hz
  exact heq ▸ isPiecewiseAffine_proxOp_of_isPLQ hg0
    (isPLQFunction_charIndicator hS_ne hS_poly) zero_lt_one

/-! ### Fenchel Conjugate, Affine Closure, and ADMM Dual Objectives -/

/-- The Fenchel conjugate of a convex PLQ function is PLQ (Rockafellar--Wets, Proposition
11.14). -/
theorem isPLQFunction_fenchelConjugate {n : ℕ} {f : Euc n → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f) :
    IsPLQFunction (TauCeti.fenchelConjugate (innerₗ (Euc n)) f) := by
  classical
  obtain ⟨ι, _, Z, A, Qmat, cvec, bval, W, hZ, hZ_cover, hQmat, hprox, hf_eval, horth, hW⟩ :=
    plq_proxOp_chamber_data hf_g0 hf_plq zero_lt_one
  have hQ_symm (idx : ι) : (Qmat idx).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hQmat idx).isHermitian.eq
  let T : ι → (Euc n →ᴬ[ℝ] Euc n) := fun idx ↦ ContinuousAffineMap.id ℝ (Euc n) - A idx
  have hT_sub (idx : ι) (z : Euc n) (hz : z ∈ Z idx) :
      T idx z ∈ TauCeti.subdifferential (innerₗ (Euc n)) f (A idx z) := by
    have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
      hf_g0.isProperPotential hf_g0.convex_epigraph hf_g0.lowerSemicontinuous
      (zero_lt_one : (0 : ℝ≥0) < 1) z
    change (1 : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp f ⟨1, zero_lt_one.le⟩ z) ∈
      TauCeti.subdifferential (innerₗ (Euc n)) f
        (VariationalAnalysis.proximalOp f ⟨1, zero_lt_one.le⟩ z) at hsub
    rwa [← proxOp_apply_of_pos f zero_lt_one, hprox idx z hz, inv_one, one_smul] at hsub
  have hpiece : ∀ idx : ι, ∃ (QStar : Matrix (Fin n) (Fin n) ℝ) (cStar : Euc n) (bStar : ℝ),
      QStar.IsSymm ∧ ∀ v ∈ T idx '' Z idx,
        TauCeti.fenchelConjugate (innerₗ (Euc n)) f v =
          (((1 / 2 : ℝ) * ⟪v, QStar.toEuclideanLin v⟫_ℝ + ⟪cStar, v⟫_ℝ + bStar : ℝ) : EReal) := by
    intro idx
    obtain ⟨z₀, hz₀⟩ := (hZ idx).1; obtain ⟨u', hu'⟩ := hW idx
    let u₀ : Euc n := A idx z₀; let v₀ : Euc n := T idx z₀
    let P_W := (W idx).starProjection; let Q_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (Qmat idx)
    let H := P_W.comp (Q_clm.comp P_W)
    let H_pinv := H.toLinearMap.moorePenroseInverse.toContinuousLinearMap
    let QStar_clm := P_W.comp (H_pinv.comp P_W)
    let QStar := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm QStar_clm
    have hPW_adj : P_W.adjoint = P_W := starProjection_adjoint (W idx)
    have hQ_adj : Q_clm.adjoint = Q_clm := by rw [Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, (hQ_symm idx).eq]
    have hH_adj : H.adjoint = H := by simp only [H, ContinuousLinearMap.adjoint_comp, hPW_adj,
      hQ_adj, ContinuousLinearMap.comp_assoc]
    have hH_pinv_adj : H_pinv.adjoint = H_pinv := ContinuousLinearMap.ext fun x ↦ by
      have heq : H.toLinearMap.moorePenroseInverse.adjoint = H.toLinearMap.moorePenroseInverse := by
        rw [← LinearMap.moorePenroseInverse_adjoint,
          ContinuousLinearMap.adjoint_toLinearMap, hH_adj]
      exact LinearMap.congr_fun ((ContinuousLinearMap.adjoint_toLinearMap H_pinv).trans heq) x
    have hQStar_adj : QStar_clm.adjoint = QStar_clm := by simp only [QStar_clm,
      ContinuousLinearMap.adjoint_comp, hPW_adj, hH_pinv_adj, ContinuousLinearMap.comp_assoc]
    let cStar : Euc n := u₀ - QStar_clm v₀
    let bStar : ℝ := (1 / 2 : ℝ) * ⟪v₀, QStar_clm v₀⟫_ℝ - (1 / 2 : ℝ) * ⟪u₀, Q_clm u₀⟫_ℝ -
      ⟪cvec idx, u₀⟫_ℝ - bval idx
    refine ⟨QStar, cStar, bStar, isSymm_toEuclideanCLM_symm QStar_clm hQStar_adj, ?_⟩
    rintro v ⟨z, hz, rfl⟩
    let u : Euc n := A idx z; let d : Euc n := u - u₀
    have hdW : d ∈ W idx := by simpa [d, u, u₀] using (W idx).sub_mem (hu' z hz) (hu' z₀ hz₀)
    have hPWd : P_W d = d := (W idx).starProjection_eq_self_iff.mpr hdW
    have hr₀ : v₀ - (Q_clm u₀ + cvec idx) ∈ (W idx)ᗮ := by
      simpa [v₀, u₀, T, Q_clm] using horth idx z₀ hz₀
    have hr : T idx z - (Q_clm u + cvec idx) ∈ (W idx)ᗮ := by
      simpa [u, T, Q_clm] using horth idx z hz
    have hdiff_orth : (T idx z - v₀) - Q_clm d ∈ (W idx)ᗮ := by
      have h1 := (W idx)ᗮ.sub_mem hr hr₀; convert h1 using 1; simp only [d, map_sub]; abel
    have hPW_diff : P_W (T idx z - v₀) = H d := by
      have h0 : P_W ((T idx z - v₀) - Q_clm d) = 0 :=
        (W idx).eq_starProjection_of_mem_orthogonal (W idx).zero_mem
          (by rw [sub_zero]; exact hdiff_orth)
      rw [map_sub, sub_eq_zero] at h0; simp only [H, ContinuousLinearMap.comp_apply, hPWd, h0]
    have hdv₀ : ⟪d, v₀⟫_ℝ = ⟪d, Q_clm u₀ + cvec idx⟫_ℝ := by
      have h0 := ((W idx).mem_orthogonal _).mp hr₀ d hdW; rw [inner_sub_right] at h0; linarith
    have hdv_diff : ⟪d, T idx z - v₀⟫_ℝ = ⟪d, Q_clm d⟫_ℝ := by
      have h0 := ((W idx).mem_orthogonal _).mp hdiff_orth d hdW
      rw [inner_sub_right] at h0; linarith
    have hdQd : ⟪d, Q_clm d⟫_ℝ = ⟪T idx z - v₀, QStar_clm (T idx z - v₀)⟫_ℝ := by
      have h1 : ⟪d, Q_clm d⟫_ℝ = ⟪d, H d⟫_ℝ := by
        dsimp only [H]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPWd,
          ← (W idx).inner_starProjection_left_eq_right d (Q_clm d), hPWd]
      have h2 : ⟪T idx z - v₀, QStar_clm (T idx z - v₀)⟫_ℝ = ⟪H d, H_pinv (H d)⟫_ℝ := by
        dsimp only [QStar_clm]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← (W idx).inner_starProjection_left_eq_right (T idx z - v₀)
            (H_pinv (P_W (T idx z - v₀))), hPW_diff]
      have h3 : ⟪H d, H_pinv (H d)⟫_ℝ = ⟪d, H (H_pinv (H d))⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hH_adj]
      have h4 : H (H_pinv (H d)) = H d :=
        (LinearMap.isMoorePenroseInverse_moorePenroseInverse H.toLinearMap).apply_apply_apply d
      rw [h2, h3, h4, h1]
    have hconj_eq := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ (Euc n))
      (hT_sub idx z hz)
    rw [hf_eval idx z hz, innerₗ_apply_apply, ← EReal.coe_sub] at hconj_eq
    rw [hconj_eq, EReal.coe_eq_coe_iff]
    have hQStar_ap (x : Euc n) : QStar.toEuclideanLin x = QStar_clm x := by
      rw [← Matrix.toEuclideanCLM_apply]; simp [QStar]
    have hQ_ap (x : Euc n) : (Qmat idx).toEuclideanLin x = Q_clm x :=
      (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) (Qmat idx) x).symm
    have hQStar_sym (x y : Euc n) : ⟪x, QStar_clm y⟫_ℝ = ⟪QStar_clm x, y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hQStar_adj]
    have hQ_sym (x y : Euc n) : ⟪x, Q_clm y⟫_ℝ = ⟪Q_clm x, y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hQ_adj]
    rw [hQStar_ap, hQ_ap]
    have hu_eq : u = u₀ + d := by dsimp [d]; abel
    have h_quad_u : ⟪u, Q_clm u⟫_ℝ = ⟪u₀, Q_clm u₀⟫_ℝ + 2 * ⟪d, Q_clm u₀⟫_ℝ + ⟪d, Q_clm d⟫_ℝ := by
      conv_lhs => rw [hu_eq]
      simp only [map_add, inner_add_left, inner_add_right]
      linarith [hQ_sym d u₀, real_inner_comm (Q_clm d) u₀]
    have huv : ⟪u, T idx z⟫_ℝ = ⟪u₀, T idx z⟫_ℝ + ⟪d, v₀⟫_ℝ + ⟪d, T idx z - v₀⟫_ℝ := by
      have h0 : ⟪u₀, v₀⟫_ℝ + ⟪u₀, T idx z - v₀⟫_ℝ = ⟪u₀, T idx z⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      conv_lhs => rw [hu_eq, show T idx z = v₀ + (T idx z - v₀) by abel]
      simp only [inner_add_left, inner_add_right]; linarith [h0]
    have hcu : ⟪cvec idx, u⟫_ℝ = ⟪cvec idx, u₀⟫_ℝ + ⟪d, cvec idx⟫_ℝ := by
      rw [hu_eq, inner_add_right, real_inner_comm (cvec idx) d]
    have hQStar_diff : ⟪T idx z - v₀, QStar_clm (T idx z - v₀)⟫_ℝ =
        ⟪T idx z, QStar_clm (T idx z)⟫_ℝ - 2 * ⟪QStar_clm v₀, T idx z⟫_ℝ +
          ⟪v₀, QStar_clm v₀⟫_ℝ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      linarith [hQStar_sym v₀ (T idx z), real_inner_comm (T idx z) (QStar_clm v₀)]
    rw [huv, hdv₀, hdv_diff, h_quad_u, hcu, inner_add_right]
    rw [hdQd, hQStar_diff] at *
    dsimp only [cStar, bStar]; linarith [show ⟪u₀ - QStar_clm v₀, T idx z⟫_ℝ =
      ⟪u₀, T idx z⟫_ℝ - ⟪QStar_clm v₀, T idx z⟫_ℝ from inner_sub_left _ _ _]
  choose QStar cStar bStar hQStar_symm hQStar_eval using hpiece
  let N := Fintype.card ι; let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨hf_g0.fenchelConjugate.ne_bot, N, fun i ↦ T (e i) '' Z (e i), fun i ↦ QStar (e i),
    fun i ↦ cStar (e i), fun i ↦ bStar (e i),
    fun i ↦ ⟨(hZ (e i)).1.image (T (e i)),
      isConvexPolyhedron_image_affineMap (T (e i)) (hZ (e i)).2, hQStar_symm (e i)⟩,
    ?_, fun i v hv ↦ hQStar_eval (e i) v hv⟩
  ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]; constructor
  · intro hv
    obtain ⟨u, hu⟩ := exists_mem_subdifferential_of_fenchelConjugate_ne_top hf_g0 hf_plq hv
    have hu_prox : proxOp f 1 (u + v) = u := by
      rw [proxOp_apply_of_pos f zero_lt_one]
      change VariationalAnalysis.proximalOp f 1 (u + v) = u
      exact (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hf_g0.isProperPotential
        hf_g0.convex_epigraph hf_g0.lowerSemicontinuous (zero_lt_one : (0 : ℝ≥0) < 1)).mpr
        (by rw [NNReal.coe_one, inv_one, one_smul, add_sub_cancel_left]; exact hu) |>.symm
    obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hZ_cover ▸ Set.mem_univ (u + v))
    refine ⟨e.symm idx, u + v, by simpa using hidx, ?_⟩
    rw [Equiv.apply_symm_apply]
    have hA := (hprox idx (u + v) hidx).symm.trans hu_prox
    simp only [T, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_id, id_eq, hA]; abel
  · rintro ⟨i, z, hz, rfl⟩; rw [hQStar_eval (e i) _ ⟨z, hz, rfl⟩]; exact EReal.coe_ne_top _

/-- Precomposition of a PLQ function with a continuous affine map is PLQ. -/
theorem IsPLQFunction.comp_continuousAffineMap {m n : ℕ} {f : Euc m → EReal}
    (hf : IsPLQFunction f) (T : Euc n →ᴬ[ℝ] Euc m) :
    IsPLQFunction (fun x : Euc n ↦ f (T x)) := by
  classical
  rcases hf with ⟨hbot, k, P, Q, c, b, hP, hdom, heval⟩
  let S := {i : Fin k // (T ⁻¹' P i).Nonempty}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let L := T.contLinear; let v₀ := T 0
  have hT (x : Euc n) : T x = L x + v₀ := congr_fun T.decomp x
  let Q_clm (i : Fin k) := Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i)
  let Q'_clm (i : Fin k) := L.adjoint.comp ((Q_clm i).comp L)
  let Q' (i : Fin k) := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Q'_clm i)
  have hQ'_symm (i : Fin k) : (Q' i).IsSymm := isSymm_toEuclideanCLM_symm (Q'_clm i) <| by
    have hQi : (Q_clm i).adjoint = Q_clm i := by
      rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
        (hP i).2.2.eq]
    simp only [Q'_clm, ContinuousLinearMap.adjoint_comp, hQi, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  let c' (i : Fin k) : Euc n := L.adjoint (Q_clm i v₀ + c i)
  let b' (i : Fin k) : ℝ := (1 / 2 : ℝ) * ⟪v₀, Q_clm i v₀⟫_ℝ + ⟪c i, v₀⟫_ℝ + b i
  refine ⟨fun x ↦ hbot (T x), Fintype.card S, fun j ↦ T ⁻¹' P (e j).1, fun j ↦ Q' (e j).1,
    fun j ↦ c' (e j).1, fun j ↦ b' (e j).1,
    fun j ↦ ⟨(e j).2, (hP (e j).1).2.1.preimage T, hQ'_symm (e j).1⟩, ?_, fun j x hx ↦ ?_⟩
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]; constructor
    · intro hx; have hx' : T x ∈ {y : Euc m | f y ≠ ⊤} := hx; rw [hdom, Set.mem_iUnion] at hx'
      obtain ⟨i, hi⟩ := hx'; exact ⟨e.symm ⟨i, ⟨x, hi⟩⟩, by simpa [e] using hi⟩
    · rintro ⟨j, hj⟩; change T x ∈ {y | f y ≠ ⊤}; rw [hdom]; exact Set.mem_iUnion.mpr ⟨(e j).1, hj⟩
  · dsimp only; rw [heval (e j).1 (T x) hx, EReal.coe_eq_coe_iff, hT x]
    have hQ'_ap : (Q' (e j).1).toEuclideanLin x = L.adjoint (Q_clm (e j).1 (L x)) := by
      rw [← Matrix.toEuclideanCLM_apply]; simp [Q', Q'_clm]
    have hQ_ap (y : Euc m) : (Q (e j).1).toEuclideanLin y = Q_clm (e j).1 y :=
      (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) (Q (e j).1) y).symm
    have h1 : ⟪x, (Q' (e j).1).toEuclideanLin x⟫_ℝ = ⟪L x, Q_clm (e j).1 (L x)⟫_ℝ := by
      rw [hQ'_ap, ContinuousLinearMap.adjoint_inner_right]
    have h2 : ⟪c' (e j).1, x⟫_ℝ = ⟪Q_clm (e j).1 v₀, L x⟫_ℝ + ⟪c (e j).1, L x⟫_ℝ := by
      dsimp only [c']; rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left]
    have h3 : ⟪v₀, Q_clm (e j).1 (L x)⟫_ℝ = ⟪Q_clm (e j).1 v₀, L x⟫_ℝ := by
      rw [← hQ_ap, inner_toEuclideanLin_symm (hP (e j).1).2.2, hQ_ap]
    rw [hQ_ap, h1, h2]; simp only [map_add, inner_add_left, inner_add_right]
    dsimp only [b']; linarith [h3, real_inner_comm (L x) (Q_clm (e j).1 v₀)]

/-- Adding a continuous affine function preserves `IsPLQFunction`. -/
theorem IsPLQFunction.add_affine {n : ℕ} {f : Euc n → EReal} (hf : IsPLQFunction f)
    (q : Euc n) (r : ℝ) :
    IsPLQFunction (fun x : Euc n ↦ f x + ((⟪q, x⟫_ℝ + r : ℝ) : EReal)) := by
  rcases hf with ⟨hbot, k, P, Q, c, b, hP, hdom, heval⟩
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.mpr ⟨hbot x, EReal.coe_ne_bot _⟩, k, P, Q,
    fun i ↦ c i + q, fun i ↦ b i + r, hP, ?_, fun i x hx ↦ ?_⟩
  · ext x; simp only [Set.mem_ofPred_eq, ne_eq, EReal.add_eq_top_iff, EReal.coe_ne_top,
      hbot x, EReal.coe_ne_bot]; rw [← hdom]; simp
  · dsimp only; rw [heval i x hx, ← EReal.coe_add, EReal.coe_eq_coe_iff, inner_add_left]; ring

/-- Precomposition of a function in $\Gamma_0$ with a continuous affine map remains in $\Gamma_0$
provided the precomposition is not identically `⊤`. -/
theorem inGamma0_comp_continuousAffineMap {m n : ℕ} {f : Euc m → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (T : Euc n →ᴬ[ℝ] Euc m)
    (hne : ∃ x : Euc n, f (T x) ≠ ⊤) :
    VariationalAnalysis.InGamma0 (fun x : Euc n ↦ f (T x)) := by
  refine ⟨⟨fun x ↦ hf.ne_bot (T x), hne⟩, hf.lowerSemicontinuous.comp T.continuous, ?_⟩
  intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hT_comb : T (a • x₁ + b • x₂) = a • T x₁ + b • T x₂ := by
    have h := congr_fun T.decomp; simp only [Pi.add_apply, Function.const_apply] at h
    rw [h, h x₁, h x₂, map_add, map_smul, map_smul]
    conv_lhs => rw [show T 0 = a • T 0 + b • T 0 by rw [← add_smul, hab, one_smul]]
    module
  rw [hT_comb]; exact hf.convex_epigraph (x := (T x₁, t₁)) (y := (T x₂, t₂)) h₁ h₂ ha hb hab

/-- For $f \in \Gamma_0$ PLQ, the ADMM dual component $\hat{f}(x) = f^*(-A^\top x) + c^\top x$ is
PLQ. -/
theorem IsPLQFunction.admmDualF {m n₁ : ℕ} {f : Euc n₁ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (hf_plq : IsPLQFunction f)
    (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m) :
    IsPLQFunction (Papers.arxiv_2510_27540.admmDualF f A c) := by
  let T : Euc m →ᴬ[ℝ] Euc n₁ :=
    -(LinearMap.toContinuousLinearMap Aᵀ.toEuclideanLin).toContinuousAffineMap
  have h1 :=
    ((isPLQFunction_fenchelConjugate hf_g0 hf_plq).comp_continuousAffineMap T).add_affine c 0
  rwa [show (fun x : Euc m ↦ TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f (T x) +
      ((⟪c, x⟫_ℝ + 0 : ℝ) : EReal)) = Papers.arxiv_2510_27540.admmDualF f A c from
    funext fun x ↦ by simp [admmDualF_apply, T]] at h1

/-- For $g \in \Gamma_0$ PLQ, the ADMM dual component $\hat{g}(x) = g^*(-B^\top x)$ is PLQ. -/
theorem IsPLQFunction.admmDualG {m n₂ : ℕ} {g : Euc n₂ → EReal}
    (hg_g0 : VariationalAnalysis.InGamma0 g) (hg_plq : IsPLQFunction g)
    (B : Matrix (Fin m) (Fin n₂) ℝ) :
    IsPLQFunction (Papers.arxiv_2510_27540.admmDualG g B) := by
  let T : Euc m →ᴬ[ℝ] Euc n₂ :=
    -(LinearMap.toContinuousLinearMap Bᵀ.toEuclideanLin).toContinuousAffineMap
  have h1 := (isPLQFunction_fenchelConjugate hg_g0 hg_plq).comp_continuousAffineMap T
  rwa [show (fun x : Euc m ↦ TauCeti.fenchelConjugate (innerₗ (Euc n₂)) g (T x)) =
      Papers.arxiv_2510_27540.admmDualG g B from
    funext fun x ↦ by simp [admmDualG_apply, T]] at h1

/-- For $f \in \Gamma_0$, if $\hat{f}$ is somewhere finite then $\hat{f} \in \Gamma_0$. -/
theorem inGamma0_admmDualF {m n₁ : ℕ} {f : Euc n₁ → EReal}
    (hf_g0 : VariationalAnalysis.InGamma0 f) (A : Matrix (Fin m) (Fin n₁) ℝ) (c : Euc m)
    (hne : ∃ x : Euc m, admmDualF f A c x ≠ ⊤) :
    VariationalAnalysis.InGamma0 (admmDualF f A c) := by
  let T : Euc m →ᴬ[ℝ] Euc n₁ :=
    -(LinearMap.toContinuousLinearMap Aᵀ.toEuclideanLin).toContinuousAffineMap
  have hne' : ∃ x : Euc m, TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f (T x) ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, by
      simpa [admmDualF_apply, T, EReal.add_eq_top_iff, hf_g0.fenchelConjugate.ne_bot] using hx⟩
  have h1 := (inGamma0_comp_continuousAffineMap hf_g0.fenchelConjugate T hne').add_affine c 0
  rwa [show (fun x : Euc m ↦ TauCeti.fenchelConjugate (innerₗ (Euc n₁)) f (T x) +
      ((⟪x, c⟫_ℝ + 0 : ℝ) : EReal)) = admmDualF f A c from
    funext fun x ↦ by simp [admmDualF_apply, T, real_inner_comm]] at h1

/-- For $g \in \Gamma_0$, if $\hat{g}$ is somewhere finite then $\hat{g} \in \Gamma_0$. -/
theorem inGamma0_admmDualG {m n₂ : ℕ} {g : Euc n₂ → EReal}
    (hg_g0 : VariationalAnalysis.InGamma0 g) (B : Matrix (Fin m) (Fin n₂) ℝ)
    (hne : ∃ x : Euc m, admmDualG g B x ≠ ⊤) :
    VariationalAnalysis.InGamma0 (admmDualG g B) := by
  let T : Euc m →ᴬ[ℝ] Euc n₂ :=
    -(LinearMap.toContinuousLinearMap Bᵀ.toEuclideanLin).toContinuousAffineMap
  have hne' : ∃ x : Euc m, TauCeti.fenchelConjugate (innerₗ (Euc n₂)) g (T x) ≠ ⊤ := by
    simpa [admmDualG_apply, T] using hne
  have h1 := inGamma0_comp_continuousAffineMap hg_g0.fenchelConjugate T hne'
  rwa [show (fun x : Euc m ↦ TauCeti.fenchelConjugate (innerₗ (Euc n₂)) g (T x)) = admmDualG g B
    from funext fun x ↦ by simp [admmDualG_apply, T]] at h1

end Papers.arxiv_2510_27540
