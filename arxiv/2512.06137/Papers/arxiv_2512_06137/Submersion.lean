module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

-- Provides `scoped[Matrix.Norms.Frobenius]` Frobenius topology & completeness instances:
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Papers.arxiv_2512_06137.Analyticity
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Balanced Manifold, DLN Matrix Metric, and End-to-End Riemannian Submersion

Smooth manifold and `C^∞` Riemannian structures for the deep linear network (DLN) parameter space
`𝕄_d^N`, the invertible matrix manifold `(𝔐_d, g^N)`, and the full-rank balanced submanifold
`(ℳ, ι)`, together with the Riemannian submersion theorem for the end-to-end map
`ϕ : (ℳ, ι) → (𝔐_d, g^N)` (`arXiv:2512.06137v1`).

## Main declarations

* `Papers.«arxiv-2512.06137».DLNParamSpace`, `Papers.«arxiv-2512.06137».endToEndMap`,
  `Papers.«arxiv-2512.06137».balancedSet`,
  `Papers.«arxiv-2512.06137».isUnit_det_endToEndMap_of_mem_balancedSet`: `L²`-Frobenius parameter
  space `𝕄_d^N`, ordered end-to-end product `W_N ⋯ W_1`, and full-rank balanced locus.
* `Papers.«arxiv-2512.06137».invertibleMatricesOpen`,
  `Papers.«arxiv-2512.06137».dlnRiemannianMetric`,
  `Papers.«arxiv-2512.06137».InvertibleMatricesManifold`: open submanifold `𝔐_d = GL_d(ℝ)` of
  `𝕄_d` equipped with the `C^∞` Riemannian metric `g^N`.
* `Papers.«arxiv-2512.06137».fullRankParamsOpen`, `Papers.«arxiv-2512.06137».balanceMap`,
  `Papers.«arxiv-2512.06137».isRegularValue_balanceMap_zero`,
  `Papers.«arxiv-2512.06137».balancedRiemannianMetric`,
  `Papers.«arxiv-2512.06137».BalancedManifold`,
  `Papers.«arxiv-2512.06137».balancedManifoldEquiv`: regular-level submanifold structure and
  Frobenius induced Riemannian metric `ι` on the full-rank balanced locus `ℳ`.
* `Papers.«arxiv-2512.06137».balancedEndToEndMap`,
  `Papers.«arxiv-2512.06137».isRiemannianSubmersion_balancedEndToEndMap`: the end-to-end map
  `ϕ : (ℳ, ι) → (𝔐_d, g^N)` is a `C^∞` Riemannian submersion.

## Source correspondence

* Section 2 (`\label{sec:geometry}`, `chen_kotwal_menon-v2.tex`, lines 476–517):
  - Eqs. (2.1)–(2.2) (lines 477–488): `DLNParamSpace`, `endToEndMap`, `balancedSet`,
    `balanceMap`, `isRegularValue_balanceMap_zero`, `balancedRiemannianMetric`,
    `BalancedManifold`, `balancedManifoldEquiv`.
  - Eqs. (2.3)–(2.4) (`\label{eq:def-gN}`, lines 489–497): `invertibleMatricesOpen`,
    `dlnRiemannianMetric`, `InvertibleMatricesManifold`.
  - Theorem 2.2 (`\label{thm:submersion}`, lines 511–517): `balancedEndToEndMap`,
    `isRiemannianSubmersion_balancedEndToEndMap`.

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Bundle Filter Function Manifold Matrix TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix.Norms.Frobenius Topology

/-! ### 1. DLN Parameter Space, Ordered Layer Products, and Balanced Locus -/

/-- The `N`-layer `d × d` parameter space `𝕄_d^N` equipped with the `L²`-Frobenius inner product
`⟪W, W'⟫ = ∑_{p=1}^N Tr(W_pᵀ W'_p)`. -/
abbrev DLNParamSpace (N d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ)

/-- Frobenius inner product formula on `DLNParamSpace N d`. -/
theorem dlnParamSpace_inner {N d : ℕ} (W W' : DLNParamSpace N d) :
    ⟪W, W'⟫_ℝ = ∑ p : Fin N, ((W.ofLp p)ᵀ * W'.ofLp p).trace := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Squared Frobenius norm formula `‖W‖² = ∑_{p=1}^N Tr(W_pᵀ W_p)` on `DLNParamSpace N d`. -/
theorem dlnParamSpace_norm_sq {N d : ℕ} (W : DLNParamSpace N d) :
    ‖W‖ ^ 2 = ∑ p : Fin N, ((W.ofLp p)ᵀ * W.ofLp p).trace := by
  rw [← real_inner_self_eq_norm_sq, dlnParamSpace_inner]

/-- Ordered partial product `W_{b-1} ⋯ W_a` of layers with indices `a ≤ p < b`
(`1` when `b ≤ a`). -/
def layerRangeProd {N d : ℕ} (W : Fin N → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) :
    (b : ℕ) → b ≤ N → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | b + 1, hb =>
    if a ≤ b then W ⟨b, hb⟩ * layerRangeProd W a b (Nat.le_of_succ_le hb) else 1

private lemma layerRangeProd_of_le {N d : ℕ} (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    {a b : ℕ} (hb : b ≤ N) (hba : b ≤ a) : layerRangeProd W a b hb = 1 := by
  cases b with
  | zero => rfl
  | succ b' => have hnot : ¬ a ≤ b' := by omega
               simp [layerRangeProd, hnot]

private lemma layerRangeProd_succ_right {N d : ℕ} (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    {a b : ℕ} (hb : b + 1 ≤ N) (hab : a ≤ b) :
    layerRangeProd W a (b + 1) hb = W ⟨b, hb⟩ * layerRangeProd W a b (Nat.le_of_succ_le hb) := by
  simp [layerRangeProd, hab]

private lemma layerRangeProd_mul_split {N d : ℕ} (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) (hb : b ≤ N) :
    layerRangeProd W m b hb * layerRangeProd W a m (hmb.trans hb) =
      layerRangeProd W a b hb := by
  induction b with
  | zero => have hm0 : m = 0 := by omega
            subst hm0; simp [layerRangeProd]
  | succ b' ih =>
    rcases eq_or_lt_of_le hmb with rfl | hlt
    · rw [layerRangeProd_of_le W hb le_rfl, Matrix.one_mul]
    · have hmb' : m ≤ b' := by omega
      rw [layerRangeProd_succ_right W hb hmb', layerRangeProd_succ_right W hb (ham.trans hmb'),
        Matrix.mul_assoc, ih hmb' (Nat.le_of_succ_le hb)]

private lemma layerRangeProd_succ_left {N d : ℕ} (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    layerRangeProd W a b hb = layerRangeProd W (a + 1) b hb * W ⟨a, hab.trans_le hb⟩ := by
  rw [← layerRangeProd_mul_split W (Nat.le_succ a) hab hb]; congr 1
  rw [layerRangeProd_succ_right W (hab.trans_le hb) le_rfl,
    layerRangeProd_of_le W (Nat.le_of_succ_le (hab.trans_le hb)) le_rfl, Matrix.mul_one]

/-- The end-to-end matrix map `ϕ(W) = W_{N-1} ⋯ W_0` multiplying the `N` layer matrices in
composition order (`W_N ⋯ W_1` in `1`-indexed notation). -/
def endToEndMap (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  layerRangeProd W 0 N le_rfl

/-- Definitional expansion of `endToEndMap`. -/
theorem endToEndMap_def (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    endToEndMap N d W = layerRangeProd W 0 N le_rfl := by rfl

/-- Factorization of `endToEndMap N d W` across layer `p : Fin N`. -/
theorem endToEndMap_eq_mul_layer {N d : ℕ} (W : Fin N → Matrix (Fin d) (Fin d) ℝ) (p : Fin N) :
    endToEndMap N d W =
      layerRangeProd W (p.1 + 1) N le_rfl * W p * layerRangeProd W 0 p.1 p.2.le := by
  rw [endToEndMap_def, ← layerRangeProd_mul_split W (Nat.zero_le p.1) p.2.le le_rfl,
    layerRangeProd_succ_left W p.2 le_rfl, Matrix.mul_assoc]

/-- The full-rank balanced locus `ℳ ⊆ 𝕄_d^N` where every layer `W_p` has full rank (`det W_p ≠ 0`)
and adjacent layers satisfy `W_{p+1}ᵀ W_{p+1} = W_p W_pᵀ`. -/
def balancedSet (N d : ℕ) : Set (Fin N → Matrix (Fin d) (Fin d) ℝ) :=
  {W | (∀ p : Fin N, IsUnit (W p).det) ∧ ∀ (p : ℕ) (hp : p + 1 < N),
    (W ⟨p + 1, hp⟩)ᵀ * W ⟨p + 1, hp⟩ = W ⟨p, Nat.lt_of_succ_lt hp⟩ * (W ⟨p, Nat.lt_of_succ_lt hp⟩)ᵀ}

@[simp]
theorem mem_balancedSet_iff {N d : ℕ} {W : Fin N → Matrix (Fin d) (Fin d) ℝ} :
    W ∈ balancedSet N d ↔ (∀ p : Fin N, IsUnit (W p).det) ∧ ∀ (p : ℕ) (hp : p + 1 < N),
      (W ⟨p + 1, hp⟩)ᵀ * W ⟨p + 1, hp⟩ =
        W ⟨p, Nat.lt_of_succ_lt hp⟩ * (W ⟨p, Nat.lt_of_succ_lt hp⟩)ᵀ := by rfl

private lemma isUnit_det_layerRangeProd {N d : ℕ} {W : Fin N → Matrix (Fin d) (Fin d) ℝ}
    (hfull : ∀ p : Fin N, IsUnit (W p).det) (a b : ℕ) (hb : b ≤ N) :
    IsUnit (layerRangeProd W a b hb).det := by
  induction b with
  | zero => simp [layerRangeProd]
  | succ b' ih =>
    by_cases hab : a ≤ b'
    · rw [layerRangeProd_succ_right W hb hab, Matrix.det_mul]
      exact (hfull ⟨b', hb⟩).mul (ih (Nat.le_of_succ_le hb))
    · simp [layerRangeProd, hab]

/-- For every full-rank balanced tuple `W ∈ balancedSet N d`, the end-to-end product
`endToEndMap N d W` is invertible (`IsUnit (endToEndMap N d W).det`). -/
theorem isUnit_det_endToEndMap_of_mem_balancedSet {N d : ℕ}
    {W : Fin N → Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ balancedSet N d) :
    IsUnit (endToEndMap N d W).det := isUnit_det_layerRangeProd hW.1 0 N le_rfl

private lemma mul_pow_transpose_mul_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    M * (Mᵀ * M) ^ k * Mᵀ = (M * Mᵀ) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, ← ih]; simp only [Matrix.mul_assoc]

private lemma transpose_mul_pow_self_mul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    Mᵀ * (M * Mᵀ) ^ k * M = (Mᵀ * M) ^ (k + 1) := by
  simpa only [Matrix.transpose_transpose] using mul_pow_transpose_mul_self Mᵀ k

/-- Left-Gram balanced power identity: for balanced `W` and `a < b ≤ N`,
`(W_{b-1} ⋯ W_a)(W_{b-1} ⋯ W_a)ᵀ = (W_{b-1} W_{b-1}ᵀ)^{b - a}`. -/
theorem layerRangeProd_mul_transpose_of_balanced {N d : ℕ}
    {W : Fin N → Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ balancedSet N d)
    {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    layerRangeProd W a b hb * (layerRangeProd W a b hb)ᵀ =
      (W ⟨b - 1, by omega⟩ * (W ⟨b - 1, by omega⟩)ᵀ) ^ (b - a) := by
  induction b with
  | zero => omega
  | succ b' ih =>
    simp only [Nat.add_sub_cancel]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · rw [layerRangeProd_succ_right W hb le_rfl,
        layerRangeProd_of_le W (Nat.le_of_succ_le hb) le_rfl,
        Matrix.mul_one, Nat.add_sub_cancel_left, pow_one]
    · rw [layerRangeProd_succ_right W hb hlt.le, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (W ⟨b', hb⟩), ih hlt (Nat.le_of_succ_le hb)]
      have hbal := hW.2 (b' - 1) (by omega)
      have hidx : (⟨b' - 1 + 1, by omega⟩ : Fin N) = ⟨b', hb⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hbal
      rw [← hbal, mul_pow_transpose_mul_self]; congr 1; omega

/-- Right-Gram balanced power identity: for balanced `W` and `a < b ≤ N`,
`(W_{b-1} ⋯ W_a)ᵀ (W_{b-1} ⋯ W_a) = (W_aᵀ W_a)^{b - a}`. -/
theorem transpose_mul_layerRangeProd_of_balanced {N d : ℕ}
    {W : Fin N → Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ balancedSet N d)
    {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    (layerRangeProd W a b hb)ᵀ * layerRangeProd W a b hb =
      ((W ⟨a, hab.trans_le hb⟩)ᵀ * W ⟨a, hab.trans_le hb⟩) ^ (b - a) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  induction k generalizing a with
  | zero =>
    rw [layerRangeProd_succ_right W hb le_rfl,
      layerRangeProd_of_le W (Nat.le_of_succ_le hb) le_rfl,
      Matrix.mul_one, Nat.add_sub_cancel_left, pow_one]
  | succ m ih =>
    have hlt1 : a < a + (m + 1 + 1) := by omega
    have heq : a + (m + 1 + 1) = (a + 1) + (m + 1) := by omega
    rw [layerRangeProd_succ_left W hlt1 hb, Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (W ⟨a, _⟩)ᵀ]
    have hih := ih (a := a + 1) (by omega) (heq ▸ hb)
    have hprod_eq : layerRangeProd W (a + 1) (a + (m + 1 + 1)) hb =
        layerRangeProd W (a + 1) ((a + 1) + (m + 1)) (heq ▸ hb) := by congr 1
    rw [hprod_eq, hih, hW.2 a (by omega), transpose_mul_pow_self_mul]; congr 1; omega

private lemma orthogonal_conj_diagonal_pow {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (v : Fin d → ℝ) (m : ℕ) :
    (U * Matrix.diagonal v * Uᵀ) ^ m = U * Matrix.diagonal (fun i ↦ v i ^ m) * Uᵀ := by
  have hUgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hUorth : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  induction m with
  | zero => simp [hUorth]
  | succ k ih =>
    rw [pow_succ, ih]
    calc
      (U * Matrix.diagonal (fun i ↦ v i ^ k) * Uᵀ) * (U * Matrix.diagonal v * Uᵀ)
          = U * (Matrix.diagonal (fun i ↦ v i ^ k) * (Uᵀ * U) * Matrix.diagonal v) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ v i ^ (k + 1)) * Uᵀ := by
            rw [hUgram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [pow_succ]

private lemma posSemidefRpow_pow_mul_transpose_of_isUnit_det {N d : ℕ} (hN : 1 ≤ N)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsUnit M.det) (k : ℕ) :
    Matrix.posSemidefRpow ((k : ℝ) / (N : ℝ)) ((M * Mᵀ) ^ N) = (M * Mᵀ) ^ k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D := Matrix.canonicalFullSVD M
  have hD : D.IsFullSVD M := Matrix.isFullSVD_canonicalFullSVD M
  set σ := singularValues M
  have hσ_pos : ∀ i, 0 < σ i := singularValues_pos_of_gl (Matrix.nonsingInvUnit M hM)
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
  have hSigma : D.sigmaMatrix = Matrix.diagonal σ := by
    ext i j
    rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte]; exact singularValues_eq_of_isFullSVD hD i
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); simp [hij, hval]
  have hMMt : M * Mᵀ = D.U * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Uᵀ := by
    have hMeval : M = D.U * Matrix.diagonal σ * D.Vᵀ := by
      rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSigma]
    calc
      M * Mᵀ = D.U * (Matrix.diagonal σ * (D.Vᵀ * D.V) * Matrix.diagonal σ) * D.Uᵀ := by
        rw [hMeval]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Uᵀ := by
        rw [hVgram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [sq]
  have hpowN : (M * Mᵀ) ^ N = D.U * Matrix.diagonal (fun i ↦ (σ i ^ N) ^ 2) * D.Uᵀ := by
    rw [hMMt, orthogonal_conj_diagonal_pow hD.1]; congr 3; funext i
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hpowk : (M * Mᵀ) ^ k = D.U * Matrix.diagonal (fun i ↦ σ i ^ (2 * k)) * D.Uᵀ := by
    rw [hMMt, orthogonal_conj_diagonal_pow hD.1]; congr 3; funext i; rw [← pow_mul]
  rw [hpowN, posSemidefRpow_orthogonal_conj_diagonal_sq hD.1 (fun i ↦ pow_pos (hσ_pos i) N), hpowk]
  congr 3; funext i
  rw [← Real.rpow_natCast (σ i) N, ← Real.rpow_mul (hσ_pos i).le, ← Real.rpow_natCast]
  congr 1; push_cast; field_simp [hN0]

/-- Spectral fractional power identification for suffix products of a full-rank balanced tuple:
`(W_{N-1} ⋯ W_{p+1})(W_{N-1} ⋯ W_{p+1})ᵀ = (X Xᵀ)^{(N - 1 - p)/N}`. -/
theorem suffix_mul_transpose_eq_posSemidefRpow {N d : ℕ} (hN : 1 ≤ N)
    {W : Fin N → Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ balancedSet N d) (p : Fin N) :
    layerRangeProd W (p.1 + 1) N le_rfl * (layerRangeProd W (p.1 + 1) N le_rfl)ᵀ =
      Matrix.posSemidefRpow (((N - 1 - p.1 : ℕ) : ℝ) / (N : ℝ))
        (endToEndMap N d W * (endToEndMap N d W)ᵀ) := by
  have hXXt : endToEndMap N d W * (endToEndMap N d W)ᵀ =
      (W ⟨N - 1, by omega⟩ * (W ⟨N - 1, by omega⟩)ᵀ) ^ N := by
    simpa [endToEndMap_def] using layerRangeProd_mul_transpose_of_balanced hW hN le_rfl
  rw [hXXt, posSemidefRpow_pow_mul_transpose_of_isUnit_det hN (hW.1 ⟨N - 1, by omega⟩)]
  by_cases hp : p.1 + 1 < N
  · rw [layerRangeProd_mul_transpose_of_balanced hW hp le_rfl]
    have heq : N - (p.1 + 1) = N - 1 - p.1 := by omega
    rw [heq]
  · have hpN : N ≤ p.1 + 1 := by omega
    have hzero : N - 1 - p.1 = 0 := by omega
    rw [layerRangeProd_of_le W le_rfl hpN, hzero, pow_zero, Matrix.transpose_one, Matrix.mul_one]

/-- Spectral fractional power identification for prefix products of a full-rank balanced tuple:
`(W_{p-1} ⋯ W_0)ᵀ (W_{p-1} ⋯ W_0) = (Xᵀ X)^{p / N}`. -/
theorem transpose_mul_prefix_eq_posSemidefRpow {N d : ℕ} (hN : 1 ≤ N)
    {W : Fin N → Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ balancedSet N d) (p : Fin N) :
    (layerRangeProd W 0 p.1 p.2.le)ᵀ * layerRangeProd W 0 p.1 p.2.le =
      Matrix.posSemidefRpow ((p.1 : ℝ) / (N : ℝ))
        ((endToEndMap N d W)ᵀ * endToEndMap N d W) := by
  rcases p with ⟨pv, hpv⟩
  have hXtX : (endToEndMap N d W)ᵀ * endToEndMap N d W =
      (((W ⟨0, hN⟩)ᵀ) * ((W ⟨0, hN⟩)ᵀ)ᵀ) ^ N := by
    simpa [endToEndMap_def] using transpose_mul_layerRangeProd_of_balanced hW hN le_rfl
  have hdet0 : IsUnit ((W ⟨0, hN⟩)ᵀ).det := by rw [Matrix.det_transpose]; exact hW.1 ⟨0, hN⟩
  rw [hXtX, posSemidefRpow_pow_mul_transpose_of_isUnit_det hN hdet0]
  by_cases hp : 0 < pv
  · simpa using transpose_mul_layerRangeProd_of_balanced hW hp hpv.le
  · have hp0 : pv = 0 := by omega
    subst hp0; simp [layerRangeProd]

/-- Continuous linear functional `M ↦ M i j` on `Matrix (Fin d) (Fin d) ℝ` with the Frobenius norm.
-/
def matrixEntryCLM (d : ℕ) (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j)

@[simp]
theorem matrixEntryCLM_apply (d : ℕ) (i j : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixEntryCLM d i j M = M i j := by rfl

private lemma matrix_eq_sum_entry_single {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro r _ hr; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private def matrixSandwichCLM (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    (matrixEntryCLM d i j).smulRight (A * Matrix.single i j (1 : ℝ) * B)

@[simp]
private lemma matrixSandwichCLM_apply (d : ℕ) (A B Z : Matrix (Fin d) (Fin d) ℝ) :
    matrixSandwichCLM d A B Z = A * Z * B := by
  simp only [matrixSandwichCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, matrixEntryCLM_apply]
  conv_rhs => rw [matrix_eq_sum_entry_single Z]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Entrywise characterization of `ContDiff` into `Matrix (Fin d) (Fin d) ℝ`. -/
theorem contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {k : ℕ∞ω} {F : E → Matrix (Fin d) (Fin d) ℝ} :
    ContDiff ℝ k F ↔ ∀ i j : Fin d, ContDiff ℝ k (fun x ↦ F x i j) := by
  refine ⟨fun h i j ↦ (matrixEntryCLM d i j).contDiff.comp h, fun h ↦ ?_⟩
  rw [funext fun x ↦ matrix_eq_sum_entry_single (F x)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (h i j).smul contDiff_const

/-- Entrywise characterization of `ContDiffOn` into `Matrix (Fin d) (Fin d) ℝ`. -/
theorem contDiffOn_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {k : ℕ∞ω} {F : E → Matrix (Fin d) (Fin d) ℝ} {U : Set E} :
    ContDiffOn ℝ k F U ↔ ∀ i j : Fin d, ContDiffOn ℝ k (fun x ↦ F x i j) U := by
  refine ⟨fun h i j ↦ (matrixEntryCLM d i j).contDiff.comp_contDiffOn h, fun h ↦ ?_⟩
  rw [funext fun x ↦ matrix_eq_sum_entry_single (F x)]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (h i j).smul contDiffOn_const

/-- Entrywise characterization of `HasFDerivAt` into `Matrix (Fin d) (Fin d) ℝ`. -/
theorem hasFDerivAt_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {F : E → Matrix (Fin d) (Fin d) ℝ} {F' : E →L[ℝ] Matrix (Fin d) (Fin d) ℝ} {x : E} :
    HasFDerivAt F F' x ↔
      ∀ i j : Fin d, HasFDerivAt (fun y ↦ F y i j) ((matrixEntryCLM d i j).comp F') x := by
  refine ⟨fun h i j ↦ (matrixEntryCLM d i j).hasFDerivAt.comp x h, fun h ↦ ?_⟩
  have hF' : F' = ∑ i : Fin d, ∑ j : Fin d,
      ((matrixEntryCLM d i j).comp F').smulRight (Matrix.single i j (1 : ℝ)) := by
    ext v a b; simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, matrixEntryCLM_apply]
    exact congrArg (fun M ↦ M a b) (matrix_eq_sum_entry_single (F' v))
  rw [funext fun y ↦ matrix_eq_sum_entry_single (F y), hF']
  exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    (h i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma hasFDerivAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {A B : E → Matrix (Fin d) (Fin d) ℝ} {A' B' : E →L[ℝ] Matrix (Fin d) (Fin d) ℝ}
    {x : E} (hA : HasFDerivAt A A' x) (hB : HasFDerivAt B B' x) :
    HasFDerivAt (fun y ↦ A y * B y)
      ((matrixSandwichCLM d (A x) 1).comp B' + (matrixSandwichCLM d 1 (B x)).comp A') x := by
  rw [hasFDerivAt_matrix_iff] at hA hB ⊢; intro i j; simp_rw [Matrix.mul_apply]
  have hsum : HasFDerivAt (fun y ↦ ∑ m : Fin d, A y i m * B y m j)
      (∑ m : Fin d, (A x i m • ((matrixEntryCLM d m j).comp B') +
        B x m j • ((matrixEntryCLM d i m).comp A'))) x := by
    refine HasFDerivAt.fun_sum fun m _ ↦ ((hA i m).mul (hB m j)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      matrixEntryCLM_apply, smul_eq_mul]
  refine hsum.congr_fderiv ?_
  ext v; simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, matrixEntryCLM_apply, matrixSandwichCLM_apply, Matrix.mul_one,
    Matrix.one_mul, smul_eq_mul, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)

private lemma contDiff_layerRangeProd {N d : ℕ} (a b : ℕ) (hb : b ≤ N) {k : ℕ∞ω} :
    ContDiff ℝ k (fun W : DLNParamSpace N d ↦ layerRangeProd W.ofLp a b hb) := by
  induction b with
  | zero => simpa [layerRangeProd] using contDiff_const
  | succ b' ih =>
    by_cases hab : a ≤ b'
    · simp_rw [layerRangeProd_succ_right _ hb hab]
      have hproj : ContDiff ℝ k (fun W : DLNParamSpace N d ↦ W.ofLp ⟨b', hb⟩) :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨b', hb⟩).contDiff
      have hih := ih (Nat.le_of_succ_le hb); rw [contDiff_matrix_iff] at hproj hih ⊢; intro i j
      simp_rw [Matrix.mul_apply]; exact ContDiff.sum fun m _ ↦ (hproj i m).mul (hih m j)
    · simpa [layerRangeProd, hab] using contDiff_const

/-- Smoothness (`C^k` for all `k`) of `endToEndMap` on `DLNParamSpace N d`. -/
theorem contDiff_endToEndMap (N d : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun W : DLNParamSpace N d ↦ endToEndMap N d W.ofLp) :=
  contDiff_layerRangeProd 0 N le_rfl

/-- Continuous linear map representing the ambient Fréchet derivative of `endToEndMap N d` at `W`:
`Z ↦ ∑_{p=0}^{N-1} (W_{N-1} ⋯ W_{p+1}) Z_p (W_{p-1} ⋯ W_0)`. -/
def endToEndDerivCLM (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    DLNParamSpace N d →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ∑ p : Fin N, (matrixSandwichCLM d (layerRangeProd W (p.1 + 1) N le_rfl)
    (layerRangeProd W 0 p.1 p.2.le)) ∘L
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) p

@[simp]
theorem endToEndDerivCLM_apply (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (Z : DLNParamSpace N d) :
    endToEndDerivCLM N d W Z =
      ∑ p : Fin N,
        layerRangeProd W (p.1 + 1) N le_rfl * Z.ofLp p * layerRangeProd W 0 p.1 p.2.le := by
  simp only [endToEndDerivCLM, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, matrixSandwichCLM_apply]

private lemma hasFDerivAt_layerRangeProd {N d : ℕ} (W : DLNParamSpace N d) (b : ℕ) (hb : b ≤ N) :
    HasFDerivAt (fun U : DLNParamSpace N d ↦ layerRangeProd U.ofLp 0 b hb)
      (∑ p : Fin b, (matrixSandwichCLM d (layerRangeProd W.ofLp (p.1 + 1) b hb)
        (layerRangeProd W.ofLp 0 p.1 (p.2.le.trans hb))) ∘L
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ)
          ⟨p.1, p.2.trans_le hb⟩) W := by
  induction b with
  | zero => simpa [layerRangeProd] using hasFDerivAt_const (1 : Matrix (Fin d) (Fin d) ℝ) W
  | succ b' ih =>
    simp_rw [layerRangeProd_succ_right _ hb (Nat.zero_le b')]
    have hproj : HasFDerivAt (fun U : DLNParamSpace N d ↦ U.ofLp ⟨b', hb⟩)
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨b', hb⟩) W :=
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨b', hb⟩).hasFDerivAt
    refine (hasFDerivAt_matrix_mul hproj (ih (Nat.le_of_succ_le hb))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro Z; rw [Fin.sum_univ_castSucc]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, matrixSandwichCLM_apply, Fin.val_castSucc, Fin.val_last, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ ?_) ?_
    · rw [layerRangeProd_succ_right W.ofLp hb p.2]
      simp only [Nat.succ_eq_add_one, Matrix.mul_assoc]
    · rw [layerRangeProd_of_le W.ofLp hb le_rfl, Matrix.one_mul]

/-- Exact Fréchet derivative of `endToEndMap N d` on `DLNParamSpace N d`. -/
theorem hasFDerivAt_endToEndMap (N d : ℕ) (W : DLNParamSpace N d) :
    HasFDerivAt (fun U : DLNParamSpace N d ↦ endToEndMap N d U.ofLp)
      (endToEndDerivCLM N d W.ofLp) W := by
  simpa [endToEndMap_def, endToEndDerivCLM] using hasFDerivAt_layerRangeProd W N le_rfl

/-- Frobenius adjoint lift `Z_p(P) = (W_{N-1} ⋯ W_{p+1})ᵀ P (W_{p-1} ⋯ W_0)ᵀ` in
`DLNParamSpace N d`. -/
def dlnAdjointLift (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) : DLNParamSpace N d :=
  WithLp.toLp 2 fun p : Fin N ↦
    (layerRangeProd W (p.1 + 1) N le_rfl)ᵀ * P * (layerRangeProd W 0 p.1 p.2.le)ᵀ

@[simp]
theorem dlnAdjointLift_ofLp_apply (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (p : Fin N) :
    (dlnAdjointLift N d W P).ofLp p =
      (layerRangeProd W (p.1 + 1) N le_rfl)ᵀ * P * (layerRangeProd W 0 p.1 p.2.le)ᵀ := by rfl

/-- Adjointness identity `⟪dlnAdjointLift N d W P, U⟫_F = Tr(Pᵀ dϕ_W(U))` on `DLNParamSpace N d`. -/
theorem inner_dlnAdjointLift (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (U : DLNParamSpace N d) :
    ⟪dlnAdjointLift N d W P, U⟫_ℝ = (Pᵀ * endToEndDerivCLM N d W U).trace := by
  rw [dlnParamSpace_inner, endToEndDerivCLM_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [dlnAdjointLift_ofLp_apply]
  set R := layerRangeProd W (p.1 + 1) N le_rfl; set L := layerRangeProd W 0 p.1 p.2.le
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (L * (Pᵀ * R) * U.ofLp p).trace
        = ((L * Pᵀ) * (R * U.ofLp p)).trace := by simp only [Matrix.mul_assoc]
    _ = ((R * U.ofLp p * L) * Pᵀ).trace := by
          rw [Matrix.trace_mul_comm (L * Pᵀ) (R * U.ofLp p)]; simp only [Matrix.mul_assoc]
    _ = (Pᵀ * (R * U.ofLp p * L)).trace := Matrix.trace_mul_comm _ Pᵀ

/-- Action of `endToEndDerivCLM` on `dlnAdjointLift` at a balanced tuple recovers `dlnMetricOp`. -/
theorem endToEndDerivCLM_dlnAdjointLift {N d : ℕ} (hN : 1 ≤ N)
    {W : Fin N → Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ balancedSet N d)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    endToEndDerivCLM N d W (dlnAdjointLift N d W P) =
      dlnMetricOp N d
        (Matrix.nonsingInvUnit (endToEndMap N d W) (isUnit_det_endToEndMap_of_mem_balancedSet hW))
        P := by
  rw [endToEndDerivCLM_apply, dlnMetricOp_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [dlnAdjointLift_ofLp_apply]
  calc
    layerRangeProd W (p.1 + 1) N le_rfl *
        ((layerRangeProd W (p.1 + 1) N le_rfl)ᵀ * P * (layerRangeProd W 0 p.1 p.2.le)ᵀ) *
        layerRangeProd W 0 p.1 p.2.le
        = (layerRangeProd W (p.1 + 1) N le_rfl * (layerRangeProd W (p.1 + 1) N le_rfl)ᵀ) * P *
            ((layerRangeProd W 0 p.1 p.2.le)ᵀ * layerRangeProd W 0 p.1 p.2.le) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [suffix_mul_transpose_eq_posSemidefRpow hN hW p,
            transpose_mul_prefix_eq_posSemidefRpow hN hW p]; rfl

/-- Adjacent-layer cancellation `(W_{q+1})ᵀ Z_{q+1}(P) = Z_q(P) (W_q)ᵀ` for `dlnAdjointLift`
at every parameter tuple `W` (requiring no balance assumption). -/
theorem transpose_mul_dlnAdjointLift_succ {N d : ℕ} (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) {q : ℕ} (hq : q + 1 < N) :
    (W ⟨q + 1, hq⟩)ᵀ * (dlnAdjointLift N d W P).ofLp ⟨q + 1, hq⟩ =
      (dlnAdjointLift N d W P).ofLp ⟨q, Nat.lt_of_succ_lt hq⟩ *
        (W ⟨q, Nat.lt_of_succ_lt hq⟩)ᵀ := by
  simp only [dlnAdjointLift_ofLp_apply]
  rw [layerRangeProd_succ_left W hq le_rfl, layerRangeProd_succ_right W hq.le (Nat.zero_le q),
    Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-! ### 2. Open-Submanifold Riemannian Metrics and `(𝔐_d, g^N)` (`InvertibleMatricesManifold`) -/

private local instance instIsNormableSpaceTangentSpaceModel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y : E) : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, E) y) :=
  instIsNormableSpaceTangentSpace 𝓘(ℝ, E) y

section OpenSubmanifoldMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (U : Opens E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (hB_smooth : ContDiffOn ℝ ∞ B U)
  (hB_symm : ∀ x ∈ U, ∀ v w : E, B x v w = B x w v)
  (hB_pos : ∀ x ∈ U, ∀ v : E, v ≠ 0 → 0 < B x v v)

/-- Construct a `C^∞` Riemannian metric on an open submanifold `U : Opens E` of a
finite-dimensional real normed space `E` from a `C^∞` symmetric positive-definite bilinear form
field `B : E → E →L[ℝ] E →L[ℝ] ℝ` on `U`. -/
def openSubmanifoldRiemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : U ↦ TangentSpace 𝓘(ℝ, E) x) where
  inner := TauCeti.Manifold.restrictOpenTangentSpaceBilinear
    (fun y : E ↦ (B y).bilinearComp (NormedSpace.fromTangentSpace y).toContinuousLinearMap
      (NormedSpace.fromTangentSpace y).toContinuousLinearMap) U
  symm x v w := by
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe]
    exact hB_symm x.1 x.2 _ _
  pos x v hv := by
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe]
    exact hB_pos x.1 x.2 _ ((NormedSpace.fromTangentSpace x.1).map_ne_zero_iff.mpr
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).map_ne_zero_iff.mpr hv))
  isVonNBounded x := by
    let e : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
        (NormedSpace.fromTangentSpace x.1)
    refine (((B x.1).isVonNBounded_setOf_lt_one_of_pos (hB_pos x.1 x.2)).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv; refine ⟨e v, ?_, by simp⟩
    simpa only [Set.mem_ofPred_eq, e, ContinuousLinearEquiv.trans_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe] using hv
  contMDiff x := by
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
    rw [contMDiffAt_section_iff]
    refine (hB_smooth.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    ext v w; dsimp only
    rw [Bundle.trivializationAt_bilinearForm_apply (x₀ := x.1) (x := y) (by simp)]
    have hcc (z : E) : tangentCoordChange 𝓘(ℝ, E) x.1 y y z = z :=
      tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := y) (by simp)
    rw [hcc v, hcc w]; rfl

/-- Fiberwise evaluation of `openSubmanifoldRiemannianMetric` in model coordinates. -/
@[simp]
theorem openSubmanifoldRiemannianMetric_inner (x : U) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (openSubmanifoldRiemannianMetric U B hB_smooth hB_symm hB_pos).inner x v w =
      B x.1 (tangentSpaceCastModel 𝓘(ℝ, E) x v) (tangentSpaceCastModel 𝓘(ℝ, E) x w) := by
  simp only [openSubmanifoldRiemannianMetric,
    TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl

/-- Fiberwise Riemannian inner product on `TauCeti.WithMetric (openSubmanifoldRiemannianMetric ...)`
read through `tangentSpaceCastModel`. -/
theorem inner_withMetric_openSubmanifoldRiemannianMetric
    (p : TauCeti.WithMetric (openSubmanifoldRiemannianMetric U B hB_smooth hB_symm hB_pos))
    (v w : TangentSpace 𝓘(ℝ, E) p) :
    ⟪v, w⟫_ℝ = B p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, E) p v)
      (tangentSpaceCastModel 𝓘(ℝ, E) p w) := by
  rw [TauCeti.WithMetric.inner_def, openSubmanifoldRiemannianMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; rfl

/-- Squared Riemannian norm on `TauCeti.WithMetric (openSubmanifoldRiemannianMetric ...)` read
through `tangentSpaceCastModel`. -/
theorem norm_sq_withMetric_openSubmanifoldRiemannianMetric
    (p : TauCeti.WithMetric (openSubmanifoldRiemannianMetric U B hB_smooth hB_symm hB_pos))
    (v : TangentSpace 𝓘(ℝ, E) p) :
    ‖v‖ ^ 2 = B p.ofWithMetric.1 (tangentSpaceCastModel 𝓘(ℝ, E) p v)
      (tangentSpaceCastModel 𝓘(ℝ, E) p v) := by
  rw [← real_inner_self_eq_norm_sq, inner_withMetric_openSubmanifoldRiemannianMetric]

end OpenSubmanifoldMetric

/-- Openness of the invertible matrix locus `{X : Matrix (Fin d) (Fin d) ℝ | IsUnit X.det}`. -/
theorem isOpen_isUnit_det (d : ℕ) : IsOpen {X : Matrix (Fin d) (Fin d) ℝ | IsUnit X.det} := by
  have hdet : ContDiff ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X.det) :=
    ContDiff.matrix_det fun i j ↦ (matrixEntryCLM d i j).contDiff
  have heq : {X : Matrix (Fin d) (Fin d) ℝ | IsUnit X.det} =
      (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X.det) ⁻¹' {0}ᶜ := by ext X; simp [isUnit_iff_ne_zero]
  exact heq ▸ isOpen_compl_singleton.preimage hdet.continuous

/-- The open submanifold `𝔐_d = {X ∈ 𝕄_d : det X ≠ 0}` of invertible `d × d` real matrices. -/
def invertibleMatricesOpen (d : ℕ) : Opens (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨{X | IsUnit X.det}, isOpen_isUnit_det d⟩

@[simp]
theorem mem_invertibleMatricesOpen_iff {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} :
    X ∈ invertibleMatricesOpen d ↔ IsUnit X.det := by rfl

private lemma posDef_transpose_mul_of_isUnit_det {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) : (Xᵀ * X).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v hv ↦ ?_⟩
  have hXv : X *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul X hX, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i, (X *ᵥ v) i ≠ 0 := Function.ne_iff.mp hXv
  have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin d, ((X *ᵥ v) i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  simp only [star_trivial]; rw [hdot]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

private lemma posDef_mul_transpose_of_isUnit_det {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) : (X * Xᵀ).PosDef := by
  have hXt : IsUnit (Xᵀ).det := by rwa [Matrix.det_transpose]
  simpa only [Matrix.transpose_transpose] using posDef_transpose_mul_of_isUnit_det hXt

private lemma contDiffOn_matrixSandwichCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {k : ℕ∞ω} {A B : E → Matrix (Fin d) (Fin d) ℝ} {U : Set E}
    (hA : ContDiffOn ℝ k A U) (hB : ContDiffOn ℝ k B U) :
    ContDiffOn ℝ k (fun x ↦ matrixSandwichCLM d (A x) (B x)) U := by
  have hrew : (fun x ↦ matrixSandwichCLM d (A x) (B x)) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        ((A x * Matrix.single i j (1 : ℝ) * B x) a b) •
          ((matrixEntryCLM d i j).smulRight (Matrix.single a b (1 : ℝ))) := by
    funext x; apply ContinuousLinearMap.ext; intro Z
    simp only [matrixSandwichCLM, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, matrixEntryCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [matrix_eq_sum_entry_single (A x * Matrix.single i j (1 : ℝ) * B x)]
    simp only [Finset.smul_sum, smul_comm (Z i j)]
  rw [hrew]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  have hM : ContDiffOn ℝ k (fun x ↦ A x * Matrix.single i j (1 : ℝ) * B x) U := by
    rw [contDiffOn_matrix_iff] at hA hB ⊢; intro r c; simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun m _ ↦
      (ContDiffOn.sum fun l _ ↦ (hA r l).mul contDiffOn_const).mul (hB m c)
  exact (contDiffOn_matrix_iff.mp hM a b).smul contDiffOn_const

private def dlnMetricOpRaw (N d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ∑ p ∈ Finset.range N,
    matrixSandwichCLM d
      (Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)) (X * Xᵀ))
      (Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ)) (Xᵀ * X))

private lemma dlnMetricOpRaw_eq_of_isUnit_det {N d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) :
    dlnMetricOpRaw N d X =
      (dlnMetricOp N d (Matrix.nonsingInvUnit X hX)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro P
  change dlnMetricOpRaw N d X P = dlnMetricOp N d (Matrix.nonsingInvUnit X hX) P
  rw [dlnMetricOp_apply]
  simp only [dlnMetricOpRaw, FunLike.coe_sum, Finset.sum_apply, matrixSandwichCLM_apply]; rfl

private lemma dlnMetricOpRaw_inverse_eq {N d : ℕ} (hN : 1 ≤ N) {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) :
    (dlnMetricOpRaw N d X).inverse =
      (dlnMetricInvOp N d (Matrix.nonsingInvUnit X hX)).toContinuousLinearMap := by
  rw [dlnMetricOpRaw_eq_of_isUnit_det hX]
  exact ContinuousLinearMap.inverse_eq
    (ContinuousLinearMap.ext fun Z ↦ dlnMetricOp_dlnMetricInvOp hN (Matrix.nonsingInvUnit X hX) Z)
    (ContinuousLinearMap.ext fun P ↦ dlnMetricInvOp_dlnMetricOp hN (Matrix.nonsingInvUnit X hX) P)

private lemma isInvertible_dlnMetricOpRaw {N d : ℕ} (hN : 1 ≤ N) {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) :
    (dlnMetricOpRaw N d X).IsInvertible := by
  let Xgl := Matrix.nonsingInvUnit X hX
  refine ⟨LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := dlnMetricOp N d Xgl, invFun := dlnMetricInvOp N d Xgl
      left_inv := dlnMetricInvOp_dlnMetricOp hN Xgl
      right_inv := dlnMetricOp_dlnMetricInvOp hN Xgl }, ?_⟩
  rw [dlnMetricOpRaw_eq_of_isUnit_det hX]; rfl

private lemma contDiffOn_dlnMetricOpRaw (N d : ℕ) :
    ContDiffOn ℝ ∞ (dlnMetricOpRaw N d) (invertibleMatricesOpen d : Set _) := by
  have hXXt : ∀ i j : Fin d,
      ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (X * Xᵀ) i j)
        (invertibleMatricesOpen d : Set _) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ ↦
      (matrixEntryCLM d i m).contDiff.contDiffOn.mul (matrixEntryCLM d j m).contDiff.contDiffOn
  have hXtX : ∀ i j : Fin d,
      ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (Xᵀ * X) i j)
        (invertibleMatricesOpen d : Set _) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ ↦
      (matrixEntryCLM d m i).contDiff.contDiffOn.mul (matrixEntryCLM d m j).contDiff.contDiffOn
  refine ContDiffOn.sum fun p _ ↦ contDiffOn_matrixSandwichCLM ?_ ?_
  · exact contDiffOn_matrix_iff.mpr fun i j ↦
      Matrix.contDiffOn_posSemidefRpow_apply_of_posDef _ hXXt
        (fun _ hX ↦ posDef_mul_transpose_of_isUnit_det (mem_invertibleMatricesOpen_iff.mp hX)) i j
  · exact contDiffOn_matrix_iff.mpr fun i j ↦
      Matrix.contDiffOn_posSemidefRpow_apply_of_posDef _ hXtX
        (fun _ hX ↦ posDef_transpose_mul_of_isUnit_det (mem_invertibleMatricesOpen_iff.mp hX)) i j

private def dlnMetricBilinRaw (N d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
    ((dlnMetricOpRaw N d X).inverse (Matrix.single a b 1) i j) •
      ((matrixEntryCLM d i j).smulRight (matrixEntryCLM d a b))

private lemma dlnMetricBilinRaw_apply_of_isUnit_det {N d : ℕ} (hN : 1 ≤ N)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det)
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricBilinRaw N d X Z₁ Z₂ =
      dlnMetric N d (Matrix.nonsingInvUnit X hX) Z₁ Z₂ := by
  let L := dlnMetricInvOp N d (Matrix.nonsingInvUnit X hX)
  have hinv : ∀ M, (dlnMetricOpRaw N d X).inverse M = L M := fun M ↦ by
    rw [dlnMetricOpRaw_inverse_eq hN hX]; rfl
  simp only [dlnMetricBilinRaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, matrixEntryCLM_apply, hinv, smul_eq_mul]
  rw [dlnMetric_def, Matrix.trace]
  change _ = ∑ j : Fin d, (Z₁ᵀ * L Z₂) j j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hLZ₂ : L Z₂ = ∑ a : Fin d, ∑ b : Fin d, Z₂ a b • L (Matrix.single a b 1) := by
    conv_lhs => rw [matrix_eq_sum_entry_single Z₂]
    simp only [map_sum, map_smul]
  rw [hLZ₂, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring

private lemma contDiffOn_dlnMetricBilinRaw {N d : ℕ} (hN : 1 ≤ N) :
    ContDiffOn ℝ ∞ (dlnMetricBilinRaw N d) (invertibleMatricesOpen d : Set _) := by
  have hinv : ContDiffOn ℝ ∞ (fun X ↦ (dlnMetricOpRaw N d X).inverse)
      (invertibleMatricesOpen d : Set _) := fun X hX ↦
    ((isInvertible_dlnMetricOpRaw hN (mem_invertibleMatricesOpen_iff.mp hX)).contDiffAt_map_inverse
      |>.comp X ((contDiffOn_dlnMetricOpRaw N d).contDiffAt
        ((invertibleMatricesOpen d).isOpen.mem_nhds hX))).contDiffWithinAt
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  let evalAB : (Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ) →L[ℝ] ℝ :=
    (matrixEntryCLM d i j).comp
      (ContinuousLinearMap.apply ℝ (Matrix (Fin d) (Fin d) ℝ) (Matrix.single a b (1 : ℝ)))
  exact (evalAB.contDiff.comp_contDiffOn hinv).smul contDiffOn_const

/-- The `C^∞` DLN Riemannian metric `g^N` on the open manifold `invertibleMatricesOpen d` (`1 ≤ N`).
-/
def dlnRiemannianMetric (N d : ℕ) (hN : 1 ≤ N) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ (Matrix (Fin d) (Fin d) ℝ)
      (fun X : invertibleMatricesOpen d ↦ TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :=
  openSubmanifoldRiemannianMetric (invertibleMatricesOpen d) (dlnMetricBilinRaw N d)
    (contDiffOn_dlnMetricBilinRaw hN)
    (fun _ hX Z₁ Z₂ ↦ by
      have hX' := mem_invertibleMatricesOpen_iff.mp hX
      rw [dlnMetricBilinRaw_apply_of_isUnit_det hN hX',
        dlnMetricBilinRaw_apply_of_isUnit_det hN hX', dlnMetric_symm])
    (fun _ hX Z hZ ↦ by
      rw [dlnMetricBilinRaw_apply_of_isUnit_det hN (mem_invertibleMatricesOpen_iff.mp hX)]
      exact dlnMetric_pos hN _ hZ)

/-- Fiberwise formula for `dlnRiemannianMetric` in terms of `dlnMetric`. -/
@[simp]
theorem dlnRiemannianMetric_inner {N d : ℕ} (hN : 1 ≤ N) (X : invertibleMatricesOpen d)
    (v w : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X) :
    (dlnRiemannianMetric N d hN).inner X v w =
      dlnMetric N d (Matrix.nonsingInvUnit X.1 (mem_invertibleMatricesOpen_iff.mp X.2))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X w) := by
  rw [dlnRiemannianMetric, openSubmanifoldRiemannianMetric_inner,
    dlnMetricBilinRaw_apply_of_isUnit_det hN (mem_invertibleMatricesOpen_iff.mp X.2)]

/-- The smooth Riemannian manifold `(𝔐_d, g^N)` of invertible `d × d` real matrices equipped with
the DLN metric `g^N` (`1 ≤ N`). -/
abbrev InvertibleMatricesManifold (N d : ℕ) (hN : 1 ≤ N) : Type :=
  TauCeti.WithMetric (dlnRiemannianMetric N d hN)

/-- Riemannian inner product on `InvertibleMatricesManifold N d hN` read through
`tangentSpaceCastModel`. -/
theorem inner_invertibleMatricesManifold {N d : ℕ} (hN : 1 ≤ N)
    (p : InvertibleMatricesManifold N d hN)
    (v w : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p) :
    ⟪v, w⟫_ℝ =
      dlnMetric N d
        (Matrix.nonsingInvUnit p.ofWithMetric.1
          (mem_invertibleMatricesOpen_iff.mp p.ofWithMetric.2))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p w) := by
  rw [TauCeti.WithMetric.inner_def, dlnRiemannianMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-- Squared Riemannian norm on `InvertibleMatricesManifold N d hN` read through
`tangentSpaceCastModel`. -/
theorem norm_sq_invertibleMatricesManifold {N d : ℕ} (hN : 1 ≤ N)
    (p : InvertibleMatricesManifold N d hN)
    (v : TangentSpace 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p) :
    ‖v‖ ^ 2 =
      dlnMetric N d
        (Matrix.nonsingInvUnit p.ofWithMetric.1
          (mem_invertibleMatricesOpen_iff.mp p.ofWithMetric.2))
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) p v) := by
  rw [← real_inner_self_eq_norm_sq, inner_invertibleMatricesManifold]

/-! ### 3. Full-Rank Balanced Riemannian Submanifold `(ℳ, ι)` (`BalancedManifold`) -/

local instance instFiniteDimensionalSelfAdjointMatrix (d : ℕ) :
    FiniteDimensional ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :=
  FiniteDimensional.of_injective
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    Subtype.val_injective

private def matrixTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add, map_smul' := fun _ _ ↦ by simp }
    1 (fun M ↦ by change ‖Mᵀ‖ ≤ 1 * ‖M‖; rw [one_mul, Matrix.frobenius_norm_transpose])

@[simp]
private lemma matrixTransposeCLM_apply (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    matrixTransposeCLM d M = Mᵀ := rfl

private def symmPartCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ ⟨(1 / 2 : ℝ) • (M + Mᵀ), isSelfAdjoint_iff.mpr <| by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        simp [Matrix.transpose_add, add_comm]⟩
      map_add' := fun A B ↦ by
        ext i j; simp only [AddSubgroup.coe_add, Matrix.add_apply, Matrix.smul_apply,
          Matrix.transpose_apply, smul_eq_mul]; ring
      map_smul' := fun c A ↦ by
        ext i j; change ((1 / 2 : ℝ) • ((c • A) + (c • A)ᵀ)) i j =
          (c • ((1 / 2 : ℝ) • (A + Aᵀ))) i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring }
    1 (fun M ↦ by
      change ‖(1 / 2 : ℝ) • (M + Mᵀ)‖ ≤ 1 * ‖M‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
      linarith [norm_add_le M Mᵀ, Matrix.frobenius_norm_transpose M])

@[simp]
private lemma coe_symmPartCLM_apply (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (symmPartCLM d M : Matrix (Fin d) (Fin d) ℝ) = (1 / 2 : ℝ) • (M + Mᵀ) := rfl

/-- Openness of `{W : DLNParamSpace N d | ∀ p, IsUnit (W.ofLp p).det}`. -/
theorem isOpen_fullRankParams (N d : ℕ) :
    IsOpen {W : DLNParamSpace N d | ∀ p : Fin N, IsUnit (W.ofLp p).det} := by
  have heq : {W : DLNParamSpace N d | ∀ p : Fin N, IsUnit (W.ofLp p).det} =
      ⋂ p : Fin N, (PiLp.proj (p := 2) (𝕜 := ℝ)
        (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) p) ⁻¹' {X | IsUnit X.det} := by ext W; simp
  exact heq ▸ isOpen_iInter_of_finite fun p ↦ (isOpen_isUnit_det d).preimage
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) p).continuous

/-- The open full-rank parameter space `{W ∈ 𝕄_d^N : ∀ p, det W_p ≠ 0}`. -/
def fullRankParamsOpen (N d : ℕ) : Opens (DLNParamSpace N d) :=
  ⟨{W | ∀ p : Fin N, IsUnit (W.ofLp p).det}, isOpen_fullRankParams N d⟩

@[simp]
theorem mem_fullRankParamsOpen_iff {N d : ℕ} {W : DLNParamSpace N d} :
    W ∈ fullRankParamsOpen N d ↔ ∀ p : Fin N, IsUnit (W.ofLp p).det := by rfl

private def balanceMapAmbient (N d : ℕ) (W : DLNParamSpace N d) :
    Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ) := fun q ↦
  ⟨(W.ofLp ⟨q.1 + 1, by omega⟩)ᵀ * W.ofLp ⟨q.1 + 1, by omega⟩ -
    W.ofLp ⟨q.1, by omega⟩ * (W.ofLp ⟨q.1, by omega⟩)ᵀ, isSelfAdjoint_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_sub, Matrix.transpose_mul]⟩

private lemma balanceMapAmbient_eq_symmPartCLM (N d : ℕ) (W : DLNParamSpace N d)
    (q : Fin (N - 1)) :
    balanceMapAmbient N d W q = symmPartCLM d
      ((W.ofLp ⟨q.1 + 1, by omega⟩)ᵀ * W.ofLp ⟨q.1 + 1, by omega⟩ -
        W.ofLp ⟨q.1, by omega⟩ * (W.ofLp ⟨q.1, by omega⟩)ᵀ) := by
  ext i j
  simp only [balanceMapAmbient, coe_symmPartCLM_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.sub_apply,
    smul_eq_mul]; ring

/-- The adjacent-layer balance map `W ↦ ((W_{q+1})ᵀ W_{q+1} - W_q (W_q)ᵀ)_{q=0}^{N-2}` on
`fullRankParamsOpen N d`. -/
def balanceMap (N d : ℕ) (W : fullRankParamsOpen N d) :
    Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  balanceMapAmbient N d W.1

@[simp]
theorem coe_balanceMap_apply (N d : ℕ) (W : fullRankParamsOpen N d) (q : Fin (N - 1)) :
    (balanceMap N d W q : Matrix (Fin d) (Fin d) ℝ) =
      (W.1.ofLp ⟨q.1 + 1, by omega⟩)ᵀ * W.1.ofLp ⟨q.1 + 1, by omega⟩ -
        W.1.ofLp ⟨q.1, by omega⟩ * (W.1.ofLp ⟨q.1, by omega⟩)ᵀ := by rfl

/-- Characterization of `balancedSet N d` via `fullRankParamsOpen N d` and `balanceMap N d = 0`. -/
theorem mem_balancedSet_iff_balanceMap_eq_zero {N d : ℕ} {W : DLNParamSpace N d} :
    W.ofLp ∈ balancedSet N d ↔
      ∃ hW : W ∈ fullRankParamsOpen N d, balanceMap N d ⟨W, hW⟩ = 0 := by
  rw [mem_balancedSet_iff]
  refine ⟨fun ⟨hfull, hbal⟩ ↦ ⟨mem_fullRankParamsOpen_iff.mpr hfull,
      funext fun q ↦ Subtype.ext <| sub_eq_zero.mpr (hbal q.1 (by omega))⟩,
    fun ⟨hfull, hzero⟩ ↦ ⟨mem_fullRankParamsOpen_iff.mp hfull, fun p hp ↦ ?_⟩⟩
  have hmat : (balanceMap N d ⟨W, hfull⟩ ⟨p, by omega⟩ : Matrix (Fin d) (Fin d) ℝ) = 0 :=
    congrArg Subtype.val (congrFun hzero ⟨p, by omega⟩)
  rw [coe_balanceMap_apply] at hmat; exact sub_eq_zero.mp hmat

private lemma contDiff_balanceMapAmbient (N d : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (balanceMapAmbient N d) := by
  refine contDiff_pi.mpr fun q ↦ ?_
  rw [funext fun W ↦ balanceMapAmbient_eq_symmPartCLM N d W q]
  refine (symmPartCLM d).contDiff.comp (contDiff_matrix_iff.mpr fun i j ↦ ?_)
  have hp1 := (PiLp.proj (p := 2) (𝕜 := ℝ)
    (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨q.1 + 1, by omega⟩).contDiff (n := k)
  have hp0 := (PiLp.proj (p := 2) (𝕜 := ℝ)
    (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨q.1, by omega⟩).contDiff (n := k)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact (ContDiff.sum fun m _ ↦ (contDiff_matrix_iff.mp hp1 m i).mul
    (contDiff_matrix_iff.mp hp1 m j)).sub
    (ContDiff.sum fun m _ ↦ (contDiff_matrix_iff.mp hp0 i m).mul
      (contDiff_matrix_iff.mp hp0 j m))

/-- Smoothness (`C^∞`) of `balanceMap N d` on `fullRankParamsOpen N d`. -/
theorem contMDiff_balanceMap (N d : ℕ) :
    ContMDiff 𝓘(ℝ, DLNParamSpace N d)
      𝓘(ℝ, Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) ∞ (balanceMap N d) :=
  (contDiff_balanceMapAmbient N d (k := ∞)).contMDiff.comp
    (contMDiff_subtype_val (U := fullRankParamsOpen N d))

private def balanceDerivCLM (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ) :
    DLNParamSpace N d →L[ℝ] (Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :=
  ContinuousLinearMap.pi fun q : Fin (N - 1) ↦ (symmPartCLM d) ∘L ((2 : ℝ) •
    ((matrixSandwichCLM d (W ⟨q.1 + 1, by omega⟩)ᵀ 1) ∘L
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨q.1 + 1, by omega⟩ -
    (matrixSandwichCLM d 1 (W ⟨q.1, by omega⟩)ᵀ) ∘L
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨q.1, by omega⟩))

@[simp]
private lemma coe_balanceDerivCLM_apply (N d : ℕ) (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (Z : DLNParamSpace N d) (q : Fin (N - 1)) :
    (balanceDerivCLM N d W Z q : Matrix (Fin d) (Fin d) ℝ) =
      ((W ⟨q.1 + 1, by omega⟩)ᵀ * Z.ofLp ⟨q.1 + 1, by omega⟩ +
        (Z.ofLp ⟨q.1 + 1, by omega⟩)ᵀ * W ⟨q.1 + 1, by omega⟩) -
      (W ⟨q.1, by omega⟩ * (Z.ofLp ⟨q.1, by omega⟩)ᵀ +
        Z.ofLp ⟨q.1, by omega⟩ * (W ⟨q.1, by omega⟩)ᵀ) := by
  simp only [balanceDerivCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    smul_apply, sub_apply, matrixSandwichCLM_apply, PiLp.proj_apply, Matrix.mul_one,
    Matrix.one_mul, coe_symmPartCLM_apply, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_balanceMapAmbient (N d : ℕ) (W : DLNParamSpace N d) :
    HasFDerivAt (balanceMapAmbient N d) (balanceDerivCLM N d W.ofLp) W := by
  rw [show balanceMapAmbient N d = fun W q ↦ balanceMapAmbient N d W q from rfl,
    balanceDerivCLM, hasFDerivAt_pi]
  intro q; rw [funext fun U ↦ balanceMapAmbient_eq_symmPartCLM N d U q]
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ)
    (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨q.1 + 1, by omega⟩
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ)
    (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) ⟨q.1, by omega⟩
  have hdiff := (hasFDerivAt_matrix_mul ((matrixTransposeCLM d).hasFDerivAt.comp W P1.hasFDerivAt)
    P1.hasFDerivAt).sub (hasFDerivAt_matrix_mul P0.hasFDerivAt
      ((matrixTransposeCLM d).hasFDerivAt.comp W P0.hasFDerivAt))
  refine ((symmPartCLM d).hasFDerivAt.comp W hdiff).congr_fderiv ?_
  ext Z i j
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, smul_apply, sub_apply, add_apply,
    matrixSandwichCLM_apply, matrixTransposeCLM_apply, P1, P0, PiLp.proj_apply, Matrix.mul_one,
    Matrix.one_mul, coe_symmPartCLM_apply, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring

private def balanceRightInvAux {N d : ℕ} (W : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (S : Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    (p : ℕ) → p < N → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 0
  | q + 1, hq =>
    let Zq := balanceRightInvAux W S q (Nat.lt_of_succ_lt hq)
    (1 / 2 : ℝ) • (((W ⟨q + 1, hq⟩)ᵀ)⁻¹ * ((S ⟨q, by omega⟩ : Matrix (Fin d) (Fin d) ℝ) +
      W ⟨q, Nat.lt_of_succ_lt hq⟩ * Zqᵀ + Zq * (W ⟨q, Nat.lt_of_succ_lt hq⟩)ᵀ))

private lemma balanceDerivCLM_surjective {N d : ℕ} (W : fullRankParamsOpen N d) :
    Function.Surjective (balanceDerivCLM N d W.1.ofLp) := fun S ↦ by
  refine ⟨WithLp.toLp 2 (fun p : Fin N ↦ balanceRightInvAux W.1.ofLp S p.1 p.2), ?_⟩
  funext q; apply Subtype.ext; rw [coe_balanceDerivCLM_apply]; dsimp only [WithLp.ofLp_toLp]
  have hq : q.1 + 1 < N := by omega
  set Zq := balanceRightInvAux W.1.ofLp S q.1 (Nat.lt_of_succ_lt hq)
  set Wq := W.1.ofLp ⟨q.1, by omega⟩
  set Wq1 := W.1.ofLp ⟨q.1 + 1, hq⟩
  set M : Matrix (Fin d) (Fin d) ℝ := (S q : Matrix (Fin d) (Fin d) ℝ) + (Wq * Zqᵀ + Zq * Wqᵀ)
  have hSq_symm : ((S q : Matrix (Fin d) (Fin d) ℝ))ᵀ = (S q : Matrix (Fin d) (Fin d) ℝ) := by
    have hs := isSelfAdjoint_iff.mp (S q).2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hs
  have hMsymm : Mᵀ = M := by
    simp only [M, Matrix.transpose_add, hSq_symm, Matrix.transpose_mul,
      Matrix.transpose_transpose, add_comm (Zq * Wqᵀ)]
  have hdetT : IsUnit (Wq1ᵀ).det := by
    rw [Matrix.det_transpose]; exact mem_fullRankParamsOpen_iff.mp W.2 ⟨q.1 + 1, hq⟩
  have hZq1 : balanceRightInvAux W.1.ofLp S (q.1 + 1) hq = (1 / 2 : ℝ) • ((Wq1ᵀ)⁻¹ * M) := by
    simp only [balanceRightInvAux, M, Wq, Wq1, Zq, add_assoc]
  have hmul : Wq1ᵀ * ((1 / 2 : ℝ) • ((Wq1ᵀ)⁻¹ * M)) = (1 / 2 : ℝ) • M := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mul]
  have hmulT : ((1 / 2 : ℝ) • ((Wq1ᵀ)⁻¹ * M))ᵀ * Wq1 = (1 / 2 : ℝ) • M := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, hMsymm]
      using congrArg Matrix.transpose hmul
  rw [hZq1, hmul, hmulT]; ext i j; dsimp only [M]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma mfderiv_balanceMap_apply {N d : ℕ} (W : fullRankParamsOpen N d)
    (v : TangentSpace 𝓘(ℝ, DLNParamSpace N d) W) :
    mfderiv 𝓘(ℝ, DLNParamSpace N d)
        𝓘(ℝ, Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (balanceMap N d) W v =
      balanceDerivCLM N d W.1.ofLp (tangentSpaceCastModel 𝓘(ℝ, DLNParamSpace N d) W v) := by
  have hcomp : balanceMap N d =
      balanceMapAmbient N d ∘ (Subtype.val : fullRankParamsOpen N d → _) := rfl
  rw [hcomp, TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
    (hasFDerivAt_balanceMapAmbient N d W.1).hasMFDerivAt.mfderiv]; rfl

/-- Every point of `fullRankParamsOpen N d` is a regular point of `balanceMap N d`. -/
theorem isRegularPoint_balanceMap {N d : ℕ} (W : fullRankParamsOpen N d) :
    TauCeti.IsRegularPoint 𝓘(ℝ, DLNParamSpace N d)
      𝓘(ℝ, Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (balanceMap N d) W := by
  rw [TauCeti.isRegularPoint_iff]; intro S
  obtain ⟨Z, hZ⟩ := balanceDerivCLM_surjective W S
  refine ⟨(tangentSpaceCastModel 𝓘(ℝ, DLNParamSpace N d) W).symm Z, ?_⟩
  rw [mfderiv_balanceMap_apply, ContinuousLinearEquiv.apply_symm_apply]; exact hZ

/-- `0` is a regular value of `balanceMap N d` on `fullRankParamsOpen N d`. -/
theorem isRegularValue_balanceMap_zero (N d : ℕ) :
    TauCeti.IsRegularValue 𝓘(ℝ, DLNParamSpace N d)
      𝓘(ℝ, Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (balanceMap N d) 0 :=
  TauCeti.isRegularValue_iff.mpr fun W _ ↦ isRegularPoint_balanceMap W

/-- Intrinsic dimension `dim 𝕄_d^N - dim Sym_d^{N-1}` of the full-rank balanced manifold `ℳ`. -/
def balancedDim (N d : ℕ) : ℕ :=
  @Module.finrank ℝ (DLNParamSpace N d) _
    NormedAddCommGroup.toAddCommGroup.toAddCommMonoid NormedSpace.toModule -
  @Module.finrank ℝ (Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) _
    NormedAddCommGroup.toAddCommGroup.toAddCommMonoid NormedSpace.toModule

/-- Definitional expansion of `balancedDim` in terms of `Module.finrank`. -/
theorem balancedDim_def (N d : ℕ) :
    @Module.finrank ℝ (DLNParamSpace N d) _
      NormedAddCommGroup.toAddCommGroup.toAddCommMonoid NormedSpace.toModule -
    @Module.finrank ℝ (Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) _
      NormedAddCommGroup.toAddCommGroup.toAddCommMonoid NormedSpace.toModule =
      balancedDim N d := by rw [balancedDim]

/-- Pointwise `C^∞` smoothness of `balanceMap N d` along its zero level. -/
theorem contMDiffAt_balanceMap_level (N d : ℕ) (W : fullRankParamsOpen N d)
    (_ : balanceMap N d W = 0) :
    ContMDiffAt 𝓘(ℝ, DLNParamSpace N d)
      𝓘(ℝ, Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) ∞ (balanceMap N d) W :=
  contMDiff_balanceMap N d W

/-- Nominal regular zero-level `{W : fullRankParamsOpen N d // balanceMap N d W = 0}` of the
full-rank balanced locus, isolating `ChartedSpace`/`IsManifold` instances from raw `Subtype`. -/
@[ext]
structure BalancedLevel (N d : ℕ) : Type where
  /-- Underlying full-rank zero-balance parameter point. -/
  toSubtype : {W : fullRankParamsOpen N d // balanceMap N d W = 0}

@[instance_reducible]
instance instTopologicalSpaceBalancedLevel (N d : ℕ) : TopologicalSpace (BalancedLevel N d) :=
  TopologicalSpace.induced BalancedLevel.toSubtype inferInstance

/-- Canonical homeomorphism between `BalancedLevel N d` and its underlying regular-level subtype. -/
@[expose]
def balancedLevelHomeomorph (N d : ℕ) :
    BalancedLevel N d ≃ₜ {W : fullRankParamsOpen N d // balanceMap N d W = 0} where
  toFun := BalancedLevel.toSubtype
  invFun := BalancedLevel.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Non-instance `ChartedSpace` structure on the underlying regular-level subtype of
`BalancedLevel N d`. -/
@[expose, instance_reducible]
def balancedSubtypeCharted (N d : ℕ) :
    ChartedSpace (Fin (balancedDim N d) → ℝ)
      {W : fullRankParamsOpen N d // balanceMap N d W = 0} :=
  TauCeti.regularLevelChartedSpace
    (fun W hW ↦ (contMDiffAt_balanceMap_level N d W hW).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)))
    (isRegularValue_balanceMap_zero N d) (balancedDim_def N d)

private lemma balancedSubtypeManifold (N d : ℕ) :
    let _ := balancedSubtypeCharted N d
    IsManifold 𝓘(ℝ, Fin (balancedDim N d) → ℝ) ∞
      {W : fullRankParamsOpen N d // balanceMap N d W = 0} :=
  TauCeti.isManifold_regularLevel (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    (contMDiffAt_balanceMap_level N d) (isRegularValue_balanceMap_zero N d) (balancedDim_def N d)

@[instance_reducible]
instance instChartedSpaceBalancedLevel (N d : ℕ) :
    ChartedSpace (Fin (balancedDim N d) → ℝ) (BalancedLevel N d) :=
  let _ := balancedSubtypeCharted N d
  (balancedLevelHomeomorph N d).pullbackChartedSpace

instance instIsManifoldBalancedLevel (N d : ℕ) :
    IsManifold 𝓘(ℝ, Fin (balancedDim N d) → ℝ) ∞ (BalancedLevel N d) :=
  let _ := balancedSubtypeCharted N d; let _ := balancedSubtypeManifold N d
  (balancedLevelHomeomorph N d).pullback_isManifold 𝓘(ℝ, Fin (balancedDim N d) → ℝ) ∞

/-- The canonical inclusion `BalancedLevel N d → DLNParamSpace N d`. -/
def balancedInclusion (N d : ℕ) (x : BalancedLevel N d) : DLNParamSpace N d :=
  x.toSubtype.1.1

@[simp]
theorem balancedInclusion_apply (N d : ℕ) (x : BalancedLevel N d) :
    balancedInclusion N d x = x.toSubtype.1.1 := by rfl

/-- Every `x : BalancedLevel N d` belongs to `balancedSet N d`. -/
theorem balancedInclusion_mem_balancedSet {N d : ℕ} (x : BalancedLevel N d) :
    (balancedInclusion N d x).ofLp ∈ balancedSet N d :=
  mem_balancedSet_iff_balanceMap_eq_zero.mpr ⟨x.toSubtype.1.2, x.toSubtype.2⟩

private lemma isImmersionOfComplement_coe_balancedLevel (N d : ℕ) :
    Manifold.IsImmersionOfComplement (Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
      𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, DLNParamSpace N d) ∞
      (fun x : BalancedLevel N d ↦ x.toSubtype.1) := by
  let _ := balancedSubtypeCharted N d; let _ := balancedSubtypeManifold N d
  let e := (balancedLevelHomeomorph N d).pullbackDiffeomorph 𝓘(ℝ, Fin (balancedDim N d) → ℝ) ∞
  have heq : (fun x : BalancedLevel N d ↦ x.toSubtype.1) = Subtype.val ∘ ⇑e :=
    funext fun _ ↦ by simp only [Function.comp_apply, e, Homeomorph.coe_pullbackDiffeomorph]; rfl
  rw [heq]
  exact TauCeti.isImmersionOfComplement_comp_diffeomorph e <|
    TauCeti.isImmersionOfComplement_coe_regularLevel
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      (contMDiffAt_balanceMap_level N d) (isRegularValue_balanceMap_zero N d) (balancedDim_def N d)

/-- The inclusion `BalancedLevel N d → fullRankParamsOpen N d` is a `C^∞` smooth embedding. -/
theorem isSmoothEmbedding_coe_balancedLevel (N d : ℕ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, DLNParamSpace N d) ∞
      (fun x : BalancedLevel N d ↦ x.toSubtype.1) :=
  ⟨(isImmersionOfComplement_coe_balancedLevel N d).isImmersion,
    Topology.IsEmbedding.subtypeVal.comp (balancedLevelHomeomorph N d).isEmbedding⟩

/-- `C^∞` smoothness of `balancedInclusion N d : BalancedLevel N d → DLNParamSpace N d`. -/
theorem contMDiff_balancedInclusion (N d : ℕ) :
    ContMDiff 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, DLNParamSpace N d) ∞
      (balancedInclusion N d) :=
  (contMDiff_subtype_val (U := fullRankParamsOpen N d)).comp
    (isSmoothEmbedding_coe_balancedLevel N d).contMDiff

private lemma mvfderiv_balancedInclusion_eq (N d : ℕ) (x : BalancedLevel N d)
    (v : TangentSpace 𝓘(ℝ, Fin (balancedDim N d) → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) (balancedInclusion N d) x v =
      NormedSpace.fromTangentSpace x.toSubtype.1.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, DLNParamSpace N d)) x.toSubtype.1
          (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, DLNParamSpace N d)
            (fun y : BalancedLevel N d ↦ y.toSubtype.1) x v)) := by
  have hcomp : balancedInclusion N d =
      (Subtype.val : fullRankParamsOpen N d → DLNParamSpace N d) ∘
        (fun y : BalancedLevel N d ↦ y.toSubtype.1) := rfl
  rw [mvfderiv, hcomp,
    mfderiv_comp x ((contMDiff_subtype_val (I := 𝓘(ℝ, DLNParamSpace N d)) (n := ∞)
      (U := fullRankParamsOpen N d)).mdifferentiableAt (by simp))
      ((isSmoothEmbedding_coe_balancedLevel N d).contMDiff.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- Injectivity of the ambient differential `mvfderiv` of `balancedInclusion N d` at every point. -/
theorem injective_mvfderiv_balancedInclusion (N d : ℕ) (x : BalancedLevel N d) :
    Function.Injective (mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) (balancedInclusion N d) x) := by
  intro v w hvw
  rw [mvfderiv_balancedInclusion_eq, mvfderiv_balancedInclusion_eq] at hvw
  have hinj := (isImmersionOfComplement_coe_balancedLevel N d x).mfderiv_injective (by simp)
  exact hinj ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, DLNParamSpace N d))
    x.toSubtype.1).injective ((NormedSpace.fromTangentSpace x.toSubtype.1.1).injective hvw))

private lemma range_mvfderiv_balancedInclusion (N d : ℕ) (x : BalancedLevel N d) :
    LinearMap.range
        (mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) (balancedInclusion N d) x).toLinearMap =
      LinearMap.ker (balanceDerivCLM N d (balancedInclusion N d x).ofLp).toLinearMap := by
  let _ := balancedSubtypeCharted N d; let _ := balancedSubtypeManifold N d
  let e := (balancedLevelHomeomorph N d).pullbackDiffeomorph 𝓘(ℝ, Fin (balancedDim N d) → ℝ) ∞
  have he_coe : (⇑e : BalancedLevel N d → _) = BalancedLevel.toSubtype := by
    simp only [e, Homeomorph.coe_pullbackDiffeomorph]; rfl
  have hes_coe : (⇑e.symm : _ → BalancedLevel N d) = BalancedLevel.mk := by
    simp only [e, Homeomorph.coe_pullbackDiffeomorph_symm]; rfl
  have hto_diff : MDifferentiableAt 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
      𝓘(ℝ, Fin (balancedDim N d) → ℝ) BalancedLevel.toSubtype x :=
    he_coe ▸ e.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hmk_diff : MDifferentiableAt 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
      𝓘(ℝ, Fin (balancedDim N d) → ℝ) BalancedLevel.mk x.toSubtype :=
    hes_coe ▸ e.symm.contMDiff.mdifferentiableAt (x := x.toSubtype) (by simp)
  have he_surj : Function.Surjective (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
      𝓘(ℝ, Fin (balancedDim N d) → ℝ) BalancedLevel.toSubtype x) := fun u ↦ by
    have hcomp := mfderiv_comp x.toSubtype hto_diff hmk_diff
    rw [show BalancedLevel.toSubtype ∘ BalancedLevel.mk = id from rfl, mfderiv_id] at hcomp
    have hcomp_u := congrArg (fun L : _ →L[ℝ] _ ↦ L u) hcomp.symm
    exact ⟨mfderiv _ _ BalancedLevel.mk x.toSubtype u, by simpa using hcomp_u⟩
  have hsub_diff := (TauCeti.isSmoothEmbedding_coe_regularLevel
    (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)) (contMDiffAt_balanceMap_level N d)
    (isRegularValue_balanceMap_zero N d) (balancedDim_def N d)).contMDiff.mdifferentiableAt
    (x := x.toSubtype) (by simp)
  have hker := TauCeti.range_mfderiv_coe_regularLevel
    (fun W hW ↦ (contMDiffAt_balanceMap_level N d W hW).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)))
    (isRegularValue_balanceMap_zero N d) (balancedDim_def N d) x.toSubtype
  have hrange_phi : LinearMap.range (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
      𝓘(ℝ, DLNParamSpace N d) (fun y : BalancedLevel N d ↦ y.toSubtype.1) x).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, DLNParamSpace N d)
        𝓘(ℝ, Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
        (balanceMap N d) x.toSubtype.1).toLinearMap := by
    have hcomp_val : (fun y : BalancedLevel N d ↦ y.toSubtype.1) =
        Subtype.val ∘ BalancedLevel.toSubtype := rfl
    rw [hcomp_val, mfderiv_comp x hsub_diff hto_diff, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp, LinearMap.range_eq_top.mpr he_surj, Submodule.map_top]; exact hker
  ext U; constructor
  · rintro ⟨v, rfl⟩
    change balanceDerivCLM N d (balancedInclusion N d x).ofLp
      (mvfderiv _ (balancedInclusion N d) x v) = 0
    rw [balancedInclusion_apply, mvfderiv_balancedInclusion_eq, NormedSpace.fromTangentSpace_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    change balanceDerivCLM N d x.toSubtype.1.1.ofLp
      (tangentSpaceCastModel 𝓘(ℝ, DLNParamSpace N d) x.toSubtype.1 _) = 0
    rw [← mfderiv_balanceMap_apply]
    have hmem : (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, DLNParamSpace N d)
        (fun y : BalancedLevel N d ↦ y.toSubtype.1) x v) ∈
        LinearMap.ker (mfderiv 𝓘(ℝ, DLNParamSpace N d)
          𝓘(ℝ, Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
          (balanceMap N d) x.toSubtype.1).toLinearMap := hrange_phi ▸ ⟨v, rfl⟩
    exact show _ = (0 : TangentSpace 𝓘(ℝ, _) _) from LinearMap.mem_ker.mp hmem
  · intro hU
    set u := (tangentSpaceCastModel 𝓘(ℝ, DLNParamSpace N d) x.toSubtype.1).symm U
    have hu_mem : u ∈ LinearMap.ker (mfderiv 𝓘(ℝ, DLNParamSpace N d)
        𝓘(ℝ, Fin (N - 1) → selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
        (balanceMap N d) x.toSubtype.1).toLinearMap := by
      change mfderiv _ _ (balanceMap N d) x.toSubtype.1 u = 0
      rw [mfderiv_balanceMap_apply, ContinuousLinearEquiv.apply_symm_apply]
      rwa [balancedInclusion_apply] at hU
    obtain ⟨v, hv⟩ := hrange_phi.symm ▸ hu_mem
    have hv' : mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, DLNParamSpace N d)
        (fun y : BalancedLevel N d ↦ y.toSubtype.1) x v = u := hv
    refine ⟨v, ?_⟩
    change mvfderiv _ (balancedInclusion N d) x v = U
    rw [mvfderiv_balancedInclusion_eq, hv', NormedSpace.fromTangentSpace_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    exact (tangentSpaceCastModel 𝓘(ℝ, DLNParamSpace N d) x.toSubtype.1).apply_symm_apply U

/-- Continuous bilinear form for the `L²`-Frobenius inner product on `DLNParamSpace N d`. -/
def dlnParamInnerBilin (N d : ℕ) : DLNParamSpace N d →L[ℝ] DLNParamSpace N d →L[ℝ] ℝ :=
  ∑ p : Fin N, ∑ i : Fin d, ∑ j : Fin d,
    ((matrixEntryCLM d i j).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) p)).smulRight
    ((matrixEntryCLM d i j).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin N ↦ Matrix (Fin d) (Fin d) ℝ) p))

@[simp] theorem dlnParamInnerBilin_apply (N d : ℕ) (U V : DLNParamSpace N d) :
    dlnParamInnerBilin N d U V = ⟪U, V⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [dlnParamInnerBilin, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    matrixEntryCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul, smul_eq_mul]

/-- Ambient `L²`-Frobenius `ContMDiffRiemannianMetric` on `fullRankParamsOpen N d`. -/
def fullRankFrobeniusMetric (N d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, DLNParamSpace N d) ∞ (DLNParamSpace N d)
      (fun W : fullRankParamsOpen N d ↦ TangentSpace 𝓘(ℝ, DLNParamSpace N d) W) :=
  openSubmanifoldRiemannianMetric (fullRankParamsOpen N d) (fun _ ↦ dlnParamInnerBilin N d)
    contDiffOn_const (fun _ _ U V ↦ by simp [real_inner_comm])
    (fun _ _ U hU ↦ by rw [dlnParamInnerBilin_apply]; exact real_inner_self_pos.mpr hU)

/-- `C^∞` Riemannian metric `ι` on `BalancedLevel N d` induced by `DLNParamSpace N d`. -/
def balancedRiemannianMetric (N d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin (balancedDim N d) → ℝ) ∞ (Fin (balancedDim N d) → ℝ)
      (fun x : BalancedLevel N d ↦ TangentSpace 𝓘(ℝ, Fin (balancedDim N d) → ℝ) x) :=
  (fullRankFrobeniusMetric N d).pullback (fun x : BalancedLevel N d ↦ x.toSubtype.1)
    ((isSmoothEmbedding_coe_balancedLevel N d).contMDiff.of_le (by simp))
    (fun x ↦ (isImmersionOfComplement_coe_balancedLevel N d x).mfderiv_injective (by simp))

/-- Fiberwise formula for `balancedRiemannianMetric`. -/
@[simp] theorem balancedRiemannianMetric_inner (N d : ℕ) (x : BalancedLevel N d)
    (v w : TangentSpace 𝓘(ℝ, Fin (balancedDim N d) → ℝ) x) :
    (balancedRiemannianMetric N d).inner x v w =
      ⟪mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) (balancedInclusion N d) x v,
        mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) (balancedInclusion N d) x w⟫_ℝ := by
  rw [balancedRiemannianMetric, ContMDiffRiemannianMetric.pullback_inner, fullRankFrobeniusMetric,
    openSubmanifoldRiemannianMetric_inner, dlnParamInnerBilin_apply,
    mvfderiv_balancedInclusion_eq, mvfderiv_balancedInclusion_eq]
  simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl

/-- The full-rank balanced Riemannian submanifold `(ℳ, ι)` equipped with its `C^∞` Frobenius
induced metric. -/
abbrev BalancedManifold (N d : ℕ) : Type :=
  TauCeti.WithMetric (balancedRiemannianMetric N d)

/-- Canonical bijection between `BalancedManifold N d` and `{W : DLNParamSpace N d // W.ofLp ∈
balancedSet N d}`. -/
def balancedManifoldEquiv (N d : ℕ) :
    BalancedManifold N d ≃ {W : DLNParamSpace N d // W.ofLp ∈ balancedSet N d} where
  toFun w := ⟨w.ofWithMetric.toSubtype.1.1, balancedInclusion_mem_balancedSet w.ofWithMetric⟩
  invFun W := TauCeti.WithMetric.toWithMetric (balancedRiemannianMetric N d)
    ⟨⟨⟨W.1, (mem_balancedSet_iff_balanceMap_eq_zero.mp W.2).choose⟩,
      (mem_balancedSet_iff_balanceMap_eq_zero.mp W.2).choose_spec⟩⟩
  left_inv _ := TauCeti.WithMetric.ext (BalancedLevel.ext (Subtype.ext (Subtype.ext rfl)))
  right_inv _ := Subtype.ext rfl

@[simp]
theorem balancedManifoldEquiv_apply_coe (N d : ℕ) (w : BalancedManifold N d) :
    ((balancedManifoldEquiv N d w : {W : DLNParamSpace N d // W.ofLp ∈ balancedSet N d}) :
      DLNParamSpace N d) = balancedInclusion N d w.ofWithMetric := by rfl

/-! ### 4. End-to-End Riemannian Submersion (Theorem 2.2, `\label{thm:submersion}`) -/

/-- The end-to-end map `ϕ : (ℳ, ι) → (𝔐_d, g^N)` from the full-rank balanced submanifold to the
invertible matrix manifold (`1 ≤ N`). -/
def balancedEndToEndMap (N d : ℕ) (hN : 1 ≤ N) (w : BalancedManifold N d) :
    InvertibleMatricesManifold N d hN :=
  TauCeti.WithMetric.toWithMetric (dlnRiemannianMetric N d hN)
    ⟨endToEndMap N d (balancedInclusion N d w.ofWithMetric).ofLp,
      mem_invertibleMatricesOpen_iff.mpr (isUnit_det_endToEndMap_of_mem_balancedSet
        (balancedInclusion_mem_balancedSet w.ofWithMetric))⟩

@[simp]
theorem coe_ofWithMetric_balancedEndToEndMap {N d : ℕ} (hN : 1 ≤ N) (w : BalancedManifold N d) :
    ((balancedEndToEndMap N d hN w).ofWithMetric : Matrix (Fin d) (Fin d) ℝ) =
      endToEndMap N d (balancedInclusion N d w.ofWithMetric).ofLp := by rfl

/-- `C^∞` smoothness of `balancedEndToEndMap N d hN`. -/
theorem contMDiff_balancedEndToEndMap (N d : ℕ) (hN : 1 ≤ N) :
    ContMDiff 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞
      (balancedEndToEndMap N d hN) := by
  refine TauCeti.WithMetric.contMDiff_toWithMetric.comp ?_
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (invertibleMatricesOpen d)]
  exact (contDiff_endToEndMap N d (k := ∞)).contMDiff.comp
    ((contMDiff_balancedInclusion N d).comp TauCeti.WithMetric.contMDiff_ofWithMetric)

private lemma tangentSpaceCastModel_mfderiv_balancedEndToEndMap {N d : ℕ} (hN : 1 ≤ N)
    (w : BalancedManifold N d) (v : TangentSpace 𝓘(ℝ, Fin (balancedDim N d) → ℝ) w) :
    tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) (balancedEndToEndMap N d hN w)
        (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
          (balancedEndToEndMap N d hN) w v) =
      endToEndDerivCLM N d (balancedInclusion N d w.ofWithMetric).ofLp
        (mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) (balancedInclusion N d) w.ofWithMetric
          (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
            TauCeti.WithMetric.ofWithMetric w v)) := by
  let φAmb : BalancedManifold N d → Matrix (Fin d) (Fin d) ℝ :=
    (fun W : DLNParamSpace N d ↦ endToEndMap N d W.ofLp) ∘
      balancedInclusion N d ∘ TauCeti.WithMetric.ofWithMetric
  have hcomp_val : (Subtype.val : invertibleMatricesOpen d → Matrix (Fin d) (Fin d) ℝ) ∘
      TauCeti.WithMetric.ofWithMetric ∘ balancedEndToEndMap N d hN = φAmb := rfl
  have hf_diff := (contMDiff_balancedEndToEndMap N d hN w).mdifferentiableAt (by simp)
  have h_of :=
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (balancedEndToEndMap N d hN w)).mdifferentiableAt
  have h_sub := (contMDiff_subtype_val (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)) (n := ∞)
    (U := invertibleMatricesOpen d) (balancedEndToEndMap N d hN w).ofWithMetric).mdifferentiableAt
    (by simp)
  have hlhs : mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) φAmb w v =
      tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) (balancedEndToEndMap N d hN w)
        (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
          (balancedEndToEndMap N d hN) w v) := by
    rw [← hcomp_val, mvfderiv, mfderiv_comp w h_sub (h_of.comp w hf_diff),
      mfderiv_comp w h_of hf_diff]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.mfderiv_subtype_val, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      NormedSpace.fromTangentSpace_apply]
    exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ))
      (balancedEndToEndMap N d hN w).ofWithMetric _
  have hrhs : mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) φAmb w v =
      endToEndDerivCLM N d (balancedInclusion N d w.ofWithMetric).ofLp
        (mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) (balancedInclusion N d) w.ofWithMetric
          (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
            TauCeti.WithMetric.ofWithMetric w v)) := by
    have hbal_d := (contMDiff_balancedInclusion N d w.ofWithMetric).mdifferentiableAt (by simp)
    have hwm_d := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric w).mdifferentiableAt
    dsimp only [φAmb]
    rw [mvfderiv, mfderiv_comp w (hasFDerivAt_endToEndMap N d _).hasMFDerivAt.mdifferentiableAt
      (hbal_d.comp w hwm_d), mfderiv_comp w hbal_d hwm_d,
      (hasFDerivAt_endToEndMap N d _).hasMFDerivAt.mfderiv]; rfl
  exact hlhs.symm.trans hrhs

private lemma dlnAdjointLift_mem_ker_balanceDerivCLM (N d : ℕ)
    (W : Fin N → Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    balanceDerivCLM N d W (dlnAdjointLift N d W P) = 0 := by
  funext q; apply Subtype.ext; rw [coe_balanceDerivCLM_apply]
  have h1 := transpose_mul_dlnAdjointLift_succ W P (q := q.1) (by omega)
  have h2 : ((dlnAdjointLift N d W P).ofLp ⟨q.1 + 1, by omega⟩)ᵀ * W ⟨q.1 + 1, by omega⟩ =
      W ⟨q.1, by omega⟩ * ((dlnAdjointLift N d W P).ofLp ⟨q.1, by omega⟩)ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose h1
  rw [h1, h2, add_comm ((dlnAdjointLift N d W P).ofLp _ * _), sub_self]; rfl

/-- **Theorem 2.2** (`\label{thm:submersion}`): For `1 ≤ N`, the end-to-end map
`ϕ : (ℳ, ι) → (𝔐_d, g^N)` (`balancedEndToEndMap N d hN`) is a `C^∞` Riemannian submersion. -/
theorem isRiemannianSubmersion_balancedEndToEndMap (N d : ℕ) (hN : 1 ≤ N) :
    TauCeti.IsRiemannianSubmersion 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) (balancedEndToEndMap N d hN) := by
  have hLift : ∀ (w : BalancedManifold N d) (P : Matrix (Fin d) (Fin d) ℝ),
      ∃ vP : TangentSpace 𝓘(ℝ, Fin (balancedDim N d) → ℝ) w,
        mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) (balancedInclusion N d) w.ofWithMetric
          (mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
            TauCeti.WithMetric.ofWithMetric w vP) =
          dlnAdjointLift N d (balancedInclusion N d w.ofWithMetric).ofLp P := fun w P ↦ by
    set W0 := (balancedInclusion N d w.ofWithMetric).ofLp
    have hker : dlnAdjointLift N d W0 P ∈ LinearMap.ker (balanceDerivCLM N d W0).toLinearMap :=
      dlnAdjointLift_mem_ker_balanceDerivCLM N d W0 P
    rw [← range_mvfderiv_balancedInclusion N d w.ofWithMetric] at hker; obtain ⟨v₀, hv₀⟩ := hker
    refine ⟨mfderiv _ _ (TauCeti.WithMetric.toWithMetric (balancedRiemannianMetric N d))
      w.ofWithMetric v₀, ?_⟩
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_toWithMetric_apply]; exact hv₀
  have hsurj : ∀ w : BalancedManifold N d, Function.Surjective (mfderiv
      𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      (balancedEndToEndMap N d hN) w) := fun w z ↦ by
    have hW := balancedInclusion_mem_balancedSet w.ofWithMetric
    set Xgl := Matrix.nonsingInvUnit (endToEndMap N d (balancedInclusion N d w.ofWithMetric).ofLp)
      (isUnit_det_endToEndMap_of_mem_balancedSet hW)
    set Z := tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) (balancedEndToEndMap N d hN w) z
    obtain ⟨vP, hvP⟩ := hLift w (dlnMetricInvOp N d Xgl Z)
    refine ⟨vP, (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      (balancedEndToEndMap N d hN w)).injective ?_⟩
    rw [tangentSpaceCastModel_mfderiv_balancedEndToEndMap hN w vP, hvP,
      endToEndDerivCLM_dlnAdjointLift hN hW, dlnMetricOp_dlnMetricInvOp hN Xgl Z]
  refine ⟨((contMDiff_balancedEndToEndMap N d hN).isSubmersionOfComplement_of_surjective_mfderiv
    (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)) hsurj).isSubmersion, fun w v hv ↦ ?_⟩
  set L := mfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
    (balancedEndToEndMap N d hN) w
  set W := balancedInclusion N d w.ofWithMetric
  have hW : W.ofLp ∈ balancedSet N d := balancedInclusion_mem_balancedSet w.ofWithMetric
  set Xgl := Matrix.nonsingInvUnit (endToEndMap N d W.ofLp)
    (isUnit_det_endToEndMap_of_mem_balancedSet hW)
  set Z := tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
    (balancedEndToEndMap N d hN w) (L v)
  set P := dlnMetricInvOp N d Xgl Z; obtain ⟨vP, hvP⟩ := hLift w P
  have hLvP : L vP = L v := (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
      (balancedEndToEndMap N d hN w)).injective <| by
    rw [tangentSpaceCastModel_mfderiv_balancedEndToEndMap hN w vP, hvP,
      endToEndDerivCLM_dlnAdjointLift hN hW P, dlnMetricOp_dlnMetricInvOp hN Xgl Z]
  have hvP_orth : vP ∈ L.kerᗮ := (L.ker.mem_orthogonal vP).mpr fun u hu ↦ by
    have hZu : endToEndDerivCLM N d W.ofLp (mvfderiv 𝓘(ℝ, Fin (balancedDim N d) → ℝ)
        (balancedInclusion N d) w.ofWithMetric
          (mfderiv _ _ TauCeti.WithMetric.ofWithMetric w u)) = 0 := by
      rw [← tangentSpaceCastModel_mfderiv_balancedEndToEndMap hN w u]
      have hLu : L u = 0 := LinearMap.mem_ker.mp hu
      change tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (balancedEndToEndMap N d hN w) (L u) = 0; rw [hLu, map_zero]
    rw [real_inner_comm, TauCeti.WithMetric.inner_def, balancedRiemannianMetric_inner,
      hvP, inner_dlnAdjointLift, hZu, Matrix.mul_zero, Matrix.trace_zero]
  have hv_eq : v = vP := sub_eq_zero.mp <| inner_self_eq_zero.mp <|
    ((L.ker.mem_orthogonal (v - vP)).mp (Submodule.sub_mem _ hv hvP_orth)) (v - vP)
      (LinearMap.mem_ker.mpr (by change L (v - vP) = 0; rw [map_sub, hLvP, sub_self]))
  have hlhs : ‖L v‖ ^ 2 = (Zᵀ * P).trace := by
    rw [norm_sq_invertibleMatricesManifold hN]; exact dlnMetric_def N d Xgl Z Z
  have hrhs : ‖v‖ ^ 2 = (Zᵀ * P).trace := by
    rw [← real_inner_self_eq_norm_sq, hv_eq, TauCeti.WithMetric.inner_def,
      balancedRiemannianMetric_inner, hvP, inner_dlnAdjointLift,
      endToEndDerivCLM_dlnAdjointLift hN hW P, dlnMetricOp_dlnMetricInvOp hN Xgl Z,
      ← Matrix.trace_transpose (Pᵀ * Z), Matrix.transpose_mul, Matrix.transpose_transpose]
  nlinarith [hlhs.trans hrhs.symm, norm_nonneg (L v), norm_nonneg v]

end Papers.arxiv_2512_06137
