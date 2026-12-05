module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.BlockPropagation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Block Pass Bands, Bandgaps, Hyperbolic Fixed Points, and Spectral Regions

Formalization of Section 4.1 (`\label{sec:dos}`, `main.tex:475-505`) of Ammari, Barandun,
Thalhammer, and Uhlmann, *Competing edge and bulk localisation in non-reciprocal disordered
systems* (`arXiv:2507.02096v2`): block pass bands $|\mathrm{tr}\,\tilde{P}_{B_d}(\lambda)|
\le 2$, bandgaps $|\mathrm{tr}\,\tilde{P}_{B_d}(\lambda)| > 2$, equivalence with
`Matrix.GeneralLinearGroup.IsHyperbolic`, projective source/sink fixed points
$s(\tilde{P}_{B_d}(\lambda)), u(\tilde{P}_{B_d}(\lambda)) \in
\mathbb{R}\mathbb{P}^1$ (Footnote 1, `main.tex:476`), the tripartite spectral region
decomposition (`main.tex:500-505`), and the discrepancy witness for unsymmetrised traces.

## Main declarations

- `InBlockPassBand`, `InBlockBandgap`, `inBlockBandgap_iff_isHyperbolic`,
  `exists_abs_trace_blockPropMat_gt_two_and_inBlockPassBand`: pass band, bandgap, hyperbolicity,
  and unsymmetrised trace witness.
- `sourceEigenvalue`, `sinkEigenvalue`, `sourceFixedPoint`, `sinkFixedPoint`,
  `sourceFixedPoint_ne_sinkFixedPoint`, `smul_eq_self_iff_sourceFixedPoint_or_sinkFixedPoint`:
  hyperbolic eigenvalues $|\xi_1| < 1 < |\xi_2|$ and fixed points on $\mathbb{R}\mathbb{P}^1$.
- `SharedPassBand`, `SharedBandgap`, `HybridisationRegion`,
  `sharedPassBand_or_sharedBandgap_or_hybridisationRegion`: tripartite spectral partition.

## Source correspondence

- Block pass band, bandgap, hyperbolicity, and source/sink fixed points: Section 4.1
  (`main.tex:475-476`, Footnote 1).
- Tripartite spectral regions: Section 4.1 (`main.tex:500-505`).

## Formalization notes

In `\label{thm:saxonhutner}` (`main.tex:491`), the block bandgap condition is printed as
$|\mathrm{tr}\,P_{B_d}(\lambda)| > 2$ without the tilde on $P_{B_d}$, whereas
`main.tex:475` defines the block bandgap via $|\mathrm{tr}\,\tilde{P}_{B_d}(\lambda)| > 2$.
`InBlockBandgap` and `SharedBandgap` use `blockSymmPropMat`, while
`exists_abs_trace_blockPropMat_gt_two_and_inBlockPassBand` exhibits a concrete resonator block with
$|\mathrm{tr}\,P_B(\lambda)| > 2$ whose symmetrised matrix $\tilde{P}_B(\lambda)$ is
elliptic with trace $1$.
-/

public section

noncomputable section

open scoped BigOperators Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2507_02096

/-! ### Pass Band, Bandgap, Hyperbolicity, and Source/Sink Fixed Points -/

/-- A frequency $\lambda \in \mathbb{R}$ lies in the pass band of a resonator block $B$ if
$|\mathrm{tr}\,\tilde{P}_B(\lambda)| \le 2$. -/
@[expose] def InBlockPassBand (B : ResonatorBlock) (lambda : ℝ) : Prop :=
  |(blockSymmPropMat B lambda).trace| ≤ 2

@[simp] lemma inBlockPassBand_iff (B : ResonatorBlock) (lambda : ℝ) :
    InBlockPassBand B lambda ↔ |(blockSymmPropMat B lambda).trace| ≤ 2 := by rfl

/-- A frequency $\lambda \in \mathbb{R}$ lies in the bandgap of a resonator block $B$ if
$|\mathrm{tr}\,\tilde{P}_B(\lambda)| > 2$. -/
@[expose] def InBlockBandgap (B : ResonatorBlock) (lambda : ℝ) : Prop :=
  2 < |(blockSymmPropMat B lambda).trace|

@[simp] lemma inBlockBandgap_iff (B : ResonatorBlock) (lambda : ℝ) :
    InBlockBandgap B lambda ↔ 2 < |(blockSymmPropMat B lambda).trace| := by rfl

lemma not_inBlockPassBand_iff_inBlockBandgap (B : ResonatorBlock) (lambda : ℝ) :
    ¬ InBlockPassBand B lambda ↔ InBlockBandgap B lambda := by
  simp [InBlockPassBand, InBlockBandgap]

lemma not_inBlockBandgap_iff_inBlockPassBand (B : ResonatorBlock) (lambda : ℝ) :
    ¬ InBlockBandgap B lambda ↔ InBlockPassBand B lambda := by
  simp [InBlockPassBand, InBlockBandgap]

/-- A frequency lies in the bandgap of $B$ if and only if
$\tilde{P}_B(\lambda) \in \mathrm{SL}(2, \mathbb{R})$ defines a hyperbolic element of
$\mathrm{GL}(2, \mathbb{R})$. -/
theorem inBlockBandgap_iff_isHyperbolic (B : ResonatorBlock) (lambda : ℝ) :
    InBlockBandgap B lambda ↔
      Matrix.GeneralLinearGroup.IsHyperbolic
        (Matrix.SpecialLinearGroup.toGL (blockSymmPropMatSL B lambda)) := by
  rw [inBlockBandgap_iff, Matrix.GeneralLinearGroup.IsHyperbolic, Matrix.IsHyperbolic]
  have hcoe : ((Matrix.SpecialLinearGroup.toGL (blockSymmPropMatSL B lambda) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = blockSymmPropMat B lambda := coe_blockSymmPropMatSL B lambda
  rw [hcoe, Matrix.discr_fin_two, det_blockSymmPropMat, mul_one]
  constructor
  · intro h
    have hsq : (2 : ℝ) ^ 2 < |(blockSymmPropMat B lambda).trace| ^ 2 :=
      pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [sq_abs] at hsq
    linarith
  · intro h
    have hsq : (2 : ℝ) ^ 2 < |(blockSymmPropMat B lambda).trace| ^ 2 := by rw [sq_abs]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hsq

private lemma blockSymmPropMat_standardMonomerBlock (gamma lambda : ℝ) :
    blockSymmPropMat (standardMonomerBlock gamma) lambda =
      Matrix.of ![![Real.exp gamma * (1 - 4 * lambda / zeta (2 * gamma)), 2 * Real.exp (-gamma)],
                  ![-2 * Real.exp gamma * lambda / zeta (2 * gamma), Real.exp (-gamma)]] := by
  rw [blockSymmPropMat_def, ResonatorChain.totalSymmPropMat_def]
  change (standardMonomerBlock gamma).chain.symmPropPrefix lambda 1 = _
  rw [ResonatorChain.symmPropPrefix_succ]
  simp only [standardMonomerBlock_len, zero_lt_one, ↓reduceDIte, ResonatorChain.symmPropPrefix_zero,
    Matrix.mul_one, ResonatorChain.symmPropMatAt_def, symmPropMat_def, propMat_def,
    standardMonomerBlock_speed, standardMonomerBlock_ell, standardMonomerBlock_spacing,
    standardMonomerBlock_gamma]
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  have h1 : (1 / 2 : ℝ) * gamma * 2 = gamma := by ring
  have h2 : gamma * 2 = 2 * gamma := by ring
  have h3 : Real.exp gamma * Real.exp (-gamma * 2) = Real.exp (-gamma) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  have hz : zeta (2 * gamma) ≠ 0 := zeta_ne_zero _
  refine ⟨⟨by field_simp [hz]; ring, by linear_combination 2 * h3⟩, ?_, h3⟩
  field_simp [hz]

/-- For `standardMonomerBlock (-2)`, there exists $\lambda \in \mathbb{R}$ with unsymmetrised trace
$|\mathrm{tr}\,P_B(\lambda)| > 2$ even though $\lambda$ lies strictly inside the pass band
($\mathrm{tr}\,\tilde{P}_B(\lambda) = 1$, so $\tilde{P}_B(\lambda)$ is elliptic). -/
theorem exists_abs_trace_blockPropMat_gt_two_and_inBlockPassBand :
    ∃ (B : ResonatorBlock) (lambda : ℝ),
      2 < |(blockPropMat B lambda).trace| ∧ InBlockPassBand B lambda ∧
        Matrix.GeneralLinearGroup.IsElliptic
          (Matrix.SpecialLinearGroup.toGL (blockSymmPropMatSL B lambda)) := by
  let B := standardMonomerBlock (-2)
  let z := zeta (2 * (-2 : ℝ))
  have hz : z ≠ 0 := zeta_ne_zero _
  have he2 : Real.exp (-2 : ℝ) ≠ 0 := Real.exp_ne_zero _
  let lambda : ℝ := (Real.exp (-2) + Real.exp 2 - 1) * z / (4 * Real.exp (-2))
  have htr : (blockSymmPropMat B lambda).trace = 1 := by
    rw [blockSymmPropMat_standardMonomerBlock, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_neg]
    change Real.exp (-2) * (1 - 4 * lambda / z) + Real.exp 2 = 1
    dsimp [lambda]
    field_simp [hz, he2]
    ring
  refine ⟨B, lambda, ?_, ?_, ?_⟩
  · have hprop : blockPropMat B lambda = Real.exp 2 • blockSymmPropMat B lambda := by
      rw [blockPropMat_def, B.chain.totalPropMat_eq_exp_smul_totalSymmPropMat,
        ← blockSymmPropMat_def]
      congr 2; simp [B]
    rw [hprop, Matrix.trace_smul, htr, smul_eq_mul, mul_one, abs_of_pos (Real.exp_pos 2)]
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  · rw [inBlockPassBand_iff, htr]; norm_num
  · rw [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic]
    have hcoe : ((Matrix.SpecialLinearGroup.toGL (blockSymmPropMatSL B lambda) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = blockSymmPropMat B lambda := coe_blockSymmPropMatSL B lambda
    rw [hcoe, Matrix.discr_fin_two, htr, det_blockSymmPropMat]
    norm_num

/-- Dominant (sink) eigenvalue $\xi_2$ of $\tilde{P}_B(\lambda)$, satisfying $|\xi_2| > 1$ whenever
$\lambda$ lies in the bandgap of $B$. -/
def sinkEigenvalue (B : ResonatorBlock) (lambda : ℝ) : ℝ :=
  let t := (blockSymmPropMat B lambda).trace
  if 0 ≤ t then (t + Real.sqrt (t ^ 2 - 4)) / 2 else (t - Real.sqrt (t ^ 2 - 4)) / 2

lemma sinkEigenvalue_def (B : ResonatorBlock) (lambda : ℝ) :
    sinkEigenvalue B lambda =
      let t := (blockSymmPropMat B lambda).trace
      if 0 ≤ t then (t + Real.sqrt (t ^ 2 - 4)) / 2 else (t - Real.sqrt (t ^ 2 - 4)) / 2 := by rfl

/-- Contracting (source) eigenvalue $\xi_1$ of $\tilde{P}_B(\lambda)$, satisfying $|\xi_1| < 1$
whenever $\lambda$ lies in the bandgap of $B$. -/
def sourceEigenvalue (B : ResonatorBlock) (lambda : ℝ) : ℝ :=
  let t := (blockSymmPropMat B lambda).trace
  if 0 ≤ t then (t - Real.sqrt (t ^ 2 - 4)) / 2 else (t + Real.sqrt (t ^ 2 - 4)) / 2

lemma sourceEigenvalue_def (B : ResonatorBlock) (lambda : ℝ) :
    sourceEigenvalue B lambda =
      let t := (blockSymmPropMat B lambda).trace
      if 0 ≤ t then (t - Real.sqrt (t ^ 2 - 4)) / 2 else (t + Real.sqrt (t ^ 2 - 4)) / 2 := by rfl

lemma sourceEigenvalue_add_sinkEigenvalue (B : ResonatorBlock) (lambda : ℝ) :
    sourceEigenvalue B lambda + sinkEigenvalue B lambda = (blockSymmPropMat B lambda).trace := by
  dsimp [sourceEigenvalue, sinkEigenvalue]; split_ifs <;> ring

lemma sourceEigenvalue_mul_sinkEigenvalue {B : ResonatorBlock} {lambda : ℝ}
    (hgap : InBlockBandgap B lambda) :
    sourceEigenvalue B lambda * sinkEigenvalue B lambda = 1 := by
  have hsq : (4 : ℝ) < (blockSymmPropMat B lambda).trace ^ 2 := by
    have h := pow_lt_pow_left₀ hgap (by norm_num) (by norm_num : 2 ≠ 0)
    rw [sq_abs] at h; linarith
  have hnonneg : 0 ≤ (blockSymmPropMat B lambda).trace ^ 2 - 4 := by linarith
  dsimp [sourceEigenvalue, sinkEigenvalue]
  split_ifs
  · calc ((blockSymmPropMat B lambda).trace -
          Real.sqrt ((blockSymmPropMat B lambda).trace ^ 2 - 4)) / 2 *
        (((blockSymmPropMat B lambda).trace +
          Real.sqrt ((blockSymmPropMat B lambda).trace ^ 2 - 4)) / 2)
        = ((blockSymmPropMat B lambda).trace ^ 2 -
            Real.sqrt ((blockSymmPropMat B lambda).trace ^ 2 - 4) ^ 2) / 4 := by ring
      _ = 1 := by rw [Real.sq_sqrt hnonneg]; ring
  · calc ((blockSymmPropMat B lambda).trace +
          Real.sqrt ((blockSymmPropMat B lambda).trace ^ 2 - 4)) / 2 *
        (((blockSymmPropMat B lambda).trace -
          Real.sqrt ((blockSymmPropMat B lambda).trace ^ 2 - 4)) / 2)
        = ((blockSymmPropMat B lambda).trace ^ 2 -
            Real.sqrt ((blockSymmPropMat B lambda).trace ^ 2 - 4) ^ 2) / 4 := by ring
      _ = 1 := by rw [Real.sq_sqrt hnonneg]; ring

/-- In a block bandgap, the sink eigenvalue satisfies $|\xi_2| > 1$. -/
theorem one_lt_abs_sinkEigenvalue {B : ResonatorBlock} {lambda : ℝ}
    (hgap : InBlockBandgap B lambda) :
    1 < |sinkEigenvalue B lambda| := by
  set t := (blockSymmPropMat B lambda).trace
  have hgap' : 2 < |t| := hgap
  have hsq : 0 < t ^ 2 - 4 := by
    have h := pow_lt_pow_left₀ hgap' (by norm_num) (by norm_num : 2 ≠ 0)
    rw [sq_abs] at h; linarith
  have hsqrt : 0 < Real.sqrt (t ^ 2 - 4) := Real.sqrt_pos.mpr hsq
  rw [sinkEigenvalue_def]
  change 1 < |if 0 ≤ t then (t + Real.sqrt (t ^ 2 - 4)) / 2 else (t - Real.sqrt (t ^ 2 - 4)) / 2|
  split_ifs with ht
  · have ht2 : 2 < t := by rwa [abs_of_nonneg ht] at hgap'
    rw [abs_of_pos (by linarith)]; linarith
  · push Not at ht
    have ht2 : t < -2 := by rw [abs_of_neg ht] at hgap'; linarith
    rw [abs_of_neg (by linarith)]; linarith

/-- In a block bandgap, the source eigenvalue satisfies $|\xi_1| < 1$. -/
theorem abs_sourceEigenvalue_lt_one {B : ResonatorBlock} {lambda : ℝ}
    (hgap : InBlockBandgap B lambda) :
    |sourceEigenvalue B lambda| < 1 := by
  have hmul := sourceEigenvalue_mul_sinkEigenvalue hgap
  have hsink := one_lt_abs_sinkEigenvalue hgap
  have habs := congrArg abs hmul
  rw [abs_mul, abs_one] at habs
  have hpos : 0 < |sinkEigenvalue B lambda| := by linarith
  have heq : |sourceEigenvalue B lambda| = 1 / |sinkEigenvalue B lambda| := by
    field_simp [hpos.ne']; linarith
  rw [heq, div_lt_one hpos]; exact hsink

lemma sourceEigenvalue_ne_sinkEigenvalue {B : ResonatorBlock} {lambda : ℝ}
    (hgap : InBlockBandgap B lambda) :
    sourceEigenvalue B lambda ≠ sinkEigenvalue B lambda := by
  intro heq
  have h1 := abs_sourceEigenvalue_lt_one hgap
  have h2 := one_lt_abs_sinkEigenvalue hgap
  rw [heq] at h1; linarith

private def slEigenvec (M : Matrix (Fin 2) (Fin 2) ℝ) (xi : ℝ) : Fin 2 → ℝ :=
  if M 1 0 ≠ 0 ∨ M 1 1 - xi ≠ 0 then ![xi - M 1 1, M 1 0] else ![M 0 1, xi - M 0 0]

private lemma slEigenvec_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} {xi : ℝ}
    (hdet : M.det = 1) (hxi : |xi| ≠ 1) :
    slEigenvec M xi ≠ 0 := by
  dsimp [slEigenvec]
  split_ifs with h
  · intro h0
    have h1 : xi - M 1 1 = 0 := congrFun h0 0
    have h2 : M 1 0 = 0 := congrFun h0 1
    rcases h with hc | hd
    · exact hc h2
    · exact hd (by linarith)
  · push Not at h
    intro h0
    have h1 : M 0 1 = 0 := congrFun h0 0
    have h2 : xi - M 0 0 = 0 := congrFun h0 1
    have hd : M 1 1 = xi := by linarith [h.2]
    have ha : M 0 0 = xi := by linarith
    rw [Matrix.det_fin_two, ha, hd, h.1, h1] at hdet
    have hsq : |xi| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith
    exact hxi ((sq_eq_sq₀ (abs_nonneg xi) zero_le_one).mp hsq)

private lemma mulVec_slEigenvec {M : Matrix (Fin 2) (Fin 2) ℝ} {xi : ℝ}
    (hdet : M.det = 1) (hchar : xi ^ 2 - M.trace * xi + 1 = 0) :
    M.mulVec (slEigenvec M xi) = xi • slEigenvec M xi := by
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at hchar
  dsimp [slEigenvec]
  split_ifs with h <;> rw [funext_iff, Fin.forall_fin_two] <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
  · exact ⟨by linear_combination -hchar - hdet, by ring⟩
  · exact ⟨by ring, by linear_combination -hchar - hdet⟩

private lemma mk_eq_mk_slEigenvec_of_mulVec {M : Matrix (Fin 2) (Fin 2) ℝ} {xi : ℝ}
    (hdet : M.det = 1) (hxi : |xi| ≠ 1) {w : Fin 2 → ℝ} (hw : w ≠ 0)
    (hmul : M.mulVec w = xi • w) :
    Projectivization.mk ℝ w hw =
      Projectivization.mk ℝ (slEigenvec M xi) (slEigenvec_ne_zero hdet hxi) := by
  have h0 := congrFun hmul 0
  have h1 := congrFun hmul 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  set v := slEigenvec M xi
  have hv : v ≠ 0 := slEigenvec_ne_zero hdet hxi
  have hcross : w 0 * v 1 = w 1 * v 0 := by
    dsimp [v, slEigenvec]
    split_ifs with h <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · linear_combination h1
    · linear_combination -h0
  rw [Projectivization.mk_eq_mk_iff']
  change ∃ c : ℝ, c • v = w
  by_cases hv0 : v 0 ≠ 0
  · refine ⟨w 0 / v 0, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨div_mul_cancel₀ _ hv0, by field_simp [hv0]; linear_combination hcross⟩
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (by ext i; fin_cases i <;> assumption)
    refine ⟨w 1 / v 1, ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, div_mul_cancel₀ _ hv1⟩
    rw [hv0, mul_zero]
    rw [hv0, mul_zero] at hcross
    exact ((mul_eq_zero.mp hcross).resolve_right hv1).symm

lemma sourceEigenvalue_charpoly {B : ResonatorBlock} {lambda : ℝ}
    (hgap : InBlockBandgap B lambda) :
    sourceEigenvalue B lambda ^ 2 -
      (blockSymmPropMat B lambda).trace * sourceEigenvalue B lambda + 1 = 0 := by
  rw [← sourceEigenvalue_add_sinkEigenvalue B lambda, ← sourceEigenvalue_mul_sinkEigenvalue hgap]
  ring

lemma sinkEigenvalue_charpoly {B : ResonatorBlock} {lambda : ℝ}
    (hgap : InBlockBandgap B lambda) :
    sinkEigenvalue B lambda ^ 2 -
      (blockSymmPropMat B lambda).trace * sinkEigenvalue B lambda + 1 = 0 := by
  rw [← sourceEigenvalue_add_sinkEigenvalue B lambda, ← sourceEigenvalue_mul_sinkEigenvalue hgap]
  ring

/-- Source fixed point $s(\tilde{P}_B(\lambda)) \in \mathbb{R}\mathbb{P}^1$ of a block propagation
matrix in its bandgap, given by the projective eigenspace of the contracting eigenvalue
$|\xi_1| < 1$. -/
def sourceFixedPoint (B : ResonatorBlock) (lambda : ℝ) (hgap : InBlockBandgap B lambda) :
    ℙ ℝ (Fin 2 → ℝ) :=
  Projectivization.mk ℝ (slEigenvec (blockSymmPropMat B lambda) (sourceEigenvalue B lambda))
    (slEigenvec_ne_zero (det_blockSymmPropMat B lambda)
      (ne_of_lt (abs_sourceEigenvalue_lt_one hgap)))

/-- Sink fixed point $u(\tilde{P}_B(\lambda)) \in \mathbb{R}\mathbb{P}^1$ of a block propagation
matrix in its bandgap, given by the projective eigenspace of the expanding eigenvalue
$|\xi_2| > 1$. -/
def sinkFixedPoint (B : ResonatorBlock) (lambda : ℝ) (hgap : InBlockBandgap B lambda) :
    ℙ ℝ (Fin 2 → ℝ) :=
  Projectivization.mk ℝ (slEigenvec (blockSymmPropMat B lambda) (sinkEigenvalue B lambda))
    (slEigenvec_ne_zero (det_blockSymmPropMat B lambda)
      (ne_of_gt (one_lt_abs_sinkEigenvalue hgap)))

/-- Existence of a nonzero representative eigenvector for `sourceFixedPoint` with eigenvalue
`sourceEigenvalue B lambda`. -/
theorem exists_rep_sourceFixedPoint (B : ResonatorBlock) (lambda : ℝ)
    (hgap : InBlockBandgap B lambda) :
    ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0),
      Projectivization.mk ℝ v hv = sourceFixedPoint B lambda hgap ∧
        (blockSymmPropMat B lambda).mulVec v = sourceEigenvalue B lambda • v :=
  ⟨_, _, rfl, mulVec_slEigenvec (det_blockSymmPropMat B lambda) (sourceEigenvalue_charpoly hgap)⟩

/-- Existence of a nonzero representative eigenvector for `sinkFixedPoint` with eigenvalue
`sinkEigenvalue B lambda`. -/
theorem exists_rep_sinkFixedPoint (B : ResonatorBlock) (lambda : ℝ)
    (hgap : InBlockBandgap B lambda) :
    ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0),
      Projectivization.mk ℝ v hv = sinkFixedPoint B lambda hgap ∧
        (blockSymmPropMat B lambda).mulVec v = sinkEigenvalue B lambda • v :=
  ⟨_, _, rfl, mulVec_slEigenvec (det_blockSymmPropMat B lambda) (sinkEigenvalue_charpoly hgap)⟩

lemma eq_sourceFixedPoint_of_mulVec {B : ResonatorBlock} {lambda : ℝ}
    (hgap : InBlockBandgap B lambda) {w : Fin 2 → ℝ} (hw : w ≠ 0)
    (hmul : (blockSymmPropMat B lambda).mulVec w = sourceEigenvalue B lambda • w) :
    Projectivization.mk ℝ w hw = sourceFixedPoint B lambda hgap :=
  mk_eq_mk_slEigenvec_of_mulVec (det_blockSymmPropMat B lambda)
    (ne_of_lt (abs_sourceEigenvalue_lt_one hgap)) hw hmul

lemma eq_sinkFixedPoint_of_mulVec {B : ResonatorBlock} {lambda : ℝ}
    (hgap : InBlockBandgap B lambda) {w : Fin 2 → ℝ} (hw : w ≠ 0)
    (hmul : (blockSymmPropMat B lambda).mulVec w = sinkEigenvalue B lambda • w) :
    Projectivization.mk ℝ w hw = sinkFixedPoint B lambda hgap :=
  mk_eq_mk_slEigenvec_of_mulVec (det_blockSymmPropMat B lambda)
    (ne_of_gt (one_lt_abs_sinkEigenvalue hgap)) hw hmul

private lemma sl_smul_vec_eq_mulVec (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    g • v = (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec v := rfl

/-- `sourceFixedPoint` is fixed by the projective action of `blockSymmPropMatSL B lambda`. -/
@[simp] theorem smul_sourceFixedPoint (B : ResonatorBlock) (lambda : ℝ)
    (hgap : InBlockBandgap B lambda) :
    blockSymmPropMatSL B lambda • sourceFixedPoint B lambda hgap =
      sourceFixedPoint B lambda hgap := by
  obtain ⟨v, hv, hmk, hmul⟩ := exists_rep_sourceFixedPoint B lambda hgap
  rw [← hmk, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨sourceEigenvalue B lambda, ?_⟩
  simpa [sl_smul_vec_eq_mulVec] using hmul.symm

/-- `sinkFixedPoint` is fixed by the projective action of `blockSymmPropMatSL B lambda`. -/
@[simp] theorem smul_sinkFixedPoint (B : ResonatorBlock) (lambda : ℝ)
    (hgap : InBlockBandgap B lambda) :
    blockSymmPropMatSL B lambda • sinkFixedPoint B lambda hgap =
      sinkFixedPoint B lambda hgap := by
  obtain ⟨v, hv, hmk, hmul⟩ := exists_rep_sinkFixedPoint B lambda hgap
  rw [← hmk, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨sinkEigenvalue B lambda, ?_⟩
  simpa [sl_smul_vec_eq_mulVec] using hmul.symm

/-- Distinctness $s(\tilde{P}_B(\lambda)) \ne u(\tilde{P}_B(\lambda))$ in a block bandgap. -/
theorem sourceFixedPoint_ne_sinkFixedPoint (B : ResonatorBlock) (lambda : ℝ)
    (hgap : InBlockBandgap B lambda) :
    sourceFixedPoint B lambda hgap ≠ sinkFixedPoint B lambda hgap := by
  intro heq
  obtain ⟨vs, hvs, hmks, hmuls⟩ := exists_rep_sourceFixedPoint B lambda hgap
  obtain ⟨vu, hvu, hmku, hmulu⟩ := exists_rep_sinkFixedPoint B lambda hgap
  rw [← hmks, ← hmku, Projectivization.mk_eq_mk_iff'] at heq
  obtain ⟨c, hc⟩ := heq
  have hc_ne : c ≠ 0 := by
    rintro rfl
    have hvs0 : vs = 0 := by simpa using hc.symm
    exact hvs hvs0
  have hmul' : (blockSymmPropMat B lambda).mulVec (c • vu) =
      (c * sinkEigenvalue B lambda) • vu := by
    rw [Matrix.mulVec_smul, hmulu, smul_smul]
  rw [hc, hmuls, ← hc, smul_smul, mul_comm (sourceEigenvalue B lambda) c] at hmul'
  have hdiff : (c * (sourceEigenvalue B lambda - sinkEigenvalue B lambda)) • vu = 0 := by
    rw [mul_sub, sub_smul, hmul', sub_self]
  rcases smul_eq_zero.mp hdiff with h0 | hvu0
  · exact sourceEigenvalue_ne_sinkEigenvalue hgap
      (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc_ne))
  · exact hvu hvu0

/-- A point $p \in \mathbb{R}\mathbb{P}^1$ is fixed by $\tilde{P}_B(\lambda)$ in a block bandgap if
and only if $p = s(\tilde{P}_B(\lambda))$ or $p = u(\tilde{P}_B(\lambda))$. -/
theorem smul_eq_self_iff_sourceFixedPoint_or_sinkFixedPoint (B : ResonatorBlock) (lambda : ℝ)
    (hgap : InBlockBandgap B lambda) (p : ℙ ℝ (Fin 2 → ℝ)) :
    blockSymmPropMatSL B lambda • p = p ↔
      p = sourceFixedPoint B lambda hgap ∨ p = sinkFixedPoint B lambda hgap := by
  constructor
  · intro hp
    induction p using Projectivization.ind with | h w hw =>
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at hp
    obtain ⟨mu, hmu⟩ := hp
    have hmul : (blockSymmPropMat B lambda).mulVec w = mu • w := by
      simpa [sl_smul_vec_eq_mulVec] using hmu.symm
    have h0 := congrFun hmul 0
    have h1 := congrFun hmul 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
    set M := blockSymmPropMat B lambda
    have hdet : M.det = 1 := det_blockSymmPropMat B lambda
    rw [Matrix.det_fin_two] at hdet
    have hchar : mu ^ 2 - M.trace * mu + 1 = 0 := by
      rw [Matrix.trace_fin_two]
      have hw0 : (mu ^ 2 - (M 0 0 + M 1 1) * mu + 1) * w 0 = 0 := by
        linear_combination (M 1 1 - mu) * h0 - M 0 1 * h1 - w 0 * hdet
      have hw1 : (mu ^ 2 - (M 0 0 + M 1 1) * mu + 1) * w 1 = 0 := by
        linear_combination -M 1 0 * h0 + (M 0 0 - mu) * h1 - w 1 * hdet
      by_cases hw0_ne : w 0 ≠ 0
      · exact (mul_eq_zero.mp hw0).resolve_right hw0_ne
      · push Not at hw0_ne
        have hw1_ne : w 1 ≠ 0 := fun hw1_0 ↦ hw (by ext i; fin_cases i <;> assumption)
        exact (mul_eq_zero.mp hw1).resolve_right hw1_ne
    have hfac : (mu - sourceEigenvalue B lambda) * (mu - sinkEigenvalue B lambda) = 0 := by
      calc (mu - sourceEigenvalue B lambda) * (mu - sinkEigenvalue B lambda)
          = mu ^ 2 - (sourceEigenvalue B lambda + sinkEigenvalue B lambda) * mu +
              sourceEigenvalue B lambda * sinkEigenvalue B lambda := by ring
        _ = mu ^ 2 - M.trace * mu + 1 := by
              rw [sourceEigenvalue_add_sinkEigenvalue, sourceEigenvalue_mul_sinkEigenvalue hgap]
        _ = 0 := hchar
    rcases mul_eq_zero.mp hfac with hs | hu
    · exact Or.inl (eq_sourceFixedPoint_of_mulVec hgap hw (sub_eq_zero.mp hs ▸ hmul))
    · exact Or.inr (eq_sinkFixedPoint_of_mulVec hgap hw (sub_eq_zero.mp hu ▸ hmul))
  · rintro (rfl | rfl)
    · exact smul_sourceFixedPoint B lambda hgap
    · exact smul_sinkFixedPoint B lambda hgap

/-! ### Tripartite Spectral Region Decomposition -/

/-- A frequency $\lambda \in \mathbb{R}$ lies in the shared pass band of a finite block family
$\{B_d\}_{d < D}$ if it lies in the pass band of every constituent block. -/
@[expose] def SharedPassBand {D : ℕ} (blocks : Fin D → ResonatorBlock) (lambda : ℝ) : Prop :=
  ∀ d : Fin D, InBlockPassBand (blocks d) lambda

@[simp] lemma sharedPassBand_iff {D : ℕ} (blocks : Fin D → ResonatorBlock) (lambda : ℝ) :
    SharedPassBand blocks lambda ↔ ∀ d : Fin D, InBlockPassBand (blocks d) lambda := by rfl

/-- A frequency $\lambda \in \mathbb{R}$ lies in the shared bandgap of $\{B_d\}_{d < D}$ if it lies
in the bandgap of every constituent block. -/
@[expose] def SharedBandgap {D : ℕ} (blocks : Fin D → ResonatorBlock) (lambda : ℝ) : Prop :=
  ∀ d : Fin D, InBlockBandgap (blocks d) lambda

@[simp] lemma sharedBandgap_iff {D : ℕ} (blocks : Fin D → ResonatorBlock) (lambda : ℝ) :
    SharedBandgap blocks lambda ↔ ∀ d : Fin D, InBlockBandgap (blocks d) lambda := by rfl

/-- A frequency $\lambda \in \mathbb{R}$ lies in the hybridisation region of $\{B_d\}_{d < D}$ if it
lies neither in the shared pass band nor in the shared bandgap. -/
@[expose] def HybridisationRegion {D : ℕ} (blocks : Fin D → ResonatorBlock) (lambda : ℝ) : Prop :=
  ¬ SharedPassBand blocks lambda ∧ ¬ SharedBandgap blocks lambda

@[simp] lemma hybridisationRegion_iff {D : ℕ} (blocks : Fin D → ResonatorBlock) (lambda : ℝ) :
    HybridisationRegion blocks lambda ↔
      ¬ SharedPassBand blocks lambda ∧ ¬ SharedBandgap blocks lambda := by rfl

/-- Disjointness of `SharedPassBand` and `SharedBandgap` for any nonempty block alphabet `0 < D`. -/
theorem not_sharedPassBand_and_sharedBandgap {D : ℕ} (hD : 0 < D)
    (blocks : Fin D → ResonatorBlock) (lambda : ℝ) :
    ¬ (SharedPassBand blocks lambda ∧ SharedBandgap blocks lambda) := by
  rintro ⟨hp, hg⟩
  have h1 : |(blockSymmPropMat (blocks ⟨0, hD⟩) lambda).trace| ≤ 2 := hp ⟨0, hD⟩
  have h2 : 2 < |(blockSymmPropMat (blocks ⟨0, hD⟩) lambda).trace| := hg ⟨0, hD⟩
  linarith

lemma not_sharedPassBand_and_hybridisationRegion {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (lambda : ℝ) :
    ¬ (SharedPassBand blocks lambda ∧ HybridisationRegion blocks lambda) :=
  fun ⟨hp, hhyb⟩ ↦ hhyb.1 hp

lemma not_sharedBandgap_and_hybridisationRegion {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (lambda : ℝ) :
    ¬ (SharedBandgap blocks lambda ∧ HybridisationRegion blocks lambda) :=
  fun ⟨hg, hhyb⟩ ↦ hhyb.2 hg

/-- Exhaustive tripartite partition of $\mathbb{R}$ into shared pass band, shared bandgap, and
hybridisation region. -/
theorem sharedPassBand_or_sharedBandgap_or_hybridisationRegion {D : ℕ}
    (blocks : Fin D → ResonatorBlock) (lambda : ℝ) :
    SharedPassBand blocks lambda ∨ SharedBandgap blocks lambda ∨
      HybridisationRegion blocks lambda := by
  by_cases hp : SharedPassBand blocks lambda
  · exact Or.inl hp
  · by_cases hg : SharedBandgap blocks lambda
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr ⟨hp, hg⟩)

/-- Characterization of `HybridisationRegion` as mixed pass-band and bandgap block behaviour. -/
theorem hybridisationRegion_iff_exists_passBand_and_bandgap {D : ℕ}
    (blocks : Fin D → ResonatorBlock) (lambda : ℝ) :
    HybridisationRegion blocks lambda ↔
      (∃ d : Fin D, InBlockPassBand (blocks d) lambda) ∧
        (∃ d : Fin D, InBlockBandgap (blocks d) lambda) := by
  rw [hybridisationRegion_iff, sharedPassBand_iff, sharedBandgap_iff]
  push Not
  simp only [not_inBlockPassBand_iff_inBlockBandgap, not_inBlockBandgap_iff_inBlockPassBand]
  exact and_comm


end Papers.arxiv_2507_02096
