module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fradkov, "Estimated optimality
   and robustness of nonlinear adaptive control systems under bounded disturbances",
   arXiv:2503.20378 (v1), https://arxiv.org/abs/2503.20378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Basic

import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Section 4 closing remark: High-gain root asymptotics and stability degree

Formalizes the closing spectral remark of Section 4 of Alexander Fradkov, *Estimated optimality
and robustness of nonlinear adaptive control systems under bounded disturbances*
(`arXiv:2503.20378v1`, `main.tex` lines 369–374):

* For the closed-loop high-gain matrix `A_* = A + B θ_*ᵀ Lᵀ` with `θ_* = -μ g`,
  `closedLoopHighGainMatrix A B L g μ = A - μ • vecMulVec B (L g)`, the characteristic polynomial
  decomposes as `charpoly(A_*) = sisoDenomPoly A + C μ * sisoNumerPoly A B (L g)`
  (`charpoly_closedLoopHighGainMatrix`), where `G(s) = sisoNumerPoly A B (L g)` is the numerator
  polynomial of the transfer function `gᵀ W(s)`;
* Under the passification matching identity `H B = L g` with `H > 0` and `B ≠ 0`, the SISO pair
  `(A, B, L g)` has relative degree `1` (`hasRelativeDegree_one_of_passification`), so `G` has
  degree `n - 1` and strictly positive leading coefficient `Bᵀ H B > 0`;
* As `μ → +∞`, `n - 1` complex roots of `charpoly(A_*)` (counted with multiplicity) converge to
  the complex zeros of `G` (`highGain_roots_converge_to_sisoNumerPoly`), while the remaining real
  eigenvalue tends to `-∞` (`highGain_fast_real_eigenvalue_tendsto_atBot`);
* Consequently, when all complex zeros of `G` satisfy `Re z ≤ -σ_G` (`0 < σ_G`), for every
  `0 < δ < σ_G` and sufficiently large `μ`, all `n` complex eigenvalues of `A_*` satisfy
  `Re z < -(σ_G - δ)` (`highGain_stability_degree_inherited`), and in particular `A_*` is Hurwitz
  stable (`Matrix.IsHurwitzStable`).

## Main declarations

* `Papers.«arxiv-2503.20378».closedLoopHighGainMatrix`,
  `Papers.«arxiv-2503.20378».closedLoopHighGainMatrix_def`,
  `Papers.«arxiv-2503.20378».closedLoopHighGainMatrix_eq_add_neg_smul`.
* `Papers.«arxiv-2503.20378».charpoly_closedLoopHighGainMatrix`,
  `Papers.«arxiv-2503.20378».hasRelativeDegree_one_of_passification`.
* `Papers.«arxiv-2503.20378».highGain_roots_converge_to_sisoNumerPoly`,
  `Papers.«arxiv-2503.20378».highGain_fast_real_eigenvalue_tendsto_atBot`,
  `Papers.«arxiv-2503.20378».highGain_stability_degree_inherited`,
  `Papers.«arxiv-2503.20378».highGain_witness`.
-/

public section

namespace Papers.arxiv_2503_20378

open Filter Matrix Polynomial Real Set
open scoped Topology InnerProductSpace

section HighGainMatrixAndCharpoly

/-- Closed-loop matrix `A_* = A + B θ_*ᵀ Lᵀ` for high-gain feedback `θ_* = -μ g`:
`closedLoopHighGainMatrix A B L g μ = A - μ • vecMulVec B (L g)`. -/
noncomputable def closedLoopHighGainMatrix {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin l) ℝ) (g : EuclideanSpace ℝ (Fin l)) (μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A - μ • Matrix.vecMulVec B.ofLp (L *ᵥ g.ofLp)

/-- Definitional unfolding of `closedLoopHighGainMatrix`. -/
lemma closedLoopHighGainMatrix_def {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin l) ℝ) (g : EuclideanSpace ℝ (Fin l)) (μ : ℝ) :
    closedLoopHighGainMatrix A B L g μ = A - μ • Matrix.vecMulVec B.ofLp (L *ᵥ g.ofLp) := by
  unfold closedLoopHighGainMatrix
  rfl

/-- Substitution of `θ_* = -μ • g` into `A + vecMulVec B (L θ_*)` yields
`closedLoopHighGainMatrix A B L g μ`. -/
lemma closedLoopHighGainMatrix_eq_add_neg_smul {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin l) ℝ) (g : EuclideanSpace ℝ (Fin l)) (μ : ℝ) :
    A + Matrix.vecMulVec B.ofLp (L *ᵥ (-μ • g).ofLp) = closedLoopHighGainMatrix A B L g μ := by
  rw [closedLoopHighGainMatrix_def]
  ext i j
  have hL : (L *ᵥ (-μ • g).ofLp) = (-μ) • (L *ᵥ g.ofLp) := by
    have hsmul : (-μ • g).ofLp = (-μ) • g.ofLp := rfl
    rw [hsmul, Matrix.mulVec_smul]
  rw [hL]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact characteristic polynomial decomposition of the high-gain closed-loop matrix:
`charpoly(A - μ B (L g)ᵀ) = sisoDenomPoly A + C μ * sisoNumerPoly A B (L g)`. -/
theorem charpoly_closedLoopHighGainMatrix {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin l) ℝ) (g : EuclideanSpace ℝ (Fin l)) (μ : ℝ) :
    (closedLoopHighGainMatrix A B L g μ).charpoly =
      Matrix.sisoDenomPoly A + Polynomial.C μ * Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp) := by
  refine Polynomial.funext fun s ↦ ?_
  rw [Matrix.eval_charpoly, closedLoopHighGainMatrix_def, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Matrix.sisoDenomPoly_eval, Matrix.sisoNumerPoly_eval]
  have hmat :
      Matrix.scalar (Fin n) s - (A - μ • Matrix.vecMulVec B.ofLp (L *ᵥ g.ofLp)) =
        (s • (1 : Matrix (Fin n) (Fin n) ℝ) - A) + μ • Matrix.vecMulVec B.ofLp (L *ᵥ g.ofLp) := by
    ext i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    ring
  rw [hmat, Matrix.det_add_smul_vecMulVec_adjugate]
  congr 1
  congr 1
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Under the passification identity `H B = L g` with `H.PosDef` and `B ≠ 0`, the first Markov
parameter `(L g)ᵀ B = Bᵀ H B` is strictly positive, so `(A, B, L g)` has relative degree `1` and
`G = sisoNumerPoly A B (L g)` has degree `n - 1` and strictly positive leading coefficient. -/
theorem hasRelativeDegree_one_of_passification {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {B : EuclideanSpace ℝ (Fin n)} (hB : B ≠ 0)
    (L : Matrix (Fin n) (Fin l) ℝ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp) :
    0 < Matrix.markovParam A B.ofLp (L *ᵥ g.ofLp) 0 ∧
      Matrix.HasRelativeDegree A B.ofLp (L *ᵥ g.ofLp) 1 ∧
      (Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)).natDegree = n - 1 ∧
      0 < (Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)).leadingCoeff := by
  have hB_ofLp : B.ofLp ≠ 0 := fun h ↦ hB (WithLp.ofLp_injective 2 h)
  have hpos_quad : 0 < B.ofLp ⬝ᵥ (H *ᵥ B.ofLp) := by
    have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hB_ofLp
    simpa only [star_trivial] using hpd
  have hmarkov : 0 < Matrix.markovParam A B.ofLp (L *ᵥ g.ofLp) 0 := by
    rw [Matrix.markovParam_zero, ← hHB, dotProduct_comm]
    exact hpos_quad
  have hrel : Matrix.HasRelativeDegree A B.ofLp (L *ᵥ g.ofLp) 1 := by
    rw [Matrix.hasRelativeDegree_iff]
    exact ⟨Nat.one_pos, fun k hk ↦ by omega, hmarkov.ne'⟩
  have hdeg : (Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)).natDegree = n - 1 := by
    simpa [Fintype.card_fin] using hrel.natDegree_sisoNumerPoly
  have hlead : 0 < (Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)).leadingCoeff := by
    rw [hrel.leadingCoeff_sisoNumerPoly]
    exact hmarkov
  exact ⟨hmarkov, hrel, hdeg, hlead⟩

end HighGainMatrixAndCharpoly

section HighGainRootAsymptotics

/-- **High-gain convergence of `n - 1` eigenvalues to zeros of `G(s)`** (Section 4, lines 372–373):
for any `z₀ : ℂ` and `0 < ε` such that `G_ℂ` has no zeros on the punctured closed disk
`closedBall z₀ ε \ {z₀}`, eventually as `μ → +∞` the number of complex roots (counted with
multiplicity) of `charpoly(closedLoopHighGainMatrix A B L g μ)` inside `ball z₀ ε` equals the
multiplicity of `z₀` as a root of `G_ℂ`. -/
theorem highGain_roots_converge_to_sisoNumerPoly {n l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin l) ℝ) (g : EuclideanSpace ℝ (Fin l))
    {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hG_nz : (Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)).map (algebraMap ℝ ℂ) ≠ 0)
    (h_isol : ∀ z ∈ Metric.closedBall z₀ ε, z ≠ z₀ →
      ((Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ∀ᶠ μ in atTop,
      (((closedLoopHighGainMatrix A B L g μ).charpoly.map (algebraMap ℝ ℂ)).roots.filter
        (fun z ↦ dist z z₀ < ε)).card =
        ((Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)).map
          (algebraMap ℝ ℂ)).rootMultiplicity z₀ := by
  let Gℂ : ℂ[X] := (Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)).map (algebraMap ℝ ℂ)
  let Dℂ : ℂ[X] := (Matrix.sisoDenomPoly A).map (algebraMap ℝ ℂ)
  have hsphere_sub : Metric.sphere z₀ ε ⊆ Metric.closedBall z₀ ε := Metric.sphere_subset_closedBall
  have hsphere_nz : ∀ z ∈ Metric.sphere z₀ ε, Gℂ.eval z ≠ 0 := fun z hz ↦ by
    refine h_isol z (hsphere_sub hz) ?_
    intro h_eq
    have hd := Metric.mem_sphere.mp hz
    rw [h_eq, dist_self] at hd
    linarith
  have hcomp_sph : IsCompact (Metric.sphere z₀ ε) := isCompact_sphere z₀ ε
  have hne_sph : (Metric.sphere z₀ ε).Nonempty := NormedSpace.sphere_nonempty.mpr hε.le
  have hcont_G : ContinuousOn (fun z ↦ ‖Gℂ.eval z‖) (Metric.sphere z₀ ε) :=
    (Gℂ.continuous.norm).continuousOn
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := hcomp_sph.exists_isMinOn hne_sph hcont_G
  let m : ℝ := ‖Gℂ.eval z_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hsphere_nz z_min hz_min_mem)
  have hcont_D : ContinuousOn (fun z ↦ ‖Dℂ.eval z‖) (Metric.sphere z₀ ε) :=
    (Dℂ.continuous.norm).continuousOn
  obtain ⟨M, hM⟩ := hcomp_sph.exists_bound_of_continuousOn hcont_D
  let M' : ℝ := max M 0 + 1
  filter_upwards [eventually_gt_atTop (max 1 (M' / m))] with μ hμ
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hμ.le)
  have hμ_gt : M' / m < μ := lt_of_le_of_lt (le_max_right _ _) hμ
  let Pμ : ℂ[X] := ((closedLoopHighGainMatrix A B L g μ).charpoly).map (algebraMap ℝ ℂ)
  have hPμ_eq : Pμ = Polynomial.C (μ : ℂ) * Gℂ + Dℂ := by
    dsimp [Pμ, Gℂ, Dℂ]
    rw [charpoly_closedLoopHighGainMatrix, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, add_comm]
    rfl
  have hμG_nz : Polynomial.C (μ : ℂ) * Gℂ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hμ_pos.ne')) hG_nz
  have hPμ_nz : Pμ ≠ 0 := by
    have hmonic : ((closedLoopHighGainMatrix A B L g μ).charpoly).Monic :=
      Matrix.charpoly_monic _
    exact (hmonic.map (algebraMap ℝ ℂ)).ne_zero
  have hf_an : AnalyticOnNhd ℂ (fun z ↦ (Polynomial.C (μ : ℂ) * Gℂ).eval z)
      (Metric.closedBall z₀ ε) :=
    (AnalyticOnNhd.eval_polynomial _).mono (subset_univ _)
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ Dℂ.eval z) (Metric.closedBall z₀ ε) :=
    (AnalyticOnNhd.eval_polynomial _).mono (subset_univ _)
  have hdom_sph : ∀ z ∈ Metric.sphere z₀ ε,
      ‖Dℂ.eval z‖ < ‖(Polynomial.C (μ : ℂ) * Gℂ).eval z‖ := by
    intro z hz
    have hD_le : ‖Dℂ.eval z‖ < M' := by
      have h1 := hM z hz
      simp only [Real.norm_eq_abs, abs_norm] at h1
      dsimp [M']
      linarith [le_max_left M 0]
    have hG_ge : m ≤ ‖Gℂ.eval z‖ := hz_min hz
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hμ_pos.le]
    have hMm : M' < μ * m := (div_lt_iff₀ hm_pos).mp hμ_gt
    have hμm : μ * m ≤ μ * ‖Gℂ.eval z‖ := mul_le_mul_of_nonneg_left hG_ge hμ_pos.le
    exact hD_le.trans (hMm.trans_le hμm)
  have hrouche := TauCeti.rouche_add hf_an hg_an hdom_sph
  have hsum_eq :
      (fun w ↦ (Polynomial.C (μ : ℂ) * Gℂ).eval w + Dℂ.eval w) = fun w ↦ Pμ.eval w := by
    funext w
    rw [hPμ_eq, Polynomial.eval_add]
  rw [hsum_eq, Polynomial.finsum_analyticOrderNatAt_eval_ball hμG_nz z₀ ε,
    Polynomial.finsum_analyticOrderNatAt_eval_ball hPμ_nz z₀ ε] at hrouche
  have hroots_μG : (Polynomial.C (μ : ℂ) * Gℂ).roots = Gℂ.roots :=
    Polynomial.roots_C_mul Gℂ (Complex.ofReal_ne_zero.mpr hμ_pos.ne')
  rw [hroots_μG] at hrouche
  have hG_filter : (Gℂ.roots.filter (fun z ↦ dist z z₀ < ε)).card = Gℂ.rootMultiplicity z₀ := by
    have h_eq_filter :
        Gℂ.roots.filter (fun z ↦ dist z z₀ < ε) = Gℂ.roots.filter (fun z ↦ z = z₀) := by
      refine Multiset.filter_congr fun z hz ↦ ?_
      constructor
      · intro hdist
        by_contra hne
        have hmem_cb : z ∈ Metric.closedBall z₀ ε := Metric.mem_closedBall.mpr hdist.le
        exact h_isol z hmem_cb hne ((Polynomial.mem_roots hG_nz).mp hz)
      · rintro rfl
        simpa using hε
    rw [h_eq_filter, Multiset.filter_eq', Multiset.card_replicate, Polynomial.count_roots]
  exact hrouche.symm.trans hG_filter

private lemma eval_neg_sign_pos_of_pos_leadingCoeff {p : ℝ[X]} (hlead : 0 < p.leadingCoeff) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t → 0 < (-1 : ℝ) ^ p.natDegree * p.eval (-t) := by
  by_cases hdeg0 : p.natDegree = 0
  · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hlc : p.leadingCoeff = p.coeff 0 := by rw [Polynomial.leadingCoeff, hdeg0]
    rw [hdeg0, pow_zero, one_mul, hp_eq, Polynomial.eval_C, ← hlc]
    exact hlead
  · let q : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ p.natDegree) * p.comp (-Polynomial.X)
    have hq_eval : ∀ t : ℝ, q.eval t = (-1 : ℝ) ^ p.natDegree * p.eval (-t) := fun t ↦ by
      simp [q, Polynomial.eval_comp]
    have hsign_nz : (-1 : ℝ) ^ p.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcomp_deg : (p.comp (-Polynomial.X)).natDegree = p.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    have hq_deg : q.natDegree = p.natDegree := by
      rw [Polynomial.natDegree_C_mul hsign_nz, hcomp_deg]
    have hq_lc : q.leadingCoeff = p.leadingCoeff := by
      rw [Polynomial.leadingCoeff_C_mul_of_isUnit (IsUnit.mk0 _ hsign_nz),
        Polynomial.comp_neg_X_leadingCoeff_eq, ← mul_assoc, ← pow_add, ← two_mul,
        Even.neg_one_pow ⟨p.natDegree, two_mul _⟩, one_mul]
    have hq_deg_pos : 0 < q.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    have htend : Tendsto (fun t : ℝ ↦ q.eval t) atTop atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hq_deg_pos (hq_lc ▸ hlead.le)
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop 0)
    refine ⟨max T₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
    rw [← hq_eval t]
    exact hT₁ t ((le_max_left _ _).trans ht)

/-- **High-gain fast real eigenvalue tending to `-∞`** (Section 4): under the passification
matching identity `H B = L g` with `H.PosDef` and `B ≠ 0`, for every `R : ℝ`, eventually as
`μ → +∞` the closed-loop characteristic polynomial has a real root `r < -R`. -/
theorem highGain_fast_real_eigenvalue_tendsto_atBot {n l : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) {B : EuclideanSpace ℝ (Fin n)} (hB : B ≠ 0)
    (L : Matrix (Fin n) (Fin l) ℝ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    (R : ℝ) :
    ∀ᶠ μ in atTop, ∃ r : ℝ, r < -R ∧
      (closedLoopHighGainMatrix A B L g μ).charpoly.IsRoot r := by
  have hn_pos : 0 < n := NeZero.pos n
  obtain ⟨_, _, hG_deg, hG_lead⟩ := hasRelativeDegree_one_of_passification A hB L hH hHB
  let G : ℝ[X] := Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)
  obtain ⟨T₀, _, hT₀⟩ := eval_neg_sign_pos_of_pos_leadingCoeff (p := G) hG_lead
  let R₁ : ℝ := max R T₀ + 1
  have hR₁_gt_R : R < R₁ := by dsimp [R₁]; linarith [le_max_left R T₀]
  have hR₁_ge_T₀ : T₀ ≤ R₁ := by dsimp [R₁]; linarith [le_max_right R T₀]
  have hG_sign : 0 < (-1 : ℝ) ^ (n - 1) * G.eval (-R₁) := by
    have h := hT₀ R₁ hR₁_ge_T₀
    rwa [hG_deg] at h
  let D : ℝ[X] := Matrix.sisoDenomPoly A
  let d_val : ℝ := (-1 : ℝ) ^ n * D.eval (-R₁)
  let g_val : ℝ := (-1 : ℝ) ^ (n - 1) * G.eval (-R₁)
  filter_upwards [eventually_gt_atTop (max 1 ((|d_val| + 1) / g_val))] with μ hμ
  have hμ_gt : (|d_val| + 1) / g_val < μ := lt_of_le_of_lt (le_max_right _ _) hμ
  let Pμ : ℝ[X] := (closedLoopHighGainMatrix A B L g μ).charpoly
  have hPμ_monic : Pμ.Monic := Matrix.charpoly_monic _
  have hPμ_deg : Pμ.natDegree = n := by simp [Pμ]
  have hPμ_lead : 0 < Pμ.leadingCoeff := by rw [hPμ_monic.leadingCoeff]; exact zero_lt_one
  obtain ⟨T₂, _, hT₂⟩ := eval_neg_sign_pos_of_pos_leadingCoeff hPμ_lead
  let S : ℝ := max R₁ T₂
  have hR₁_le_S : R₁ ≤ S := le_max_left _ _
  have hS_pos_val : 0 < (-1 : ℝ) ^ n * Pμ.eval (-S) := by
    simpa [hPμ_deg] using hT₂ S (le_max_right _ _)
  have hR₁_neg_val : (-1 : ℝ) ^ n * Pμ.eval (-R₁) < 0 := by
    have hPμ_eval : Pμ.eval (-R₁) = D.eval (-R₁) + μ * G.eval (-R₁) := by
      dsimp [Pμ, D, G]
      rw [charpoly_closedLoopHighGainMatrix, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C]
    have hpow_split : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
      conv_lhs => rw [hn_eq, pow_succ]
      ring
    have hcalc : (-1 : ℝ) ^ n * Pμ.eval (-R₁) = d_val - μ * g_val := by
      rw [hPμ_eval, mul_add]
      dsimp [d_val, g_val]
      rw [hpow_split]
      ring
    have hmg : |d_val| + 1 < μ * g_val := (div_lt_iff₀ hG_sign).mp hμ_gt
    rw [hcalc]
    linarith [le_abs_self d_val]
  let f : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ n * Pμ.eval (-t)
  have hf_cont : ContinuousOn f (Icc R₁ S) := by
    dsimp [f]
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Icc (f R₁) (f S) := ⟨hR₁_neg_val.le, hS_pos_val.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hR₁_le_S hf_cont h0_mem
  refine ⟨-t₀, ?_, ?_⟩
  · have : R < t₀ := hR₁_gt_R.trans_le ht₀_mem.1
    linarith
  · rw [Polynomial.IsRoot.def]
    have hnz : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp ht₀_eq).resolve_left hnz

private lemma sum_filter_card_disjoint_balls {m : Multiset ℂ} {S : Finset ℂ} {r : ℝ}
    (hdisj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → Disjoint (Metric.ball z₁ r) (Metric.ball z₂ r)) :
    (∑ z₀ ∈ S, (m.filter (fun z ↦ dist z z₀ < r)).card) =
      (m.filter (fun z ↦ ∃ z₀ ∈ S, dist z z₀ < r)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj_s : ∀ z₁ ∈ s, ∀ z₂ ∈ s, z₁ ≠ z₂ →
        Disjoint (Metric.ball z₁ r) (Metric.ball z₂ r) :=
      fun z₁ hz₁ z₂ hz₂ hne ↦ hdisj z₁ (Finset.mem_insert_of_mem hz₁)
        z₂ (Finset.mem_insert_of_mem hz₂) hne
    rw [ih hdisj_s]
    let p₁ : ℂ → Prop := fun z ↦ dist z a < r
    let p₂ : ℂ → Prop := fun z ↦ ∃ z₀ ∈ s, dist z z₀ < r
    have hmut : ∀ z ∈ m, ¬ (p₁ z ∧ p₂ z) := by
      rintro z _ ⟨h1, ⟨b, hb, h2⟩⟩
      have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
      have hd := hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hab
      exact Set.disjoint_left.mp hd (Metric.mem_ball.mpr h1) (Metric.mem_ball.mpr h2)
    have hiff : ∀ z, (∃ z₀ ∈ insert a s, dist z z₀ < r) ↔ (p₁ z ∨ p₂ z) := fun z ↦ by
      simp [p₁, p₂]
    have hsplit : m.filter (fun z ↦ ∃ z₀ ∈ insert a s, dist z z₀ < r) =
        m.filter p₁ + m.filter p₂ := by
      ext z
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      by_cases hzm : z ∈ m
      · have hnot := hmut z hzm
        have hor_iff := hiff z
        by_cases hp1 : p₁ z
        · have hp2 : ¬ p₂ z := fun h ↦ hnot ⟨hp1, h⟩
          have hor : ∃ z₀ ∈ insert a s, dist z z₀ < r := hor_iff.mpr (Or.inl hp1)
          simp only [hor, hp1, hp2, ↓reduceIte, add_zero]
        · by_cases hp2 : p₂ z
          · have hor : ∃ z₀ ∈ insert a s, dist z z₀ < r := hor_iff.mpr (Or.inr hp2)
            simp only [hor, hp1, hp2, ↓reduceIte, zero_add]
          · have hnor : ¬ ∃ z₀ ∈ insert a s, dist z z₀ < r := by
              rw [hor_iff]
              exact not_or.mpr ⟨hp1, hp2⟩
            simp only [hnor, hp1, hp2, ↓reduceIte, add_zero]
      · have hc : Multiset.count z m = 0 := Multiset.count_eq_zero.mpr hzm
        simp [hc]
    rw [hsplit, Multiset.card_add]

/-- **High-gain inheritance of the stability degree of `G(s)`** (Section 4, lines 369–374):
if `H.PosDef`, `B ≠ 0`, `H B = L g`, and every complex zero of `G(s) = sisoNumerPoly A B (L g)`
has real part `≤ -σ_G`, then for every `0 < δ < σ_G`, eventually as `μ → +∞` every
complex root `z` of `charpoly(closedLoopHighGainMatrix A B L g μ)` satisfies `z.re < -(σ_G - δ)`,
and in particular `closedLoopHighGainMatrix A B L g μ` is Hurwitz stable. -/
theorem highGain_stability_degree_inherited {n l : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) {B : EuclideanSpace ℝ (Fin n)} (hB : B ≠ 0)
    (L : Matrix (Fin n) (Fin l) ℝ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {g : EuclideanSpace ℝ (Fin l)} (hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp)
    {σG δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < σG)
    (hG_roots : ∀ z : ℂ, aeval z (Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)) = 0 →
      z.re ≤ -σG) :
    ∀ᶠ μ in atTop,
      (∀ z : ℂ, aeval z (closedLoopHighGainMatrix A B L g μ).charpoly = 0 →
        z.re < -(σG - δ)) ∧
      Matrix.IsHurwitzStable (closedLoopHighGainMatrix A B L g μ) := by
  classical
  have hn_pos : 0 < n := NeZero.pos n
  obtain ⟨_, hrel, hG_deg, _⟩ := hasRelativeDegree_one_of_passification A hB L hH hHB
  let G : ℝ[X] := Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)
  let Gℂ : ℂ[X] := G.map (algebraMap ℝ ℂ)
  have hG_nz : G ≠ 0 := hrel.sisoNumerPoly_ne_zero
  have hGℂ_nz : Gℂ ≠ 0 := Polynomial.map_ne_zero hG_nz
  have hGℂ_deg : Gℂ.natDegree = n - 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hG_deg]
  let S : Finset ℂ := Gℂ.roots.toFinset
  let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
  let r₀ : ℝ :=
    if hp : pairs.Nonempty
    then min (δ / 2) ((pairs.inf' hp (fun p ↦ dist p.1 p.2)) / 3)
    else δ / 2
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    split_ifs with hp
    · refine lt_min (half_pos hδ_pos) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]
      intro p hp_mem
      exact dist_pos.mpr (Finset.mem_filter.mp hp_mem).2
    · exact half_pos hδ_pos
  have hr₀_lt_δ : r₀ < δ := by
    dsimp [r₀]
    split_ifs with hp
    · exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    · exact half_lt_self hδ_pos
  have hsep : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → 3 * r₀ ≤ dist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ hne
    have hp_mem : (z₁, z₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩
    have hp_ne : pairs.Nonempty := ⟨(z₁, z₂), hp_mem⟩
    have hr_le : r₀ ≤ (pairs.inf' hp_ne (fun p ↦ dist p.1 p.2)) / 3 := by
      dsimp [r₀]
      simp only [hp_ne, ↓reduceDIte]
      exact min_le_right _ _
    have hinf_le : pairs.inf' hp_ne (fun p ↦ dist p.1 p.2) ≤ dist z₁ z₂ :=
      Finset.inf'_le (fun p ↦ dist p.1 p.2) hp_mem
    linarith
  have hdisj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
      Disjoint (Metric.ball z₁ r₀) (Metric.ball z₂ r₀) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hd1 : dist w z₁ < r₀ := Metric.mem_ball.mp hw₁
    have hd2 : dist w z₂ < r₀ := Metric.mem_ball.mp hw₂
    have htri : dist z₁ z₂ ≤ dist z₁ w + dist w z₂ := dist_triangle z₁ w z₂
    rw [dist_comm z₁ w] at htri
    have h3 := hsep z₁ hz₁ z₂ hz₂ hne
    linarith
  have hisol : ∀ z₀ ∈ S, ∀ z ∈ Metric.closedBall z₀ r₀, z ≠ z₀ → Gℂ.eval z ≠ 0 := by
    intro z₀ hz₀ z hz_cb hne heval
    have hz_S : z ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hGℂ_nz).mpr heval)
    have h3 := hsep z hz_S z₀ hz₀ hne
    have hd : dist z z₀ ≤ r₀ := Metric.mem_closedBall.mp hz_cb
    linarith
  have hev_balls : ∀ᶠ μ in atTop, ∀ z₀ ∈ S,
      (((closedLoopHighGainMatrix A B L g μ).charpoly.map (algebraMap ℝ ℂ)).roots.filter
        (fun z ↦ dist z z₀ < r₀)).card = Gℂ.rootMultiplicity z₀ := by
    rw [Filter.eventually_all_finset]
    intro z₀ hz₀
    exact highGain_roots_converge_to_sisoNumerPoly A B L g hr₀_pos hGℂ_nz (hisol z₀ hz₀)
  let R_max : ℝ := max σG (Gℂ.fujiwaraBound + r₀ + 1)
  have hev_fast := highGain_fast_real_eigenvalue_tendsto_atBot A hB L hH hHB R_max
  filter_upwards [hev_balls, hev_fast] with μ hballs ⟨r_fast, hr_fast_lt, hr_fast_root⟩
  let Pμ : ℝ[X] := (closedLoopHighGainMatrix A B L g μ).charpoly
  let Pμℂ : ℂ[X] := Pμ.map (algebraMap ℝ ℂ)
  have hPμ_monic : Pμ.Monic := Matrix.charpoly_monic _
  have hPμℂ_monic : Pμℂ.Monic := hPμ_monic.map (algebraMap ℝ ℂ)
  have hPμℂ_nz : Pμℂ ≠ 0 := hPμℂ_monic.ne_zero
  have hPμℂ_deg : Pμℂ.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    simp [Pμ]
  have hPμℂ_card : Pμℂ.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hPμℂ_deg]
  have hsum_G : (∑ z₀ ∈ S, Gℂ.rootMultiplicity z₀) = n - 1 := by
    have h1 : (∑ z₀ ∈ S, Gℂ.rootMultiplicity z₀) = ∑ z₀ ∈ S, Multiset.count z₀ Gℂ.roots :=
      Finset.sum_congr rfl fun z₀ _ ↦ (Polynomial.count_roots Gℂ).symm
    rw [h1, Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree, hGℂ_deg]
  let inBalls : ℂ → Prop := fun z ↦ ∃ z₀ ∈ S, dist z z₀ < r₀
  have hcard_inBalls : (Pμℂ.roots.filter inBalls).card = n - 1 := by
    rw [← sum_filter_card_disjoint_balls hdisj]
    calc (∑ z₀ ∈ S, (Pμℂ.roots.filter (fun z ↦ dist z z₀ < r₀)).card)
        = ∑ z₀ ∈ S, Gℂ.rootMultiplicity z₀ := Finset.sum_congr rfl hballs
      _ = n - 1 := hsum_G
  have hr_fast_mem : (r_fast : ℂ) ∈ Pμℂ.roots := by
    rw [Polynomial.mem_roots hPμℂ_nz, Polynomial.IsRoot.def]
    dsimp [Pμℂ]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ r_fast) Pμ = 0
    rw [Polynomial.eval₂_at_apply, hr_fast_root.eq_zero, map_zero]
  have hr_fast_not_inBalls : ¬ inBalls (r_fast : ℂ) := by
    rintro ⟨z₀, hz₀, hdist⟩
    have hz₀_root : z₀ ∈ Gℂ.roots := Multiset.mem_toFinset.mp hz₀
    have hz₀_norm : ‖z₀‖ ≤ Gℂ.fujiwaraBound :=
      Polynomial.norm_le_fujiwaraBound_of_mem_roots hz₀_root
    have hrf_norm : Gℂ.fujiwaraBound + r₀ + 1 < ‖(r_fast : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : R_max < -r_fast := by linarith
      have h2 : Gℂ.fujiwaraBound + r₀ + 1 ≤ R_max := le_max_right _ _
      have h3 : -r_fast ≤ |r_fast| := neg_le_abs r_fast
      linarith
    have htri : ‖(r_fast : ℂ)‖ ≤ dist (r_fast : ℂ) z₀ + ‖z₀‖ := by
      simpa [dist_eq_norm] using norm_add_le ((r_fast : ℂ) - z₀) z₀
    linarith
  have houtside_eq : Pμℂ.roots.filter (fun z ↦ ¬ inBalls z) = {(r_fast : ℂ)} := by
    set m_out := Pμℂ.roots.filter (fun z ↦ ¬ inBalls z)
    have hcard_split : Pμℂ.roots.card = (Pμℂ.roots.filter inBalls).card + m_out.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hm_out_card : m_out.card = 1 := by omega
    have hmem_out : (r_fast : ℂ) ∈ m_out :=
      Multiset.mem_filter.mpr ⟨hr_fast_mem, hr_fast_not_inBalls⟩
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hm_out_card
    rw [hw] at hmem_out ⊢
    have hweq : (r_fast : ℂ) = w := Multiset.mem_singleton.mp hmem_out
    rw [hweq]
  have hall_bound : ∀ z : ℂ, aeval z Pμ = 0 → z.re < -(σG - δ) := by
    intro z hz
    have hz_eval : Pμℂ.eval z = 0 := by
      simpa [Pμℂ, Polynomial.eval_map_algebraMap] using hz
    have hz_mem : z ∈ Pμℂ.roots := (Polynomial.mem_roots hPμℂ_nz).mpr hz_eval
    by_cases hin : inBalls z
    · rcases hin with ⟨z₀, hz₀, hdist⟩
      have hz₀_eval : aeval z₀ G = 0 := by
        have h1 : Gℂ.eval z₀ = 0 :=
          (Polynomial.mem_roots hGℂ_nz).mp (Multiset.mem_toFinset.mp hz₀)
        simpa [Gℂ, Polynomial.eval_map_algebraMap] using h1
      have hz₀_re : z₀.re ≤ -σG := hG_roots z₀ hz₀_eval
      have hre_diff : |z.re - z₀.re| ≤ dist z z₀ := by
        rw [dist_eq_norm, ← Complex.sub_re]
        exact Complex.abs_re_le_norm (z - z₀)
      have hre_le : z.re - z₀.re ≤ dist z z₀ := (le_abs_self _).trans hre_diff
      linarith
    · have hz_out : z ∈ Pμℂ.roots.filter (fun w ↦ ¬ inBalls w) :=
        Multiset.mem_filter.mpr ⟨hz_mem, hin⟩
      rw [houtside_eq, Multiset.mem_singleton] at hz_out
      rw [hz_out, Complex.ofReal_re]
      have h1 : σG ≤ R_max := le_max_left _ _
      linarith
  refine ⟨hall_bound, ?_⟩
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have h1 := hall_bound z hz
  linarith

/-- Concrete `Fin 2` non-vacuity witness for `highGain_stability_degree_inherited`:
for `A = ![![0, 1], ![-2, -3]]`, `B = e₀`, `L = 1`, `H = 1`, `g = e₀`, we have `H B = L g`,
`G(s) = s + 3` with unique zero `s = -3` (`σ_G = 3`), and for `δ = 1`, eventually as `μ → +∞`
all eigenvalues of `closedLoopHighGainMatrix A B L g μ` have real part `< -2` and the matrix is
Hurwitz stable. -/
theorem highGain_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-2, -3]]
    let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    H.PosDef ∧ B ≠ 0 ∧ H *ᵥ B.ofLp = L *ᵥ g.ofLp ∧
      Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp) = Polynomial.X + Polynomial.C 3 ∧
      (∀ᶠ μ in atTop,
        (∀ z : ℂ, aeval z (closedLoopHighGainMatrix A B L g μ).charpoly = 0 → z.re < -2) ∧
        Matrix.IsHurwitzStable (closedLoopHighGainMatrix A B L g μ)) := by
  intro A B L H g
  have hH : H.PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun v hv ↦ by
      simp only [H, star_trivial, one_mulVec, dotProduct, Fin.sum_univ_two]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> simp_all)
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)⟩
  have hB : B ≠ 0 := by
    intro h
    have h0 : B.ofLp 0 = 0 := congrFun (congrArg (WithLp.ofLp) h) 0
    simp [B] at h0
  have hHB : H *ᵥ B.ofLp = L *ᵥ g.ofLp := by simp [H, L, B, g]
  have hG : Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp) = Polynomial.X + Polynomial.C 3 := by
    refine Polynomial.funext fun s ↦ ?_
    rw [Matrix.sisoNumerPoly_eval, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    let M : Matrix (Fin 2) (Fin 2) ℝ := s • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A
    change (L *ᵥ g.ofLp) ⬝ᵥ (M.adjugate *ᵥ B.ofLp) = s + 3
    have hadj : M.adjugate 0 0 = M 1 1 := by
      rw [Matrix.adjugate_fin_two]
      rfl
    have hL1 : L *ᵥ g.ofLp = ![1, 0] := by simp [L, g]
    rw [hL1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, B, one_mul, zero_mul, add_zero, mul_zero]
    rw [hadj]
    simp [M, A]
  have hG_roots : ∀ z : ℂ, aeval z (Matrix.sisoNumerPoly A B.ofLp (L *ᵥ g.ofLp)) = 0 →
      z.re ≤ -3 := by
    intro z hz
    rw [hG, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hz
    have hz_eq : z = -3 := by
      simpa [add_eq_zero_iff_eq_neg] using hz
    rw [hz_eq]
    norm_num
  have hinh := highGain_stability_degree_inherited A hB L hH hHB
    (σG := 3) (δ := 1) (by norm_num) (by norm_num) hG_roots
  refine ⟨hH, hB, hHB, hG, ?_⟩
  filter_upwards [hinh] with μ hμ
  refine ⟨fun z hz ↦ ?_, hμ.2⟩
  have h1 := hμ.1 z hz
  linarith

end HighGainRootAsymptotics

end Papers.arxiv_2503_20378
