module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Papers.arxiv_2510_10247.LinearODE
public import Papers.arxiv_2510_10247.MovingFrames
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Rolling Tangent Space Trajectories, Affine Isometries, Parallel Transport, and Traces

This module formalizes global existence and uniqueness of rolling tangent space trajectories, the
two-parameter rolling tangent space family $\mathrm{RTS}(t, s) : H_s \to H_t$, its isometric and
affine structure, the underlying parallel transport linear isometries
$\mathrm{PT}(t, s) : T_{\gamma(s)} M \to T_{\gamma(t)} M$, local moving-frame matrix formulas, and
trace curves and trace vector fields for Constant Pinteaux and Gijs M. Tuynman, *The rolling
tangent space, a forgotten vision on parallel transport and geodesics* (`arXiv:2510.10247v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10247.exists_isRollingCurve`,
  `Papers.arxiv_2510_10247.exists_unique_isRollingCurve`,
  `Papers.arxiv_2510_10247.exists_isRollingCurve_isOpen`: global existence and uniqueness on $I$
  of rolling curves satisfying `(RTS1)`, `(RTS2)`, and $x(s) = x_0 \in H_s$.
- `Papers.arxiv_2510_10247.rollingCurve`, `Papers.arxiv_2510_10247.rollingTangentMap`: the
  rolling trajectory $x_{s, x_0}$ and map $\mathrm{RTS}(t, s) : H_s \to H_t$, with
  `rollingTangentMap_comp`, `norm_rollingTangentMap_sub_eq`, and `inner_rollingTangentMap_sub_eq`.
- `Papers.arxiv_2510_10247.parallelTransportVec`,
  `Papers.arxiv_2510_10247.parallelTransportEquiv`,
  `Papers.arxiv_2510_10247.rollingTangentEquiv`: parallel transport $\mathrm{PT}(t, s)$ and
  canonical `≃ₗᵢ[ℝ]` and `≃ᵃⁱ[ℝ]` equivalences.
- `Papers.arxiv_2510_10247.frameCoord`, `Papers.arxiv_2510_10247.rollingTangentMap_frame_eq`,
  `Papers.arxiv_2510_10247.parallelTransportVec_frame_eq`: coordinate extraction and explicit
  affine/linear transition-matrix expressions in a moving frame.
- `Papers.arxiv_2510_10247.traceCurve`, `Papers.arxiv_2510_10247.traceField`: trace curves in
  $H_s$ and trace vector fields in $T_{\gamma(s)} M$.

## Source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 1664–1748:
  `rollingCurve`, `rollingTangentMap`, `rollingTangentMap_comp`, `parallelTransportVec`,
  `parallelTransportVec_eq_rollingTangentMap_add_sub`, `traceCurve`, `traceField`.
- `RollingTanSpace260520_arXiv.tex` lines 2249–2366:
  `norm_rollingTangentMap_sub_eq`, `inner_rollingTangentMap_sub_eq`,
  `rollingTangentMap_eq_add_parallelTransportVec`, `parallelTransportEquiv`,
  `rollingTangentEquiv`.
- `RollingTanSpace260520_arXiv.tex` lines 2474–2514: `exists_isRollingCurve`,
  `exists_isRollingCurve_isOpen`, `rollingTangentMap_frame_eq`, `parallelTransportVec_frame_eq`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2510_10247

/-! ### Moving-frame coordinates and global existence of rolling curves -/

section GlobalExistence

variable {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))} {I J : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin ν)}

/-- Coordinates $\lambda(t) = \widehat{\mathbf{g}}(t)\bigl(\langle e_j(t), w\rangle\bigr)_j$ of an
ambient vector $w \in \mathbb{R}^\nu$ with respect to a frame $e$ at parameter $t$. -/
noncomputable def frameCoord (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin ν)) : Fin n → ℝ :=
  invFrameMetric e t *ᵥ fun j ↦ ⟪e j t, w⟫_ℝ

/-- Unfolded inverse-Gram formula for `frameCoord`. -/
theorem frameCoord_def (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin ν)) :
    frameCoord e t w = invFrameMetric e t *ᵥ fun j ↦ ⟪e j t, w⟫_ℝ := by
  rfl

/-- Every vector $w \in T_{\gamma(t)} M$ expands as
$\sum_i \mathrm{frameCoord}\;e\;t\;w\;i \cdot e_i(t)$ in a moving frame $e$ along $\gamma$. -/
theorem sum_frameCoord_smul_eq {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) {t : ℝ} (ht : t ∈ J) {w : EuclideanSpace ℝ (Fin ν)}
    (hw : w ∈ tangentSubspace M (γ t)) :
    ∑ i, frameCoord e t w i • e i t = w := by
  obtain ⟨-, hli, hspan⟩ := ((isMovingFrame_def M n J γ e).mp he).2 t ht
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  have hg : (fun j ↦ ⟪e j t, ∑ i, c i • e i t⟫_ℝ) = frameMetric e t *ᵥ c := by
    ext j; simp [Matrix.mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm]
  rw [frameCoord_def, hg, Matrix.mulVec_mulVec, invFrameMetric_mul_frameMetric hli,
    Matrix.one_mulVec]

/-- If $e$ is a $C^1$ moving frame on $J$ and $w$ is $C^1$ on $J$, then
`t ↦ frameCoord e t (w t)` is $C^1$ on $J$. -/
theorem contDiffOn_frameCoord {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) {w : ℝ → EuclideanSpace ℝ (Fin ν)} (hw : ContDiffOn ℝ 1 w J) :
    ContDiffOn ℝ 1 (fun t ↦ frameCoord e t (w t)) J := by
  have he_cd : ∀ j, ContDiffOn ℝ 1 (e j) J := ((isMovingFrame_def M n J γ e).mp he).1
  have hinv := contDiffOn_matrix_iff.mp (contDiffOn_invFrameMetric he)
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have hsum : ContDiffOn ℝ 1 (fun t ↦ ∑ j : Fin n, invFrameMetric e t i j * ⟪e j t, w t⟫_ℝ) J :=
    ContDiffOn.sum fun j _ ↦ (hinv i j).mul ((he_cd j).inner ℝ hw)
  exact hsum.congr fun t _ ↦ by simp [frameCoord_def, Matrix.mulVec, dotProduct]

private theorem IsMovingFrame.mono_subset {K : Set ℝ} {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) (hKJ : K ⊆ J) : IsMovingFrame M n K γ e := by
  obtain ⟨he_cd, he_pt⟩ := (isMovingFrame_def M n J γ e).mp he
  exact (isMovingFrame_def M n K γ e).mpr
    ⟨fun i ↦ (he_cd i).mono hKJ, fun t ht ↦ he_pt t (hKJ ht)⟩

private theorem IsRollingCurve.mono_subinterval {x : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hx : IsRollingCurve M I γ x) (hJI : J ⊆ I) (hJ : J.OrdConnected) (hJn : J.Nontrivial) :
    IsRollingCurve M J γ x :=
  hx.mono hJI (uniqueDiffOn_of_ordConnected_nontrivial hJ hJn) fun _ _ ↦
    Filter.mem_of_superset self_mem_nhdsWithin hJI

/-- On any nondegenerate interval $J$ carrying a $C^1$ moving frame $e$ along a $C^1$ curve
$\gamma$, every initial point $x_0 \in H_s$ ($s \in J$) extends to a rolling curve on $J$. -/
theorem exists_isRollingCurve_of_isMovingFrame (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hγ : ContDiffOn ℝ 1 γ J) {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) {s : ℝ} (hs : s ∈ J)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin ν), IsRollingCurve M J γ x ∧ x s = x₀ := by
  let lam₀ : Fin n → ℝ := frameCoord e s (x₀ - γ s)
  have hB : ContDiffOn ℝ (0 : ℕ) (rollingMatrix J e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingMatrix hJ hJn he)
  have hb : ContDiffOn ℝ (0 : ℕ) (rollingVector J γ e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingVector hJ hJn hγ he)
  obtain ⟨X, -, -, -, hinhom⟩ := exists_fundamentalMatrix_and_unique_inhomogeneous hJ hJn hB hb
  obtain ⟨hlam_cd, hlam_s, hlam_ode, -⟩ := hinhom s hs lam₀
  refine ⟨frameCurve γ e (odeInhomSolution X (rollingVector J γ e) s lam₀),
    (isRollingCurve_coord_iff hJ hJn (hγ.differentiableOn one_ne_zero) he
      (hlam_cd.differentiableOn (by simp))).mpr hlam_ode, ?_⟩
  rw [frameCurve_apply, hlam_s, sum_frameCoord_smul_eq he hs (mem_affineTangentSpace_iff.mp hx₀),
    add_sub_cancel]

private theorem glue_isRollingCurve_Icc {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin ν)} {a b c d r : ℝ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hr : r ∈ Icc b c)
    (hx₁ : IsRollingCurve M (Icc a c) γ x₁) (hx₂ : IsRollingCurve M (Icc b d) γ x₂)
    (hr_eq : x₁ r = x₂ r) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin ν),
      IsRollingCurve M (Icc a d) γ x ∧ EqOn x x₁ (Icc a c) ∧ EqOn x x₂ (Icc b d) := by
  have hbc_nt : (Icc b c).Nontrivial :=
    ⟨b, left_mem_Icc.mpr hbc.le, c, right_mem_Icc.mpr hbc.le, hbc.ne⟩
  have h_ov : EqOn x₁ x₂ (Icc b c) :=
    eqOn_of_isRollingCurve ordConnected_Icc hbc_nt
      (hx₁.mono_subinterval (Icc_subset_Icc_left hab) ordConnected_Icc hbc_nt)
      (hx₂.mono_subinterval (Icc_subset_Icc_right hcd) ordConnected_Icc hbc_nt) hr hr_eq
  obtain ⟨hx₁_d, hx₁_m, hx₁_o⟩ := (isRollingCurve_def M (Icc a c) γ x₁).mp hx₁
  obtain ⟨hx₂_d, hx₂_m, hx₂_o⟩ := (isRollingCurve_def M (Icc b d) γ x₂).mp hx₂
  let x : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦ if t ≤ c then x₁ t else x₂ t
  have hx_eq1 : EqOn x x₁ (Icc a c) := fun _ ht ↦ by simp only [x, ht.2, ↓reduceIte]
  have hx_eq2 : EqOn x x₂ (Icc b d) := fun t ht ↦ by
    dsimp only [x]; split_ifs with htc; exacts [h_ov ⟨ht.1, htc⟩, rfl]
  have hu_ad : UniqueDiffOn ℝ (Icc a d) := uniqueDiffOn_Icc ((hab.trans_lt hbc).trans_le hcd)
  have hhd : ∀ t ∈ Icc a d,
      ∃ v, HasDerivWithinAt x v (Icc a d) t ∧ ∀ w ∈ tangentSubspace M (γ t), ⟪v, w⟫_ℝ = 0 := by
    intro t ht
    by_cases htc : t < c
    · have ht1 : t ∈ Icc a c := ⟨ht.1, htc.le⟩
      have hnh : Icc a c ∈ nhdsWithin t (Icc a d) :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio c, Iio_mem_nhds htc, fun _ ⟨huU, huI⟩ ↦ ⟨huI.1, huU.le⟩⟩
      exact ⟨derivWithin x₁ (Icc a c) t,
        ((hx₁_d t ht1).hasDerivWithinAt.congr hx_eq1 (hx_eq1 ht1)).mono_of_mem_nhdsWithin hnh,
        hx₁_o t ht1⟩
    · have hbt : b < t := hbc.trans_le (not_lt.mp htc)
      have ht2 : t ∈ Icc b d := ⟨hbt.le, ht.2⟩
      have hnh : Icc b d ∈ nhdsWithin t (Icc a d) :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Ioi b, Ioi_mem_nhds hbt, fun _ ⟨huU, huI⟩ ↦ ⟨huU.le, huI.2⟩⟩
      exact ⟨derivWithin x₂ (Icc b d) t,
        ((hx₂_d t ht2).hasDerivWithinAt.congr hx_eq2 (hx_eq2 ht2)).mono_of_mem_nhdsWithin hnh,
        hx₂_o t ht2⟩
  refine ⟨x, (isRollingCurve_def M (Icc a d) γ x).mpr
    ⟨fun t ht ↦ (Classical.choose_spec (hhd t ht)).1.differentiableWithinAt, ?_, ?_⟩,
    hx_eq1, hx_eq2⟩
  · intro t ht
    by_cases htc : t ≤ c
    · exact hx_eq1 ⟨ht.1, htc⟩ ▸ hx₁_m t ⟨ht.1, htc⟩
    · have ht2 : t ∈ Icc b d := ⟨hbc.le.trans (not_le.mp htc).le, ht.2⟩
      exact hx_eq2 ht2 ▸ hx₂_m t ht2
  · intro t ht w hw
    obtain ⟨v, hdv, horth⟩ := hhd t ht
    exact hdv.derivWithin (hu_ad t ht) ▸ horth w hw

private theorem exists_isRollingCurve_Icc
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hγ : ContDiffOn ℝ 1 γ I) (hγM : Set.MapsTo γ I M) {p₀ q₀ : ℝ} (hpq₀ : p₀ < q₀)
    (hsub₀ : Icc p₀ q₀ ⊆ I) {s : ℝ} (hs : s ∈ Icc p₀ q₀)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin ν), IsRollingCurve M (Icc p₀ q₀) γ x ∧ x s = x₀ := by
  classical
  have hnt₀ : (Icc p₀ q₀).Nontrivial :=
    ⟨p₀, left_mem_Icc.mpr hpq₀.le, q₀, right_mem_Icc.mpr hpq₀.le, hpq₀.ne⟩
  have hloc : ∀ τ : Icc p₀ q₀,
      ∃ (a b : ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)),
        a < (τ : ℝ) ∧ (τ : ℝ) < b ∧ IsMovingFrame M n (Icc p₀ q₀ ∩ Ioo a b) γ e := fun τ ↦ by
    obtain ⟨a, b, e, ha, hb, -, -, he⟩ :=
      exists_local_movingFrame hM ordConnected_Icc hnt₀ (hγ.mono hsub₀) (hγM.mono_left hsub₀) τ.2
    exact ⟨a, b, e, ha, hb, he⟩
  let U : Icc p₀ q₀ → Set ℝ := fun τ ↦
    Ioo (Classical.choose (hloc τ)) (Classical.choose (Classical.choose_spec (hloc τ)))
  have hcov : Icc p₀ q₀ ⊆ ⋃ τ : Icc p₀ q₀, U τ := fun t ht ↦ by
    obtain ⟨_, ha, hb, -⟩ := Classical.choose_spec (Classical.choose_spec (hloc ⟨t, ht⟩))
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, ha, hb⟩
  obtain ⟨δ, hδ_pos, hleb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_Icc (fun _ ↦ isOpen_Ioo) hcov
  have hsmall : ∀ {u v : ℝ} (huv : u < v) (huv_sub : Icc u v ⊆ Icc p₀ q₀), v - u ≤ δ →
      ∀ {r : ℝ}, r ∈ Icc u v → ∀ {y₀ : EuclideanSpace ℝ (Fin ν)},
        y₀ ∈ affineTangentSpace M γ r → ∃ x, IsRollingCurve M (Icc u v) γ x ∧ x r = y₀ := by
    intro u v huv huv_sub hlen r hr y₀ hy₀
    let mid : ℝ := (u + v) / 2
    obtain ⟨i, hball⟩ := hleb mid (huv_sub ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩)
    obtain ⟨e, -, -, he⟩ := Classical.choose_spec (Classical.choose_spec (hloc i))
    have huv_nt : (Icc u v).Nontrivial :=
      ⟨u, left_mem_Icc.mpr huv.le, v, right_mem_Icc.mpr huv.le, huv.ne⟩
    have huv_in : Icc u v ⊆ Icc p₀ q₀ ∩ U i := fun t ht ↦
      ⟨huv_sub ht, hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by dsimp [mid]; linarith [ht.1, ht.2], by dsimp [mid]; linarith [ht.1, ht.2]⟩⟩
    exact exists_isRollingCurve_of_isMovingFrame ordConnected_Icc huv_nt
      (hγ.mono (huv_sub.trans hsub₀)) (he.mono_subset huv_in) hr hy₀
  have hstep : ∀ (m : ℕ) {p q : ℝ} (hpq : p < q) (hpq_sub : Icc p q ⊆ Icc p₀ q₀),
      q - p ≤ ((m : ℝ) + 1) * (δ / 2) → ∀ {r : ℝ}, r ∈ Icc p q →
        ∀ {y₀ : EuclideanSpace ℝ (Fin ν)}, y₀ ∈ affineTangentSpace M γ r →
          ∃ x, IsRollingCurve M (Icc p q) γ x ∧ x r = y₀ := by
    intro m
    induction m with
    | zero =>
      intro p q hpq hpq_sub hlen r hr y₀ hy₀
      exact hsmall hpq hpq_sub (by linarith) hr hy₀
    | succ m ih =>
      intro p q hpq hpq_sub hlen r hr y₀ hy₀
      by_cases hle : q - p ≤ δ
      · exact hsmall hpq hpq_sub hle hr hy₀
      · let b : ℝ := q - δ
        let c : ℝ := q - δ / 2
        have hpb : p ≤ b := by dsimp [b]; linarith
        have hbc : b < c := by dsimp [b, c]; linarith
        have hcq : c ≤ q := by dsimp [c]; linarith
        have hpc : p < c := hpb.trans_lt hbc
        have hbq : b < q := hbc.trans_le hcq
        have hpc_sub : Icc p c ⊆ Icc p₀ q₀ := (Icc_subset_Icc_right hcq).trans hpq_sub
        have hbq_sub : Icc b q ⊆ Icc p₀ q₀ := (Icc_subset_Icc_left hpb).trans hpq_sub
        have hpc_len : c - p ≤ ((m : ℝ) + 1) * (δ / 2) := by
          push_cast at hlen; dsimp [c]; linarith
        have hbq_len : q - b ≤ δ := by dsimp [b]; linarith
        by_cases hrc : r ≤ c
        · obtain ⟨x₁, hx₁, hx₁r⟩ := ih hpc hpc_sub hpc_len ⟨hr.1, hrc⟩ hy₀
          have hx₁_m :=
            ((isRollingCurve_def M (Icc p c) γ x₁).mp hx₁).2.1 c (right_mem_Icc.mpr hpc.le)
          obtain ⟨x₂, hx₂, hx₂c⟩ := hsmall hbq hbq_sub hbq_len ⟨hbc.le, hcq⟩ hx₁_m
          obtain ⟨x, hx, hxeq1, -⟩ :=
            glue_isRollingCurve_Icc hpb hbc hcq (right_mem_Icc.mpr hbc.le) hx₁ hx₂ hx₂c.symm
          exact ⟨x, hx, (hxeq1 ⟨hr.1, hrc⟩).trans hx₁r⟩
        · have hbr : b ≤ r := hbc.le.trans (not_le.mp hrc).le
          obtain ⟨x₂, hx₂, hx₂r⟩ := hsmall hbq hbq_sub hbq_len ⟨hbr, hr.2⟩ hy₀
          have hx₂_m :=
            ((isRollingCurve_def M (Icc b q) γ x₂).mp hx₂).2.1 b (left_mem_Icc.mpr hbq.le)
          obtain ⟨x₁, hx₁, hx₁b⟩ := ih hpc hpc_sub hpc_len ⟨hpb, hbc.le⟩ hx₂_m
          obtain ⟨x, hx, -, hxeq2⟩ :=
            glue_isRollingCurve_Icc hpb hbc hcq (left_mem_Icc.mpr hbc.le) hx₁ hx₂ hx₁b
          exact ⟨x, hx, (hxeq2 ⟨hbr, hr.2⟩).trans hx₂r⟩
  let m : ℕ := ⌈(q₀ - p₀) / (δ / 2)⌉₊
  have hm_le : q₀ - p₀ ≤ ((m : ℝ) + 1) * (δ / 2) := by
    have hmul : q₀ - p₀ ≤ (m : ℝ) * (δ / 2) :=
      (div_le_iff₀ (half_pos hδ_pos)).mp (Nat.le_ceil ((q₀ - p₀) / (δ / 2)))
    have hexp : ((m : ℝ) + 1) * (δ / 2) = (m : ℝ) * (δ / 2) + δ / 2 := by ring
    linarith
  exact hstep m hpq₀ Subset.rfl hm_le hs hx₀

private theorem exists_Icc_containing_mem_nhdsWithin (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ∃ p q : ℝ, p < q ∧ Icc p q ⊆ I ∧ s ∈ Icc p q ∧ t ∈ Icc p q ∧ Icc p q ∈ nhdsWithin t I := by
  by_cases hL : ∃ l ∈ I, l < t
  · obtain ⟨l, hlI, hlt⟩ := hL
    let p : ℝ := min l s
    have hpI : p ∈ I := by rcases min_choice l s with hp | hp <;> simpa [p, hp]
    have hpt : p < t := lt_of_le_of_lt (min_le_left l s) hlt
    by_cases hR : ∃ r ∈ I, t < r
    · obtain ⟨r, hrI, htr⟩ := hR
      let q : ℝ := max r s
      have hqI : q ∈ I := by rcases max_choice r s with hq | hq <;> simpa [q, hq]
      have htq : t < q := lt_of_lt_of_le htr (le_max_left r s)
      exact ⟨p, q, hpt.trans htq, hI.out hpI hqI, ⟨min_le_right l s, le_max_right r s⟩,
        ⟨hpt.le, htq.le⟩, nhdsWithin_le_nhds (Icc_mem_nhds hpt htq)⟩
    · push Not at hR
      exact ⟨p, t, hpt, hI.out hpI ht, ⟨min_le_right l s, hR s hs⟩, ⟨hpt.le, le_rfl⟩,
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Ioi p, Ioi_mem_nhds hpt, fun u ⟨huU, huI⟩ ↦ ⟨huU.le, hR u huI⟩⟩⟩
  · push Not at hL
    by_cases hR : ∃ r ∈ I, t < r
    · obtain ⟨r, hrI, htr⟩ := hR
      let q : ℝ := max r s
      have hqI : q ∈ I := by rcases max_choice r s with hq | hq <;> simpa [q, hq]
      have htq : t < q := lt_of_lt_of_le htr (le_max_left r s)
      exact ⟨t, q, htq, hI.out ht hqI, ⟨hL s hs, le_max_right r s⟩, ⟨le_rfl, htq.le⟩,
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio q, Iio_mem_nhds htq, fun u ⟨huU, huI⟩ ↦ ⟨hL u huI, huU.le⟩⟩⟩
    · push Not at hR
      obtain ⟨y, hyI, hyt⟩ := hIn.exists_ne t
      exact False.elim (hyt (le_antisymm (hR y hyI) (hL y hyI)))

/-- Global existence of rolling tangent space trajectories on any nondegenerate interval
$I \subset \mathbb{R}$: for an $n$-dimensional $C^2$ embedded submanifold
$M \subset \mathbb{R}^\nu$, a $C^1$ curve $\gamma : \mathbb{R} \to \mathbb{R}^\nu$ mapping $I$
into $M$, $s \in I$, and $x_0 \in H_s$, there exists a rolling curve $x$ on $I$ satisfying
$x(s) = x_0$. -/
theorem exists_isRollingCurve
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin ν), IsRollingCurve M I γ x ∧ x s = x₀ := by
  classical
  obtain ⟨s₁, hs₁, hs₁_ne⟩ := hIn.exists_ne s
  have hp_mem : ∀ {t : ℝ}, t ∈ I → min s (min s₁ t) ∈ I := by
    intro t ht
    rcases min_choice s (min s₁ t) with h | h; · rwa [h]
    rw [h]; rcases min_choice s₁ t with h' | h' <;> rwa [h']
  have hq_mem : ∀ {t : ℝ}, t ∈ I → max s (max s₁ t) ∈ I := by
    intro t ht
    rcases max_choice s (max s₁ t) with h | h; · rwa [h]
    rw [h]; rcases max_choice s₁ t with h' | h' <;> rwa [h']
  have hpq_lt : ∀ t : ℝ, min s (min s₁ t) < max s (max s₁ t) := fun t ↦ by
    rcases lt_or_gt_of_ne hs₁_ne with hlt | hgt
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (hlt.trans_le (le_max_left _ _))
    · exact (min_le_left _ _).trans_lt (hgt.trans_le ((le_max_left _ _).trans (le_max_right _ _)))
  have hloc : ∀ {t : ℝ}, t ∈ I →
      ∃ y, IsRollingCurve M (Icc (min s (min s₁ t)) (max s (max s₁ t))) γ y ∧ y s = x₀ :=
    fun ht ↦ exists_isRollingCurve_Icc hM hγ hγM (hpq_lt _)
      (hI.out (hp_mem ht) (hq_mem ht)) ⟨min_le_left _ _, le_max_left _ _⟩ hx₀
  let x : ℝ → EuclideanSpace ℝ (Fin ν) :=
    fun t ↦ if ht : t ∈ I then Classical.choose (hloc ht) t else x₀
  have hx_agree : ∀ {p q : ℝ} (hpq : p < q) (hsub : Icc p q ⊆ I) (hs_pq : s ∈ Icc p q)
      {y : ℝ → EuclideanSpace ℝ (Fin ν)} (hy : IsRollingCurve M (Icc p q) γ y),
      y s = x₀ → EqOn x y (Icc p q) := by
    intro p q hpq hsub hs_pq y hy hys t ht_pq
    have htI : t ∈ I := hsub ht_pq
    let p_t : ℝ := min s (min s₁ t)
    let q_t : ℝ := max s (max s₁ t)
    let P : ℝ := min p p_t
    let Q : ℝ := max q q_t
    have hP_I : P ∈ I := by
      rcases min_choice p p_t with h | h
      · simpa [P, h] using hsub (left_mem_Icc.mpr hpq.le)
      · simpa [P, h] using hp_mem htI
    have hQ_I : Q ∈ I := by
      rcases max_choice q q_t with h | h
      · simpa [Q, h] using hsub (right_mem_Icc.mpr hpq.le)
      · simpa [Q, h] using hq_mem htI
    have hPQ : P < Q := (min_le_left p p_t).trans_lt (hpq.trans_le (le_max_left q q_t))
    obtain ⟨z, hz, hzs⟩ := exists_isRollingCurve_Icc hM hγ hγM hPQ (hI.out hP_I hQ_I)
      ⟨(min_le_left _ _).trans hs_pq.1, hs_pq.2.trans (le_max_left _ _)⟩ hx₀
    have hnt_pq : (Icc p q).Nontrivial :=
      ⟨p, left_mem_Icc.mpr hpq.le, q, right_mem_Icc.mpr hpq.le, hpq.ne⟩
    have hz_y : z t = y t :=
      eqOn_of_isRollingCurve ordConnected_Icc hnt_pq
        (hz.mono_subinterval (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
          ordConnected_Icc hnt_pq)
        hy hs_pq (hzs.trans hys.symm) ht_pq
    obtain ⟨hy_t, hy_ts⟩ := Classical.choose_spec (hloc htI)
    have hnt_t : (Icc p_t q_t).Nontrivial :=
      ⟨p_t, left_mem_Icc.mpr (hpq_lt t).le, q_t, right_mem_Icc.mpr (hpq_lt t).le, (hpq_lt t).ne⟩
    have ht_ptqt : t ∈ Icc p_t q_t :=
      ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    have hz_yt : z t = Classical.choose (hloc htI) t :=
      eqOn_of_isRollingCurve ordConnected_Icc hnt_t
        (hz.mono_subinterval (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
          ordConnected_Icc hnt_t)
        hy_t ⟨min_le_left _ _, le_max_left _ _⟩ (hzs.trans hy_ts.symm) ht_ptqt
    have hxt : x t = Classical.choose (hloc htI) t := by simp only [x, htI, ↓reduceDIte]
    exact hxt.trans (hz_yt.symm.trans hz_y)
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  refine ⟨x, (isRollingCurve_def M I γ x).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨p, q, hpq, hsub, hs_pq, ht_pq, hnhds⟩ :=
      exists_Icc_containing_mem_nhdsWithin hI hIn hs ht
    obtain ⟨y, hy, hys⟩ := exists_isRollingCurve_Icc hM hγ hγM hpq hsub hs_pq hx₀
    have hy_d := ((isRollingCurve_def M (Icc p q) γ y).mp hy).1
    have heq := hx_agree hpq hsub hs_pq hy hys
    exact (((hy_d t ht_pq).hasDerivWithinAt.congr heq (heq ht_pq)).mono_of_mem_nhdsWithin
      hnhds).differentiableWithinAt
  · intro t ht
    obtain ⟨p, q, hpq, hsub, hs_pq, ht_pq, -⟩ :=
      exists_Icc_containing_mem_nhdsWithin hI hIn hs ht
    obtain ⟨y, hy, hys⟩ := exists_isRollingCurve_Icc hM hγ hγM hpq hsub hs_pq hx₀
    exact hx_agree hpq hsub hs_pq hy hys ht_pq ▸
      ((isRollingCurve_def M (Icc p q) γ y).mp hy).2.1 t ht_pq
  · intro t ht v hv
    obtain ⟨p, q, hpq, hsub, hs_pq, ht_pq, hnhds⟩ :=
      exists_Icc_containing_mem_nhdsWithin hI hIn hs ht
    obtain ⟨y, hy, hys⟩ := exists_isRollingCurve_Icc hM hγ hγM hpq hsub hs_pq hx₀
    obtain ⟨hy_d, -, hy_o⟩ := (isRollingCurve_def M (Icc p q) γ y).mp hy
    have heq := hx_agree hpq hsub hs_pq hy hys
    have hdx : HasDerivWithinAt x (derivWithin y (Icc p q) t) I t :=
      ((hy_d t ht_pq).hasDerivWithinAt.congr heq (heq ht_pq)).mono_of_mem_nhdsWithin hnhds
    exact hdx.derivWithin (huI t ht) ▸ hy_o t ht_pq v hv
  · simp only [x, hs, ↓reduceDIte]
    exact (Classical.choose_spec (hloc hs)).2

/-- Global existence and uniqueness on $I$ of rolling tangent space trajectories passing through
$x_0 \in H_s$ at parameter $s \in I$. -/
theorem exists_unique_isRollingCurve
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin ν),
      IsRollingCurve M I γ x ∧ x s = x₀ ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin ν),
          IsRollingCurve M I γ y → y s = x₀ → Set.EqOn y x I := by
  obtain ⟨x, hx, hxs⟩ := exists_isRollingCurve hM hI hIn hγ hγM hs hx₀
  exact ⟨x, hx, hxs, fun y hy hys ↦ eqOn_of_isRollingCurve hI hIn hy hx hs (hys.trans hxs.symm)⟩

/-- Open-interval global existence of rolling tangent space trajectories, requiring no explicit
nondegeneracy hypothesis on $I$. -/
theorem exists_isRollingCurve_isOpen
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hIopen : IsOpen I) (hI : I.OrdConnected) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin ν), IsRollingCurve M I γ x ∧ x s = x₀ :=
  exists_isRollingCurve hM hI (nontrivial_of_isOpen_nonempty hIopen ⟨s, hs⟩) hγ hγM hs hx₀

end GlobalExistence

/-! ### Rolling trajectories, parallel transport, affine isometries, and trace maps -/

section DefinitionsAndUnconditional

variable {ν : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin ν)}

/-- The rolling tangent space trajectory $x_{s, x_0} : \mathbb{R} \to \mathbb{R}^\nu$ along
$\gamma$ on $I$ passing through $x_0$ at parameter $s$, defaulting to the constant curve $x_0$
when no such rolling curve exists. -/
noncomputable def rollingCurve (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s : ℝ) (x₀ : EuclideanSpace ℝ (Fin ν)) :
    ℝ → EuclideanSpace ℝ (Fin ν) := by
  classical
  exact if h : ∃ x, IsRollingCurve M I γ x ∧ x s = x₀ then Classical.choose h else fun _ ↦ x₀

/-- The two-parameter rolling tangent space map $\mathrm{RTS}(t, s)(x_0) = x_{s, x_0}(t)$
transporting points from $H_s$ to $H_t$ along $\gamma$ on $I$. -/
noncomputable def rollingTangentMap (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t s : ℝ) (x₀ : EuclideanSpace ℝ (Fin ν)) :
    EuclideanSpace ℝ (Fin ν) :=
  rollingCurve M I γ s x₀ t

/-- Unfolded trajectory-evaluation formula for `rollingTangentMap`. -/
theorem rollingTangentMap_def (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t s : ℝ) (x₀ : EuclideanSpace ℝ (Fin ν)) :
    rollingTangentMap M I γ t s x₀ = rollingCurve M I γ s x₀ t := by
  rfl

/-- At the initial parameter $s$, `rollingCurve M I γ s x₀ s` evaluates to $x_0$. -/
@[simp]
theorem rollingCurve_self (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s : ℝ) (x₀ : EuclideanSpace ℝ (Fin ν)) :
    rollingCurve M I γ s x₀ s = x₀ := by
  classical
  unfold rollingCurve
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · rfl

/-- At coinciding parameters $t = s$, `rollingTangentMap M I γ s s x₀` equals $x_0$. -/
@[simp]
theorem rollingTangentMap_self (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s : ℝ) (x₀ : EuclideanSpace ℝ (Fin ν)) :
    rollingTangentMap M I γ s s x₀ = x₀ :=
  rollingCurve_self M I γ s x₀

/-- If $x$ satisfies `IsRollingCurve M I γ x` and $x(s) = x_0$ on a nondegenerate interval $I$,
then `rollingTangentMap M I γ t s x₀ = x t` for every $t \in I$. -/
theorem eqOn_rollingCurve_of_isRollingCurve (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {x : ℝ → EuclideanSpace ℝ (Fin ν)} {s : ℝ} (hs : s ∈ I) {x₀ : EuclideanSpace ℝ (Fin ν)}
    (hx : IsRollingCurve M I γ x) (hxs : x s = x₀) {t : ℝ} (ht : t ∈ I) :
    rollingTangentMap M I γ t s x₀ = x t := by
  classical
  have hex : ∃ y, IsRollingCurve M I γ y ∧ y s = x₀ := ⟨x, hx, hxs⟩
  have hrc : rollingCurve M I γ s x₀ = Classical.choose hex := by
    unfold rollingCurve; simp only [hex, ↓reduceDIte]
  obtain ⟨hy, hys⟩ := Classical.choose_spec hex
  rw [rollingTangentMap_def, hrc]
  exact eqOn_of_isRollingCurve hI hIn hy hx hs (hys.trans hxs.symm) ht

/-- Parallel transport $\mathrm{PT}(t, s)(v) \in T_{\gamma(t)} M$ along $\gamma$ on $I$, extended
to all ambient vectors $v \in \mathbb{R}^\nu$ via orthogonal projection onto $T_{\gamma(s)} M$. -/
noncomputable def parallelTransportVec (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t s : ℝ) (v : EuclideanSpace ℝ (Fin ν)) :
    EuclideanSpace ℝ (Fin ν) :=
  rollingTangentMap M I γ t s (γ s + tangentProj M γ s v) - rollingTangentMap M I γ t s (γ s)

/-- Unfolded difference formula for `parallelTransportVec`. -/
theorem parallelTransportVec_def (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t s : ℝ) (v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ t s v =
      rollingTangentMap M I γ t s (γ s + tangentProj M γ s v) -
        rollingTangentMap M I γ t s (γ s) := by
  rfl

/-- Precomposing `parallelTransportVec` with `tangentProj M γ s` leaves it unchanged. -/
@[simp]
theorem parallelTransportVec_tangentProj (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t s : ℝ) (v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ t s (tangentProj M γ s v) = parallelTransportVec M I γ t s v := by
  rw [parallelTransportVec_def, tangentProj_of_mem (tangentProj_mem M γ s v),
    ← parallelTransportVec_def]

/-- For $v \in T_{\gamma(s)} M$, `parallelTransportVec` equals
$\mathrm{RTS}(t, s)(\gamma(s) + v) - \mathrm{RTS}(t, s)(\gamma(s))$. -/
theorem parallelTransportVec_of_mem {t s : ℝ} {v : EuclideanSpace ℝ (Fin ν)}
    (hv : v ∈ tangentSubspace M (γ s)) :
    parallelTransportVec M I γ t s v =
      rollingTangentMap M I γ t s (γ s + v) - rollingTangentMap M I γ t s (γ s) := by
  rw [parallelTransportVec_def, tangentProj_of_mem hv]

/-- Parallel transport maps the zero vector to zero. -/
@[simp]
theorem parallelTransportVec_zero (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t s : ℝ) :
    parallelTransportVec M I γ t s 0 = 0 := by
  simp [parallelTransportVec_def]

/-- At coinciding parameters $t = s$, `parallelTransportVec` equals `tangentProj M γ s`. -/
@[simp]
theorem parallelTransportVec_self (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s : ℝ) (v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ s s v = tangentProj M γ s v := by
  simp [parallelTransportVec_def]

/-- At coinciding parameters $t = s$, `parallelTransportVec M I γ s s v = v` on $T_{\gamma(s)} M$.
-/
theorem parallelTransportVec_self_of_mem {s : ℝ} {v : EuclideanSpace ℝ (Fin ν)}
    (hv : v ∈ tangentSubspace M (γ s)) : parallelTransportVec M I γ s s v = v := by
  rw [parallelTransportVec_self, tangentProj_of_mem hv]

/-- Every affine tangent space $H_t = \gamma(t) + T_{\gamma(t)} M$ is nonempty, witnessed by
$\gamma(t) \in H_t$. -/
scoped instance instNonemptyAffineTangentSpace (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) : Nonempty (affineTangentSpace M γ t) :=
  ⟨⟨γ t, self_mem_affineTangentSpace M γ t⟩⟩

/-- Canonical linear isometric identification between `(affineTangentSpace M γ t).direction` and
`tangentSubspace M (γ t)` preserving ambient Euclidean vectors. -/
noncomputable def directionEquivTangentSubspace (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    (affineTangentSpace M γ t).direction ≃ₗᵢ[ℝ] tangentSubspace M (γ t) where
  toFun v := ⟨v.1, direction_affineTangentSpace M γ t ▸ v.2⟩
  invFun v := ⟨v.1, (direction_affineTangentSpace M γ t).symm ▸ v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Ambient coercion of `directionEquivTangentSubspace`. -/
@[simp]
theorem coe_directionEquivTangentSubspace (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) (v : (affineTangentSpace M γ t).direction) :
    ((directionEquivTangentSubspace M γ t v : tangentSubspace M (γ t)) :
      EuclideanSpace ℝ (Fin ν)) = v := by
  rfl

/-- Ambient coercion of `(directionEquivTangentSubspace M γ t).symm`. -/
@[simp]
theorem coe_directionEquivTangentSubspace_symm (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) (v : tangentSubspace M (γ t)) :
    (((directionEquivTangentSubspace M γ t).symm v : (affineTangentSpace M γ t).direction) :
      EuclideanSpace ℝ (Fin ν)) = v := by
  rfl

/-- The trace curve $(\mathcal{T}_s \gamma)(t) = \mathrm{RTS}(s, t)(\gamma(t)) \in H_s$ in the
fixed affine tangent space $H_s$ obtained by rolling $\gamma(t) \in H_t$ back to parameter $s$. -/
noncomputable def traceCurve (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s t : ℝ) : EuclideanSpace ℝ (Fin ν) :=
  rollingTangentMap M I γ s t (γ t)

/-- Unfolded `rollingTangentMap` formula for `traceCurve`. -/
theorem traceCurve_def (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s t : ℝ) :
    traceCurve M I γ s t = rollingTangentMap M I γ s t (γ t) := by
  rfl

/-- At the base parameter $t = s$, the trace curve passes through $\gamma(s)$. -/
@[simp]
theorem traceCurve_self (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s : ℝ) :
    traceCurve M I γ s s = γ s :=
  rollingTangentMap_self M I γ s (γ s)

/-- The trace vector field $(\mathcal{T}_s v)(t) = \mathrm{PT}(s, t)(v(t)) \in T_{\gamma(s)} M$
associated to a vector field $v$ along $\gamma$ on $I$. -/
noncomputable def traceField (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    EuclideanSpace ℝ (Fin ν) :=
  parallelTransportVec M I γ s t (v t)

/-- Unfolded `parallelTransportVec` formula for `traceField`. -/
theorem traceField_def (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (s : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    traceField M I γ s v t = parallelTransportVec M I γ s t (v t) := by
  rfl

/-- If $v(s) \in T_{\gamma(s)} M$, then `traceField M I γ s v s = v s`. -/
theorem traceField_self {v : ℝ → EuclideanSpace ℝ (Fin ν)} {s : ℝ}
    (hv : v s ∈ tangentSubspace M (γ s)) : traceField M I γ s v s = v s :=
  parallelTransportVec_self_of_mem hv

end DefinitionsAndUnconditional

/-! ### Isometric, affine, moving-frame, and trace properties under submanifold hypotheses -/

section SubmanifoldProperties

variable {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))}
  (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
  {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 1 γ I)
  (hγM : Set.MapsTo γ I M)

private theorem odeTransitionMatrix_eq_of_fundamentalMatrix {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hB : ContDiffOn ℝ (0 : ℕ) B J) {X₁ X₂ : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hX₁ : ContDiffOn ℝ 1 (fun τ ↦ (X₁ τ : Matrix (Fin n) (Fin n) ℝ)) J)
    (hX₁_d : ∀ τ ∈ J, derivWithin (fun r ↦ (X₁ r : Matrix (Fin n) (Fin n) ℝ)) J τ =
      B τ * (X₁ τ : Matrix (Fin n) (Fin n) ℝ))
    (hX₂ : ContDiffOn ℝ 1 (fun τ ↦ (X₂ τ : Matrix (Fin n) (Fin n) ℝ)) J)
    (hX₂_d : ∀ τ ∈ J, derivWithin (fun r ↦ (X₂ r : Matrix (Fin n) (Fin n) ℝ)) J τ =
      B τ * (X₂ τ : Matrix (Fin n) (Fin n) ℝ))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    odeTransitionMatrix X₁ t s = odeTransitionMatrix X₂ t s := by
  have huJ := uniqueDiffOn_of_ordConnected_nontrivial hJ hJn
  obtain ⟨X₀, -, -, -, hinhom₀⟩ :=
    exists_fundamentalMatrix_and_unique_inhomogeneous hJ hJn hB
      (contDiffOn_const (c := (0 : Fin n → ℝ)))
  have hcol : ∀ {Y : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ},
      ContDiffOn ℝ 1 (fun τ ↦ (Y τ : Matrix (Fin n) (Fin n) ℝ)) J →
      (∀ τ ∈ J, derivWithin (fun r ↦ (Y r : Matrix (Fin n) (Fin n) ℝ)) J τ =
        B τ * (Y τ : Matrix (Fin n) (Fin n) ℝ)) →
      odeTransitionMatrix Y t s = odeTransitionMatrix X₀ t s := by
    intro Y hY hY_d
    have hY_diff := hY.differentiableOn one_ne_zero
    have hmul_eq : (Y t : Matrix (Fin n) (Fin n) ℝ) =
        (odeTransitionMatrix X₀ t s : Matrix (Fin n) (Fin n) ℝ) *
          (Y s : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      let μ : ℝ → Fin n → ℝ := fun τ k ↦ (Y τ : Matrix (Fin n) (Fin n) ℝ) k j
      have hμ_diff : DifferentiableOn ℝ μ J := differentiableOn_pi.mpr fun k ↦
        ((contDiffOn_matrix_iff.mp hY) k j).differentiableOn one_ne_zero
      have hμ_ode : ∀ τ ∈ J, derivWithin μ J τ = B τ *ᵥ μ τ + 0 := by
        intro τ hτ
        have hd_mat : HasDerivWithinAt (fun r ↦ (Y r : Matrix (Fin n) (Fin n) ℝ))
            (B τ * (Y τ : Matrix (Fin n) (Fin n) ℝ)) J τ :=
          hY_d τ hτ ▸ (hY_diff τ hτ).hasDerivWithinAt
        ext k
        let Pk : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
          ((LinearMap.proj j).comp
            ((LinearMap.proj k).comp
              (Matrix.ofLinearEquiv ℝ).symm.toLinearMap)).toContinuousLinearMap
        let Qk : (Fin n → ℝ) →L[ℝ] ℝ := (LinearMap.proj k).toContinuousLinearMap
        have hdk : HasDerivWithinAt (fun r ↦ μ r k)
            ((B τ * (Y τ : Matrix (Fin n) (Fin n) ℝ)) k j) J τ :=
          Pk.hasFDerivAt.comp_hasDerivWithinAt τ hd_mat
        have hdk_pi : HasDerivWithinAt (fun r ↦ μ r k) (derivWithin μ J τ k) J τ :=
          Qk.hasFDerivAt.comp_hasDerivWithinAt τ (hμ_diff τ hτ).hasDerivWithinAt
        rw [← hdk_pi.derivWithin (huJ τ hτ), hdk.derivWithin (huJ τ hτ)]
        simp [μ, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      obtain ⟨-, -, -, huniq⟩ := hinhom₀ s hs (μ s)
      simpa [μ, odeInhomSolution_apply, odeParticularTerm_def, Matrix.mulVec, dotProduct,
        Matrix.mul_apply] using congrFun (huniq μ hμ_diff rfl hμ_ode ht) i
    apply Units.ext
    rw [coe_odeTransitionMatrix, hmul_eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  exact (hcol hX₁ hX₁_d).trans (hcol hX₂ hX₂_d).symm

include hM hI hIn hγ hγM

/-- Under the standing submanifold and $C^1$-curve assumptions, `rollingCurve M I γ s x₀`
satisfies `(RTS1)` and `(RTS2)` on $I$ for $s \in I$ and $x_0 \in H_s$. -/
theorem isRollingCurve_rollingCurve {s : ℝ} (hs : s ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    IsRollingCurve M I γ (rollingCurve M I γ s x₀) := by
  classical
  have hex := exists_isRollingCurve hM hI hIn hγ hγM hs hx₀
  have hrc : rollingCurve M I γ s x₀ = Classical.choose hex := by
    unfold rollingCurve; simp only [hex, ↓reduceDIte]
  exact hrc ▸ (Classical.choose_spec hex).1

/-- For $s, t \in I$ and $x_0 \in H_s$, `rollingTangentMap M I γ t s x₀` belongs to $H_t$. -/
theorem rollingTangentMap_mem_affineTangentSpace {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    rollingTangentMap M I γ t s x₀ ∈ affineTangentSpace M γ t :=
  ((isRollingCurve_def M I γ _).mp
    (isRollingCurve_rollingCurve hM hI hIn hγ hγM hs hx₀)).2.1 t ht

/-- On any nondegenerate subinterval $J \subset I$, `rollingTangentMap M J γ` agrees with
`rollingTangentMap M I γ` for all $s, t \in J$ and $x_0 \in H_s$. -/
theorem rollingTangentMap_subinterval_eq {J : Set ℝ} (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    rollingTangentMap M J γ t s x₀ = rollingTangentMap M I γ t s x₀ :=
  eqOn_rollingCurve_of_isRollingCurve hJ hJn hs
    ((isRollingCurve_rollingCurve hM hI hIn hγ hγM (hJI hs) hx₀).mono_subinterval hJI hJ hJn)
    (rollingCurve_self M I γ s x₀) ht

/-- Groupoid composition law $\mathrm{RTS}(s, t) \circ \mathrm{RTS}(t, u) = \mathrm{RTS}(s, u)$
on $H_u$ for all $s, t, u \in I$. -/
theorem rollingTangentMap_comp {s t u : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ u) :
    rollingTangentMap M I γ s t (rollingTangentMap M I γ t u x₀) =
      rollingTangentMap M I γ s u x₀ :=
  eqOn_rollingCurve_of_isRollingCurve hI hIn ht
    (isRollingCurve_rollingCurve hM hI hIn hγ hγM hu hx₀) rfl hs

/-- Inverse cancellation $\mathrm{RTS}(s, t)(\mathrm{RTS}(t, s)(x_0)) = x_0$ for $s, t \in I$ and
$x_0 \in H_s$. -/
theorem rollingTangentMap_symm_apply {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    rollingTangentMap M I γ s t (rollingTangentMap M I γ t s x₀) = x₀ :=
  (rollingTangentMap_comp hM hI hIn hγ hγM hs ht hs hx₀).trans (rollingTangentMap_self M I γ s x₀)

/-- Isometric distance preservation
$\|\mathrm{RTS}(t, s)(x) - \mathrm{RTS}(t, s)(y)\| = \|x - y\|$
for $s, t \in I$ and $x, y \in H_s$. -/
theorem norm_rollingTangentMap_sub_eq {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {x y : EuclideanSpace ℝ (Fin ν)} (hx : x ∈ affineTangentSpace M γ s)
    (hy : y ∈ affineTangentSpace M γ s) :
    ‖rollingTangentMap M I γ t s x - rollingTangentMap M I γ t s y‖ = ‖x - y‖ := by
  simpa [rollingTangentMap_def] using
    norm_sub_eq_of_isRollingCurve hI hIn
      (isRollingCurve_rollingCurve hM hI hIn hγ hγM hs hx)
      (isRollingCurve_rollingCurve hM hI hIn hγ hγM hs hy) hs ht

/-- Polarization identity: $\mathrm{RTS}(t, s) : H_s \to H_t$ preserves inner products of
displacement vectors $\langle \mathrm{RTS}(t, s)(x) - \mathrm{RTS}(t, s)(z),
\mathrm{RTS}(t, s)(y) - \mathrm{RTS}(t, s)(z) \rangle = \langle x - z, y - z \rangle$ on $H_s$. -/
theorem inner_rollingTangentMap_sub_eq {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {x y z : EuclideanSpace ℝ (Fin ν)} (hx : x ∈ affineTangentSpace M γ s)
    (hy : y ∈ affineTangentSpace M γ s) (hz : z ∈ affineTangentSpace M γ s) :
    ⟪rollingTangentMap M I γ t s x - rollingTangentMap M I γ t s z,
      rollingTangentMap M I γ t s y - rollingTangentMap M I γ t s z⟫_ℝ = ⟪x - z, y - z⟫_ℝ := by
  let ex := rollingTangentMap M I γ t s x
  let ey := rollingTangentMap M I γ t s y
  let ez := rollingTangentMap M I γ t s z
  have hxz := norm_rollingTangentMap_sub_eq hM hI hIn hγ hγM hs ht hx hz
  have hyz := norm_rollingTangentMap_sub_eq hM hI hIn hγ hγM hs ht hy hz
  have hxy : ‖(ex - ez) - (ey - ez)‖ = ‖(x - z) - (y - z)‖ := by
    rw [show (ex - ez) - (ey - ez) = ex - ey by abel, show (x - z) - (y - z) = x - y by abel]
    exact norm_rollingTangentMap_sub_eq hM hI hIn hγ hγM hs ht hx hy
  have hp1 := norm_sub_sq_real (ex - ez) (ey - ez)
  have hp2 := norm_sub_sq_real (x - z) (y - z)
  rw [hxz, hyz, hxy] at hp1
  linarith

/-- For $s, t \in I$, `parallelTransportVec M I γ t s v` belongs to $T_{\gamma(t)} M$. -/
theorem parallelTransportVec_mem_tangentSubspace {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ t s v ∈ tangentSubspace M (γ t) :=
  sub_mem_tangentSubspace_of_mem_affineTangentSpace
    (rollingTangentMap_mem_affineTangentSpace hM hI hIn hγ hγM hs ht
      (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s) (tangentProj_mem M γ s v)))
    (rollingTangentMap_mem_affineTangentSpace hM hI hIn hγ hγM hs ht
      (self_mem_affineTangentSpace M γ s))

/-- Parallel transport preserves inner products on $T_{\gamma(s)} M$. -/
theorem inner_parallelTransportVec_eq {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {u v : EuclideanSpace ℝ (Fin ν)} (hu : u ∈ tangentSubspace M (γ s))
    (hv : v ∈ tangentSubspace M (γ s)) :
    ⟪parallelTransportVec M I γ t s u, parallelTransportVec M I γ t s v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [parallelTransportVec_of_mem hu, parallelTransportVec_of_mem hv]
  simpa using inner_rollingTangentMap_sub_eq hM hI hIn hγ hγM hs ht
    (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s) hu)
    (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s) hv)
    (self_mem_affineTangentSpace M γ s)

/-- Parallel transport preserves Euclidean norms on $T_{\gamma(s)} M$. -/
theorem norm_parallelTransportVec_eq {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {v : EuclideanSpace ℝ (Fin ν)} (hv : v ∈ tangentSubspace M (γ s)) :
    ‖parallelTransportVec M I γ t s v‖ = ‖v‖ := by
  rw [parallelTransportVec_of_mem hv]
  simpa using norm_rollingTangentMap_sub_eq hM hI hIn hγ hγM hs ht
    (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s) hv)
    (self_mem_affineTangentSpace M γ s)

private theorem parallelTransportVec_orthonormal_sum {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ∃ f : Fin n → EuclideanSpace ℝ (Fin ν),
      ∀ v : EuclideanSpace ℝ (Fin ν),
        parallelTransportVec M I γ t s v =
          ∑ i, ⟪f i, v⟫_ℝ • parallelTransportVec M I γ t s (f i) := by
  have hfin_s : Module.finrank ℝ (tangentSubspace M (γ s)) = n :=
    tangentSubspace_def M (γ s) ▸
      hM.finrank_submanifoldTangentSubspace (by norm_num : (1 : ℕ∞ω) ≤ 2) (hγM hs)
  have hfin_t : Module.finrank ℝ (tangentSubspace M (γ t)) = n :=
    tangentSubspace_def M (γ t) ▸
      hM.finrank_submanifoldTangentSubspace (by norm_num : (1 : ℕ∞ω) ≤ 2) (hγM ht)
  let fB : OrthonormalBasis (Fin n) ℝ (tangentSubspace M (γ s)) :=
    (stdOrthonormalBasis ℝ (tangentSubspace M (γ s))).reindex (finCongr hfin_s)
  let w : Fin n → tangentSubspace M (γ t) := fun i ↦
    ⟨parallelTransportVec M I γ t s (fB i),
      parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hs ht (fB i)⟩
  have hw_orth : Orthonormal ℝ w := orthonormal_iff_ite.mpr fun i j ↦ by
    change ⟪parallelTransportVec M I γ t s (fB i), parallelTransportVec M I γ t s (fB j)⟫_ℝ = _
    rw [inner_parallelTransportVec_eq hM hI hIn hγ hγM hs ht (fB i).2 (fB j).2]
    exact fB.inner_eq_ite i j
  have hw_span : Submodule.span ℝ (Set.range w) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_span_eq_card hw_orth.linearIndependent, finrank_top, hfin_t, Fintype.card_fin]
  refine ⟨fun i ↦ (fB i : EuclideanSpace ℝ (Fin ν)), fun v ↦ ?_⟩
  let u : tangentSubspace M (γ t) :=
    ⟨parallelTransportVec M I γ t s v,
      parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hs ht v⟩
  have hu_mem : u ∈ Submodule.span ℝ (Set.range w) := hw_span ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
  obtain ⟨c, hc⟩ := hu_mem
  have hc_eq : ∀ i : Fin n, c i = ⟪(fB i : EuclideanSpace ℝ (Fin ν)), v⟫_ℝ := fun i ↦ by
    have hi : ⟪w i, u⟫_ℝ = c i := by
      rw [← hc, inner_sum]; simp [inner_smul_right, orthonormal_iff_ite.mp hw_orth]
    rw [← hi]
    change ⟪parallelTransportVec M I γ t s (fB i), parallelTransportVec M I γ t s v⟫_ℝ = _
    rw [← parallelTransportVec_tangentProj M I γ t s v,
      inner_parallelTransportVec_eq hM hI hIn hγ hγM hs ht (fB i).2 (tangentProj_mem M γ s v),
      inner_tangentProj_right (fB i).2 v]
  have hval := congrArg (Subtype.val : tangentSubspace M (γ t) → EuclideanSpace ℝ (Fin ν)) hc.symm
  rw [Submodule.coe_sum] at hval
  refine hval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Submodule.coe_smul, hc_eq i]

/-- Additivity of `parallelTransportVec` in its vector argument. -/
theorem parallelTransportVec_add {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (u v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ t s (u + v) =
      parallelTransportVec M I γ t s u + parallelTransportVec M I γ t s v := by
  obtain ⟨f, hf⟩ := parallelTransportVec_orthonormal_sum hM hI hIn hγ hγM hs ht
  rw [hf (u + v), hf u, hf v, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_add_right, add_smul]

/-- Real scalar homogeneity of `parallelTransportVec` in its vector argument. -/
theorem parallelTransportVec_smul {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (c : ℝ) (v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ t s (c • v) = c • parallelTransportVec M I γ t s v := by
  obtain ⟨f, hf⟩ := parallelTransportVec_orthonormal_sum hM hI hIn hγ hγM hs ht
  rw [hf (c • v), hf v, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_smul]

/-- Subtraction equivariance of `parallelTransportVec` in its vector argument. -/
theorem parallelTransportVec_sub {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (u v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ t s (u - v) =
      parallelTransportVec M I γ t s u - parallelTransportVec M I γ t s v := by
  have hneg := parallelTransportVec_smul hM hI hIn hγ hγM hs ht (-1 : ℝ) v
  rw [neg_one_smul, neg_one_smul] at hneg
  rw [sub_eq_add_neg, parallelTransportVec_add hM hI hIn hγ hγM hs ht, hneg, sub_eq_add_neg]

/-- Parallel transport of $x - y$ ($x, y \in H_s$) equals
$\mathrm{RTS}(t, s)(x) - \mathrm{RTS}(t, s)(y)$. -/
theorem parallelTransportVec_sub_eq {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {x y : EuclideanSpace ℝ (Fin ν)} (hx : x ∈ affineTangentSpace M γ s)
    (hy : y ∈ affineTangentSpace M γ s) :
    parallelTransportVec M I γ t s (x - y) =
      rollingTangentMap M I γ t s x - rollingTangentMap M I γ t s y := by
  rw [show x - y = (x - γ s) - (y - γ s) by abel,
    parallelTransportVec_sub hM hI hIn hγ hγM hs ht,
    parallelTransportVec_of_mem (mem_affineTangentSpace_iff.mp hx),
    parallelTransportVec_of_mem (mem_affineTangentSpace_iff.mp hy)]
  simp only [add_sub_cancel]; abel

/-- Affine decomposition $\mathrm{RTS}(t, s)(x) = \mathrm{RTS}(t, s)(x_0) + \mathrm{PT}(t, s)(x -
x_0)$ for all $x, x_0 \in H_s$ and $s, t \in I$. -/
theorem rollingTangentMap_eq_add_parallelTransportVec {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {x x₀ : EuclideanSpace ℝ (Fin ν)} (hx : x ∈ affineTangentSpace M γ s)
    (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    rollingTangentMap M I γ t s x =
      rollingTangentMap M I γ t s x₀ + parallelTransportVec M I γ t s (x - x₀) := by
  rw [parallelTransportVec_sub_eq hM hI hIn hγ hγM hs ht hx hx₀, add_sub_cancel]

/-- Basepoint-independent difference formula $\mathrm{PT}(t, s)(v) = \mathrm{RTS}(t, s)(x_0 + v)
- \mathrm{RTS}(t, s)(x_0)$ for $x_0 \in H_s$ and $v \in T_{\gamma(s)} M$. -/
theorem parallelTransportVec_eq_rollingTangentMap_add_sub {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {x₀ v : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s)
    (hv : v ∈ tangentSubspace M (γ s)) :
    parallelTransportVec M I γ t s v =
      rollingTangentMap M I γ t s (x₀ + v) - rollingTangentMap M I γ t s x₀ := by
  simpa using parallelTransportVec_sub_eq hM hI hIn hγ hγM hs ht
    (add_mem_affineTangentSpace hx₀ hv) hx₀

/-- Groupoid composition law $\mathrm{PT}(s, t) \circ \mathrm{PT}(t, u) = \mathrm{PT}(s, u)$ for
all $s, t, u \in I$ and $v \in \mathbb{R}^\nu$. -/
theorem parallelTransportVec_comp {s t u : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I)
    (v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ s t (parallelTransportVec M I γ t u v) =
      parallelTransportVec M I γ s u v := by
  have hw :=
    add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ u) (tangentProj_mem M γ u v)
  have hx₀ := rollingTangentMap_mem_affineTangentSpace hM hI hIn hγ hγM hu ht
    (self_mem_affineTangentSpace M γ u)
  rw [parallelTransportVec_eq_rollingTangentMap_add_sub hM hI hIn hγ hγM ht hs hx₀
      (parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hu ht v),
    parallelTransportVec_def M I γ t u v, add_sub_cancel,
    rollingTangentMap_comp hM hI hIn hγ hγM hs ht hu hw,
    rollingTangentMap_comp hM hI hIn hγ hγM hs ht hu (self_mem_affineTangentSpace M γ u),
    ← parallelTransportVec_def]

/-- Inverse cancellation $\mathrm{PT}(s, t)(\mathrm{PT}(t, s)(v)) = v$ for $s, t \in I$ and
$v \in T_{\gamma(s)} M$. -/
theorem parallelTransportVec_symm_apply {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {v : EuclideanSpace ℝ (Fin ν)} (hv : v ∈ tangentSubspace M (γ s)) :
    parallelTransportVec M I γ s t (parallelTransportVec M I γ t s v) = v :=
  (parallelTransportVec_comp hM hI hIn hγ hγM hs ht hs v).trans
    (parallelTransportVec_self_of_mem hv)

/-- On any nondegenerate subinterval $J \subset I$, `parallelTransportVec M J γ` agrees with
`parallelTransportVec M I γ` for all $s, t \in J$ and $v \in \mathbb{R}^\nu$. -/
theorem parallelTransportVec_subinterval_eq {J : Set ℝ} (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (v : EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M J γ t s v = parallelTransportVec M I γ t s v := by
  rw [parallelTransportVec_def, parallelTransportVec_def,
    rollingTangentMap_subinterval_eq hM hI hIn hγ hγM hJI hJ hJn hs ht
      (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s) (tangentProj_mem M γ s v)),
    rollingTangentMap_subinterval_eq hM hI hIn hγ hγM hJI hJ hJn hs ht
      (self_mem_affineTangentSpace M γ s)]

/-- Parallel transport along $\gamma$ from $s \in I$ to $t \in I$ bundled as a canonical
linear isometric equivalence `tangentSubspace M (γ s) ≃ₗᵢ[ℝ] tangentSubspace M (γ t)`. -/
noncomputable def parallelTransportEquiv {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    tangentSubspace M (γ s) ≃ₗᵢ[ℝ] tangentSubspace M (γ t) where
  toFun v := ⟨parallelTransportVec M I γ t s v,
    parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hs ht v⟩
  invFun w := ⟨parallelTransportVec M I γ s t w,
    parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM ht hs w⟩
  map_add' u v := Subtype.ext (parallelTransportVec_add hM hI hIn hγ hγM hs ht u v)
  map_smul' c v := Subtype.ext (parallelTransportVec_smul hM hI hIn hγ hγM hs ht c v)
  left_inv v := Subtype.ext (parallelTransportVec_symm_apply hM hI hIn hγ hγM hs ht v.2)
  right_inv w := Subtype.ext (parallelTransportVec_symm_apply hM hI hIn hγ hγM ht hs w.2)
  norm_map' v := norm_parallelTransportVec_eq hM hI hIn hγ hγM hs ht v.2

/-- Ambient coercion of `parallelTransportEquiv` evaluates to `parallelTransportVec`. -/
@[simp]
theorem coe_parallelTransportEquiv_apply {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (v : tangentSubspace M (γ s)) :
    ((parallelTransportEquiv hM hI hIn hγ hγM hs ht v : tangentSubspace M (γ t)) :
      EuclideanSpace ℝ (Fin ν)) = parallelTransportVec M I γ t s v := by
  rfl

/-- Inverting `parallelTransportEquiv` swaps its source and target parameters. -/
@[simp]
theorem parallelTransportEquiv_symm {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (parallelTransportEquiv hM hI hIn hγ hγM hs ht).symm =
      parallelTransportEquiv hM hI hIn hγ hγM ht hs := by
  ext1 v; rfl

/-- At coinciding parameters $t = s$, `parallelTransportEquiv` is the identity equivalence. -/
@[simp]
theorem parallelTransportEquiv_self {s : ℝ} (hs : s ∈ I) :
    parallelTransportEquiv hM hI hIn hγ hγM hs hs =
      LinearIsometryEquiv.refl ℝ (tangentSubspace M (γ s)) := by
  ext1 v; apply Subtype.ext; exact parallelTransportVec_self_of_mem v.2

/-- Transitivity of `parallelTransportEquiv` across $u, t, s \in I$. -/
theorem parallelTransportEquiv_trans {u t s : ℝ} (hu : u ∈ I) (ht : t ∈ I) (hs : s ∈ I) :
    (parallelTransportEquiv hM hI hIn hγ hγM hu ht).trans
        (parallelTransportEquiv hM hI hIn hγ hγM ht hs) =
      parallelTransportEquiv hM hI hIn hγ hγM hu hs := by
  ext1 v; apply Subtype.ext; exact parallelTransportVec_comp hM hI hIn hγ hγM hs ht hu v

/-- The rolling tangent space map $\mathrm{RTS}(t, s) : H_s \to H_t$ bundled as a canonical
affine isometric equivalence `affineTangentSpace M γ s ≃ᵃⁱ[ℝ] affineTangentSpace M γ t` whose
linear part is parallel transport. -/
noncomputable def rollingTangentEquiv {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    affineTangentSpace M γ s ≃ᵃⁱ[ℝ] affineTangentSpace M γ t :=
  AffineIsometryEquiv.mk'
    (fun x ↦ ⟨rollingTangentMap M I γ t s x,
      rollingTangentMap_mem_affineTangentSpace hM hI hIn hγ hγM hs ht x.2⟩)
    ((directionEquivTangentSubspace M γ s).trans
      ((parallelTransportEquiv hM hI hIn hγ hγM hs ht).trans
        (directionEquivTangentSubspace M γ t).symm))
    ⟨γ s, self_mem_affineTangentSpace M γ s⟩
    (fun x ↦ Subtype.ext <| by
      change rollingTangentMap M I γ t s x =
        parallelTransportVec M I γ t s (x.1 - γ s) + rollingTangentMap M I γ t s (γ s)
      rw [add_comm]
      exact rollingTangentMap_eq_add_parallelTransportVec hM hI hIn hγ hγM hs ht x.2
        (self_mem_affineTangentSpace M γ s))

/-- Ambient coercion of `rollingTangentEquiv` evaluates to `rollingTangentMap`. -/
@[simp]
theorem coe_rollingTangentEquiv_apply {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (x : affineTangentSpace M γ s) :
    ((rollingTangentEquiv hM hI hIn hγ hγM hs ht x : affineTangentSpace M γ t) :
      EuclideanSpace ℝ (Fin ν)) = rollingTangentMap M I γ t s x := by
  rfl

/-- The underlying `linearIsometryEquiv` of `rollingTangentEquiv` coincides with
`parallelTransportEquiv` under `directionEquivTangentSubspace`. -/
theorem linearIsometryEquiv_rollingTangentEquiv {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (rollingTangentEquiv hM hI hIn hγ hγM hs ht).linearIsometryEquiv =
      (directionEquivTangentSubspace M γ s).trans
        ((parallelTransportEquiv hM hI hIn hγ hγM hs ht).trans
          (directionEquivTangentSubspace M γ t).symm) := by
  simp [rollingTangentEquiv]

/-- Ambient action of `(rollingTangentEquiv ...).linearIsometryEquiv` equals
`parallelTransportVec`. -/
@[simp]
theorem coe_linearIsometryEquiv_rollingTangentEquiv {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (v : (affineTangentSpace M γ s).direction) :
    (((rollingTangentEquiv hM hI hIn hγ hγM hs ht).linearIsometryEquiv v :
        (affineTangentSpace M γ t).direction) : EuclideanSpace ℝ (Fin ν)) =
      parallelTransportVec M I γ t s v := by
  rw [linearIsometryEquiv_rollingTangentEquiv]; simp

/-- Inverting `rollingTangentEquiv` swaps its source and target parameters. -/
@[simp]
theorem rollingTangentEquiv_symm {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (rollingTangentEquiv hM hI hIn hγ hγM hs ht).symm =
      rollingTangentEquiv hM hI hIn hγ hγM ht hs := by
  ext1 x; apply Subtype.ext
  have hfg : rollingTangentEquiv hM hI hIn hγ hγM hs ht
      (rollingTangentEquiv hM hI hIn hγ hγM ht hs x) = x :=
    Subtype.ext (rollingTangentMap_symm_apply hM hI hIn hγ hγM ht hs x.2)
  exact congrArg Subtype.val
    ((rollingTangentEquiv hM hI hIn hγ hγM hs ht).symm_apply_eq.mpr hfg.symm)

/-- At coinciding parameters $t = s$, `rollingTangentEquiv` is the identity affine isometry. -/
@[simp]
theorem rollingTangentEquiv_self {s : ℝ} (hs : s ∈ I) :
    rollingTangentEquiv hM hI hIn hγ hγM hs hs =
      AffineIsometryEquiv.refl ℝ (affineTangentSpace M γ s) := by
  ext1 x; apply Subtype.ext; simp

/-- Transitivity of `rollingTangentEquiv` across $u, t, s \in I$. -/
theorem rollingTangentEquiv_trans {u t s : ℝ} (hu : u ∈ I) (ht : t ∈ I) (hs : s ∈ I) :
    (rollingTangentEquiv hM hI hIn hγ hγM hu ht).trans
        (rollingTangentEquiv hM hI hIn hγ hγM ht hs) =
      rollingTangentEquiv hM hI hIn hγ hγM hu hs := by
  ext1 x; apply Subtype.ext; simpa using rollingTangentMap_comp hM hI hIn hγ hγM hs ht hu x.2

/-- Explicit coordinate formula for `rollingTangentMap` on any nondegenerate subinterval
$J \subset I$ carrying a $C^1$ moving frame $e$ and fundamental matrix $X$ solving
$X'(\tau) = B(\tau) X(\tau)$ on $J$. -/
theorem rollingTangentMap_frame_eq {J : Set ℝ} (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) {X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hX : ContDiffOn ℝ 1 (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J)
    (hXderiv : ∀ τ ∈ J, derivWithin (fun r ↦ (X r : Matrix (Fin n) (Fin n) ℝ)) J τ =
      rollingMatrix J e τ * (X τ : Matrix (Fin n) (Fin n) ℝ))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (lam : Fin n → ℝ) :
    rollingTangentMap M I γ t s (γ s + ∑ i, lam i • e i s) =
      γ t + ∑ i,
        (odeParticularTerm X (rollingVector J γ e) t s i +
          ∑ j, (odeTransitionMatrix X t s : Matrix (Fin n) (Fin n) ℝ) i j * lam j) • e i t := by
  obtain ⟨-, he_pt⟩ := (isMovingFrame_def M n J γ e).mp he
  have hB : ContDiffOn ℝ (0 : ℕ) (rollingMatrix J e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingMatrix hJ hJn he)
  have hb : ContDiffOn ℝ (0 : ℕ) (rollingVector J γ e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingVector hJ hJn (hγ.mono hJI) he)
  obtain ⟨X₀, hX₀_cd, -, hX₀_d, hinhom₀⟩ :=
    exists_fundamentalMatrix_and_unique_inhomogeneous hJ hJn hB hb
  have hX₀ : ContDiffOn ℝ 1 (fun τ ↦ (X₀ τ : Matrix (Fin n) (Fin n) ℝ)) J := by simpa using hX₀_cd
  obtain ⟨hsol_cd, hsol_s, hsol_ode, -⟩ := hinhom₀ s hs lam
  have hy_roll : IsRollingCurve M J γ
      (frameCurve γ e (odeInhomSolution X₀ (rollingVector J γ e) s lam)) :=
    (isRollingCurve_coord_iff hJ hJn ((hγ.mono hJI).differentiableOn one_ne_zero) he
      (hsol_cd.differentiableOn (by simp))).mpr hsol_ode
  have hx₀_mem : γ s + ∑ i, lam i • e i s ∈ affineTangentSpace M γ s := by
    rw [mem_affineTangentSpace_iff, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ((he_pt s hs).1 i)
  have hsub_eq := rollingTangentMap_subinterval_eq hM hI hIn hγ hγM hJI hJ hJn hs ht hx₀_mem
  have hys : frameCurve γ e (odeInhomSolution X₀ (rollingVector J γ e) s lam) s =
      γ s + ∑ i, lam i • e i s := by rw [frameCurve_apply, hsol_s]
  have hJ_eq := eqOn_rollingCurve_of_isRollingCurve hJ hJn hs hy_roll hys ht
  have hA_eq := odeTransitionMatrix_eq_of_fundamentalMatrix hJ hJn hB hX₀ hX₀_d hX hXderiv hs ht
  have ha_eq : odeParticularTerm X₀ (rollingVector J γ e) t s =
      odeParticularTerm X (rollingVector J γ e) t s := by
    rw [odeParticularTerm_def, odeParticularTerm_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [odeTransitionMatrix_eq_of_fundamentalMatrix hJ hJn hB hX₀ hX₀_d hX hXderiv
      (hJ.uIcc_subset hs ht hτ) ht]
  rw [← hsub_eq, hJ_eq, frameCurve_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [odeInhomSolution_apply, hA_eq, ha_eq]; congr 1; simp [Matrix.mulVec, dotProduct, add_comm]

/-- Explicit linear transition-matrix formula for `parallelTransportVec` on any nondegenerate
subinterval $J \subset I$ carrying a $C^1$ moving frame $e$ and fundamental matrix $X$ solving
$X'(\tau) = B(\tau) X(\tau)$ on $J$. -/
theorem parallelTransportVec_frame_eq {J : Set ℝ} (hJI : J ⊆ I)
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) {X : ℝ → Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hX : ContDiffOn ℝ 1 (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J)
    (hXderiv : ∀ τ ∈ J, derivWithin (fun r ↦ (X r : Matrix (Fin n) (Fin n) ℝ)) J τ =
      rollingMatrix J e τ * (X τ : Matrix (Fin n) (Fin n) ℝ))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (v : Fin n → ℝ) :
    parallelTransportVec M I γ t s (∑ i, v i • e i s) =
      ∑ i, (∑ j, (odeTransitionMatrix X t s : Matrix (Fin n) (Fin n) ℝ) i j * v j) • e i t := by
  obtain ⟨-, he_pt⟩ := (isMovingFrame_def M n J γ e).mp he
  have hv_mem : ∑ i, v i • e i s ∈ tangentSubspace M (γ s) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ((he_pt s hs).1 i)
  have h0 : rollingTangentMap M I γ t s (γ s) =
      γ t + ∑ i, odeParticularTerm X (rollingVector J γ e) t s i • e i t := by
    simpa using rollingTangentMap_frame_eq hM hI hIn hγ hγM hJI hJ hJn he hX hXderiv hs ht 0
  rw [parallelTransportVec_of_mem hv_mem,
    rollingTangentMap_frame_eq hM hI hIn hγ hγM hJI hJ hJn he hX hXderiv hs ht v, h0]
  simp only [add_smul, Finset.sum_add_distrib]; abel

/-- Every point $(\mathcal{T}_s \gamma)(t)$ ($s, t \in I$) of the trace curve lies in $H_s$. -/
theorem traceCurve_mem_affineTangentSpace {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    traceCurve M I γ s t ∈ affineTangentSpace M γ s :=
  rollingTangentMap_mem_affineTangentSpace hM hI hIn hγ hγM ht hs
    (self_mem_affineTangentSpace M γ t)

/-- Rolling $(\mathcal{T}_s \gamma)(t) \in H_s$ forward from $s$ to $t$ recovers $\gamma(t)$. -/
theorem rollingTangentMap_traceCurve {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    rollingTangentMap M I γ t s (traceCurve M I γ s t) = γ t :=
  rollingTangentMap_symm_apply hM hI hIn hγ hγM ht hs (self_mem_affineTangentSpace M γ t)

/-- Transporting the trace curve in $H_s$ via $\mathrm{RTS}(r, s)$ yields the trace curve in
$H_r$. -/
theorem rollingTangentMap_comp_traceCurve {r s t : ℝ} (hr : r ∈ I) (hs : s ∈ I) (ht : t ∈ I) :
    rollingTangentMap M I γ r s (traceCurve M I γ s t) = traceCurve M I γ r t :=
  rollingTangentMap_comp hM hI hIn hγ hγM hr hs ht (self_mem_affineTangentSpace M γ t)

/-- For fixed $s \in I$ and $v \in \mathbb{R}^\nu$, the parallel-transported trajectory
$t \mapsto \mathrm{PT}(t, s)(v)$ has vanishing covariant derivative along $\gamma$ on $I$. -/
theorem isCovariantParallelAlong_parallelTransportVec {s : ℝ} (hs : s ∈ I)
    (v : EuclideanSpace ℝ (Fin ν)) :
    IsCovariantParallelAlong M I γ (fun t ↦ parallelTransportVec M I γ t s v) := by
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  obtain ⟨hx₁_d, -, hx₁_o⟩ := (isRollingCurve_def M I γ _).mp
    (isRollingCurve_rollingCurve hM hI hIn hγ hγM hs
      (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s) (tangentProj_mem M γ s v)))
  obtain ⟨hx₂_d, -, hx₂_o⟩ := (isRollingCurve_def M I γ _).mp
    (isRollingCurve_rollingCurve hM hI hIn hγ hγM hs (self_mem_affineTangentSpace M γ s))
  rw [isCovariantParallelAlong_iff_derivWithin_orthogonal]
  refine ⟨hx₁_d.sub hx₂_d,
    fun t ht ↦ parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hs ht v,
    fun t ht w hw ↦ ?_⟩
  have hd : HasDerivWithinAt (fun τ ↦ parallelTransportVec M I γ τ s v)
      (derivWithin (rollingCurve M I γ s (γ s + tangentProj M γ s v)) I t -
        derivWithin (rollingCurve M I γ s (γ s)) I t) I t :=
    (hx₁_d t ht).hasDerivWithinAt.sub (hx₂_d t ht).hasDerivWithinAt
  rw [hd.derivWithin (huI t ht), inner_sub_left, hx₁_o t ht w hw, hx₂_o t ht w hw, sub_zero]

/-- Every value $(\mathcal{T}_s v)(t)$ ($s, t \in I$) of `traceField` lies in
$T_{\gamma(s)} M$. -/
theorem traceField_mem_tangentSubspace {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (v : ℝ → EuclideanSpace ℝ (Fin ν)) :
    traceField M I γ s v t ∈ tangentSubspace M (γ s) :=
  parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM ht hs (v t)

/-- Inner-product preservation for trace vector fields of tangent vectors at $t \in I$. -/
theorem inner_traceField {u v : ℝ → EuclideanSpace ℝ (Fin ν)} {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hu : u t ∈ tangentSubspace M (γ t)) (hv : v t ∈ tangentSubspace M (γ t)) :
    ⟪traceField M I γ s u t, traceField M I γ s v t⟫_ℝ = ⟪u t, v t⟫_ℝ :=
  inner_parallelTransportVec_eq hM hI hIn hγ hγM ht hs hu hv

/-- Norm preservation $\|(\mathcal{T}_s v)(t)\| = \|v(t)\|$ for $v(t) \in T_{\gamma(t)} M$. -/
theorem norm_traceField {v : ℝ → EuclideanSpace ℝ (Fin ν)} {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hv : v t ∈ tangentSubspace M (γ t)) :
    ‖traceField M I γ s v t‖ = ‖v t‖ :=
  norm_parallelTransportVec_eq hM hI hIn hγ hγM ht hs hv

/-- For $v(t) \in T_{\gamma(t)} M$, $(\mathcal{T}_s v)(t) = 0 \iff v(t) = 0$. -/
theorem traceField_eq_zero_iff {v : ℝ → EuclideanSpace ℝ (Fin ν)} {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hv : v t ∈ tangentSubspace M (γ t)) :
    traceField M I γ s v t = 0 ↔ v t = 0 := by
  rw [← norm_eq_zero, norm_traceField hM hI hIn hγ hγM hs ht hv, norm_eq_zero]

/-- Parallel transporting $(\mathcal{T}_s v)(t)$ forward from $s$ to $t$ recovers $v(t)$ whenever
$v(t) \in T_{\gamma(t)} M$. -/
theorem parallelTransportVec_traceField {v : ℝ → EuclideanSpace ℝ (Fin ν)} {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hv : v t ∈ tangentSubspace M (γ t)) :
    parallelTransportVec M I γ t s (traceField M I γ s v t) = v t :=
  parallelTransportVec_symm_apply hM hI hIn hγ hγM ht hs hv

/-- Pointwise additivity of `traceField`. -/
theorem traceField_add {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (u v : ℝ → EuclideanSpace ℝ (Fin ν)) :
    traceField M I γ s (fun τ ↦ u τ + v τ) t =
      traceField M I γ s u t + traceField M I γ s v t :=
  parallelTransportVec_add hM hI hIn hγ hγM ht hs (u t) (v t)

/-- Pointwise scalar homogeneity of `traceField`. -/
theorem traceField_smul {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (c : ℝ → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin ν)) :
    traceField M I γ s (fun τ ↦ c τ • v τ) t = c t • traceField M I γ s v t :=
  parallelTransportVec_smul hM hI hIn hγ hγM ht hs (c t) (v t)

end SubmanifoldProperties

end Papers.arxiv_2510_10247
