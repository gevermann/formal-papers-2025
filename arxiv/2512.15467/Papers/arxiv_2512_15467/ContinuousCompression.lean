module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.FiniteDimCompression
public import PaperLib.Analysis.InnerProductSpace.OperatorCompression.UnitaryDilation
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-!
# Continuous Infinite-Dimensional Operator Compressions and Gap Continuity

Continuous isometric compressions of bounded operator families on `[0, 1]` onto separable Hilbert
spaces, factoring through stationary diagonal compressions, bilateral-shift dilations, and unitary
diagonal dilations, with Grassmannian projection-gap continuity, for Vladimir Müller and Yuri
Tomilov, *On regularity of compressions and diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), under standard Lean axioms.

## Main declarations
- `stationary_diagonal_continuous_compression`, `stationary_diagonal_continuous_compression_sInf`
- `bilateralShift_continuous_compression`, `bilateralShift_continuous_compression_sSup`
- `unitary_diagonal_dilation_piLpFinThree`, `unitary_diagonal_dilation`
- `continuous_compression`, `continuous_compression_sSup`
- `rangeSubspace`, `rangeSubspace_def`, `isClosed_rangeSubspace_of_isometry`,
  `completeSpace_rangeSubspace_of_isometry`, `hasOrthogonalProjection_rangeSubspace_of_isometry`,
  `rangeUnitary`, `subtypeL_comp_rangeUnitary`, `rangeProj`, `rangeProj_def`, `rangeProj_apply`,
  `rangeProj_eq_starProjection`, `rangeProj_eq_subtypeL_comp_orthogonalProjectionOnto`,
  `rangeUnitary_conj_subspace_compression`, `isUnitarilyEquiv_subspace_compression`,
  `norm_rangeProj_sub_eq_projectionGap`, `projectionGap_rangeSubspace_le`,
  `modulusOfContinuity_rangeProj_le`, `hasModulusOfContinuity_rangeProj`,
  `continuous_compression_subspace_gap`
- `continuous_compression_quadCycleL2_witness`

## Source correspondence
- `continuous_parameter22.tex`: Section 1 (`\label{T9_intro}`,
  `\eqref{t9eq}`, `\eqref{compress}`, `lines 319–330`) and Section 4 (`\label{P6}`,
  `lines 982–1141`; `\label{P8}`, `lines 1155–1241`; `\label{P7}`, `lines 1260–1288`;
  `lines 1299–1341`; `\label{continu}`, `lines 1343–1361`).
-/

@[expose] public section
open scoped InnerProductSpace ComplexConjugate Topology ENNReal
namespace Papers.arxiv_2512_15467

section PrivateHelpers
open ContinuousLinearMap Metric
private noncomputable abbrev L2Nat := lp (fun _ : ℕ ↦ ℂ) 2
private abbrev Euc (m : ℕ) := EuclideanSpace ℂ (Fin m)
private noncomputable abbrev Icc01 := Set.Icc (0 : ℝ) 1
private noncomputable abbrev proj01 := Set.projIcc (0 : ℝ) 1 zero_le_one
private noncomputable abbrev c01 {E : Type*} [TopologicalSpace E] (x : E) : C(Icc01, E) :=
  ContinuousMap.const Icc01 x
private noncomputable abbrev CS {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (W : C(Icc01, E →L[ℂ] H)) := closedSpanOpRange W
private noncomputable def clmFD {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) :
    E →L[ℂ] F := ⟨f, f.continuous_of_finiteDimensional⟩
private noncomputable def projInit (m : ℕ) : Euc (m + 1) →L[ℂ] Euc m :=
  clmFD ⟨⟨fun x ↦ WithLp.toLp 2 fun i ↦ x i.castSucc, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private noncomputable def projLast (m : ℕ) : Euc (m + 1) →L[ℂ] Euc 1 :=
  clmFD ⟨⟨fun x ↦ WithLp.toLp 2 fun _ ↦ x (Fin.last m), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private lemma normSqSplit (m : ℕ) (x : Euc (m + 1)) :
    ‖projInit m x‖ ^ 2 + ‖projLast m x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]; rw [Fin.sum_univ_one, Fin.sum_univ_castSucc]; rfl
private noncomputable def inclInit (m : ℕ) (x : Euc m) : Euc (m + 1) :=
  WithLp.toLp 2 fun i ↦ if h : i.1 < m then x ⟨i.1, h⟩ else 0
private lemma inclSingle (m : ℕ) (i : Fin m) (c : ℂ) :
    inclInit m (EuclideanSpace.single i c) = EuclideanSpace.single i.castSucc c := by
  ext j; change (if h : j.1 < m then Pi.single (M := fun _ : Fin m ↦ ℂ) i c ⟨j.1, h⟩ else 0) =
    Pi.single (M := fun _ : Fin (m + 1) ↦ ℂ) i.castSucc c j
  simp only [Pi.single_apply, Fin.ext_iff, Fin.val_castSucc]; split_ifs <;> first | rfl | omega
private noncomputable def diagFin (d : ℕ → ℂ) (m : ℕ) : Euc m →L[ℂ] Euc m :=
  clmFD ⟨⟨fun x ↦ WithLp.toLp 2 fun i ↦ d i.1 * x i, fun _ _ ↦ by ext i; exact mul_add _ _ _⟩,
    fun c x ↦ by ext i; change d i.1 * (c * x i) = c * (d i.1 * x i); ring⟩
private lemma normDiagLe (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) (m : ℕ) :
    ‖diagFin d m‖ ≤ C := (diagFin d m).opNorm_le_bound hC fun x ↦
  (abs_le_of_sq_le_sq' (by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; change ‖d i.1 * x i‖ ^ 2 ≤ C ^ 2 * ‖x i‖ ^ 2
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (d i.1)]) (hd i.1))
      (sq_nonneg _)) (mul_nonneg hC (norm_nonneg x))).2
private lemma normSmul1Le (c : ℂ) : ‖(c • 1 : Euc 1 →L[ℂ] Euc 1)‖ ≤ ‖c‖ :=
  (norm_smul c (1 : Euc 1 →L[ℂ] Euc 1)).trans_le (mul_le_of_le_one_right (norm_nonneg c)
    ((1 : Euc 1 →L[ℂ] Euc 1).opNorm_le_bound zero_le_one (by simp)))
private lemma sqrtHalfPow (n : ℕ) : Real.sqrt ((1 / 2 : ℝ) ^ n) = (1 / Real.sqrt 2) ^ n :=
  (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr <| by
    conv_rhs => rw [← pow_mul, mul_comm n 2, pow_mul, div_pow, one_pow, Real.sq_sqrt zero_le_two]
private lemma halfErrLe {θ : ℝ} (hθ : 0 < θ) (n k : ℕ) :
    (θ / 2 ^ (n + 1)) * (2 - (1 / 2 : ℝ) ^ k) ≤ θ / 2 ^ n :=
  (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans_eq
    (by rw [pow_succ 2 n]; field_simp)
private noncomputable def truncFin (m : ℕ) (f : L2Nat) : Euc m := WithLp.toLp 2 fun i ↦ f i.1
private noncomputable def embedFin (m : ℕ) (x : Euc m) : L2Nat := ∑ i : Fin m, lp.single 2 i.1 (x i)
private lemma normTruncLe (m : ℕ) (f : L2Nat) : ‖truncFin m f‖ ≤ ‖f‖ := by
  have hs := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) f
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg f)).2; rw [EuclideanSpace.norm_sq_eq]
  exact (Fin.sum_univ_eq_sum_range (fun n ↦ ‖f n‖ ^ 2) m).trans_le (by simpa using
    (hs.summable.sum_le_tsum (Finset.range m) fun _ _ ↦ by positivity).trans_eq hs.tsum_eq)
private lemma tendstoEmbed (f : L2Nat) :
    Filter.Tendsto (fun k ↦ embedFin (k + 1) (truncFin (k + 1) f)) Filter.atTop (nhds f) := by
  rw [show (fun k ↦ embedFin (k + 1) (truncFin (k + 1) f)) = fun k ↦ ∑ i ∈ Finset.range (k + 1),
    lp.single 2 i (f i) from funext fun k ↦ Fin.sum_univ_eq_sum_range (fun i ↦ lp.single 2 i _) _]
  exact ((lp.hasSum_single (by norm_num) f).tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private noncomputable abbrev lipA (A : C(Icc01, H →L[ℂ] H)) (θ : ℝ) (n : ℕ) : ℝ :=
  t5LipSeq θ A.modulusOfContinuity (fun _ ↦ 0) n
private lemma notFinDim (A : C(Icc01, H →L[ℂ] H))
    (hA : ∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange) : ¬ FiniteDimensional ℂ H :=
  fun _ ↦ by
    have h := hA ⟨0, le_rfl, zero_le_one⟩
    rwa [(A _).essentialNumericalRange_eq_empty_of_finiteDimensional, interior_empty] at h
private noncomputable def orthSum (m : ℕ) (W : Euc m →L[ℂ] H) (R : Euc 1 →L[ℂ] H) :
    Euc (m + 1) →L[ℂ] H := W ∘L projInit m + R ∘L projLast m
private lemma orthIncl (m : ℕ) (W : Euc m →L[ℂ] H) (R : Euc 1 →L[ℂ] H) (x : Euc m) :
    orthSum m W R (inclInit m x) = W x := by
  have hp : projInit m (inclInit m x) = x := by
    ext i; change (if h : (i.castSucc).1 < m then x ⟨_, h⟩ else 0) = x i; simp [i.2]
  have hq : projLast m (inclInit m x) = 0 := by
    ext i; fin_cases i; change (if h : (Fin.last m).1 < m then x ⟨_, h⟩ else 0) = 0; simp
  change W (projInit m (inclInit m x)) + R (projLast m (inclInit m x)) = W x; simp [hp, hq]
private lemma normSqOrth (m : ℕ) (T₁ : Euc m →L[ℂ] H) (T₂ : Euc 1 →L[ℂ] H)
    (horth : ∀ u v, ⟪T₁ u, T₂ v⟫_ℂ = 0) (x : Euc (m + 1)) :
    ‖orthSum m T₁ T₂ x‖ ^ 2 = ‖T₁ (projInit m x)‖ ^ 2 + ‖T₂ (projLast m x)‖ ^ 2 := by
  change ‖T₁ (projInit m x) + T₂ (projLast m x)‖ ^ 2 = _
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth _ _), ← sq, ← sq]
private lemma isoOrth (m : ℕ) {W : Euc m →L[ℂ] H} {R : Euc 1 →L[ℂ] H} (hW : Isometry W)
    (hR : Isometry R) (horth : ∀ u v, ⟪W u, R v⟫_ℂ = 0) : Isometry (orthSum m W R) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    have h := normSqOrth m W R horth x
    rw [hW.norm_map_of_map_zero (map_zero W), hR.norm_map_of_map_zero (map_zero R),
      normSqSplit] at h; nlinarith [norm_nonneg (orthSum m W R x), norm_nonneg x]
private lemma normOrthLe (m : ℕ) {T₁ : Euc m →L[ℂ] H} {T₂ : Euc 1 →L[ℂ] H} {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ‖T₁‖ ≤ C) (h₂ : ‖T₂‖ ≤ C) (horth : ∀ u v, ⟪T₁ u, T₂ v⟫_ℂ = 0) :
    ‖orthSum m T₁ T₂‖ ≤ C := (orthSum m T₁ T₂).opNorm_le_bound hC fun x ↦
  (abs_le_of_sq_le_sq' (by
    have b1 := (T₁.le_opNorm (projInit m x)).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    have b2 := (T₂.le_opNorm (projLast m x)).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    rw [normSqOrth m T₁ T₂ horth x, mul_pow, ← normSqSplit m x, mul_add]
    exact add_le_add ((sq_le_sq' (le_trans (neg_nonpos.mpr (mul_nonneg hC (norm_nonneg _)))
        (norm_nonneg _)) b1).trans_eq (mul_pow C _ 2)) ((sq_le_sq' (le_trans (neg_nonpos.mpr
        (mul_nonneg hC (norm_nonneg _))) (norm_nonneg _)) b2).trans_eq (mul_pow C _ 2)))
    (mul_nonneg hC (norm_nonneg x))).2
private lemma innerOpLe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) {e : ℝ} (he : ‖T‖ ≤ e) (x y : E) : ‖⟪y, T x⟫_ℂ‖ ≤ e * (‖x‖ * ‖y‖) :=
  (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((T.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))
private lemma normLeEmbed (T : L2Nat →L[ℂ] H) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ m f, ‖T (embedFin (m + n + 1) (truncFin (m + n + 1) f))‖ ≤ r * ‖f‖) : ‖T‖ ≤ r :=
  T.opNorm_le_bound hr fun f ↦ le_of_tendsto (((continuous_norm.comp T.continuous).tendsto f).comp
    ((tendstoEmbed f).comp (Filter.tendsto_add_atTop_nat n))) (Filter.Eventually.of_forall (h · f))
section
variable [CompleteSpace H]
private lemma posMarginWE (A : C(Icc01, H →L[ℂ] H))
    (hA : ∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange) {r : ℝ}
    (hr : ∀ t, r < infDist (0 : ℂ) (frontier (A t).essentialNumericalRange)) :
    ∃ θ > 0, ∀ t, closedBall (0 : ℂ) (r + 2 * θ) ⊆ (A t).essentialNumericalRange := by
  let f t := infDist (0 : ℂ) (frontier (A t).essentialNumericalRange)
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_infDist_frontier_essentialNumericalRange (notFinDim A hA) A.continuous
      continuous_const hA).continuousOn
  have hgap : r < f t₀ := hr t₀; refine ⟨(f t₀ - r) / 3, by linarith, fun t ↦ ?_⟩
  refine (closedBall_subset_ball (by linarith [show f t₀ ≤ f t from ht₀ (Set.mem_univ t)])).trans
    (Convex.ball_subset_of_le_infDist_frontier (A t).isCompact_essentialNumericalRange (hA t)
      le_rfl)
private lemma nearOrthUnit (A : C(Icc01, H →L[ℂ] H)) (Z : Submodule ℂ H) [FiniteDimensional ℂ Z]
    {η : ℝ} (hη : 0 < η) : ∃ M : Submodule ℂ H, M ≤ Zᗮ ∧ IsClosed (M : Set H) ∧
      FiniteDimensional ℂ (H ⧸ M) ∧ (∀ t, ∀ {z : H}, z ∈ Z → ‖z‖ ≤ 1 → ∀ {m : H}, m ∈ M →
        ‖m‖ ≤ 1 → ‖⟪m, A t z⟫_ℂ‖ ≤ η ∧ ‖⟪z, A t m⟫_ℂ‖ ≤ η) := by
  have := FiniteDimensional.proper_rclike ℂ Z
  have := finiteDimensional_quotient_orthogonal_subspace Z
  let S : Set (Icc01 × Z) := Set.univ ×ˢ closedBall (0 : Z) 1
  let Φ (F : C(Icc01, H →L[ℂ] H)) (p : Icc01 × Z) : H := F p.1 p.2.1
  have hΦ F : Continuous (Φ F) :=
    (F.continuous.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  have hS : IsCompact S := isCompact_univ.prod (isCompact_closedBall (0 : Z) 1)
  obtain ⟨M, hMZ, hM_cl, hM_codim, hM_near⟩ := comp_near_orthogonal ((hS.image (hΦ A)).union
    (hS.image (hΦ ⟨_, adjoint.continuous.comp A.continuous⟩))) (M := Zᗮ) Z.isClosed_orthogonal hη
  have hle {k : H} (hk : k ∈ Φ A '' S ∪ Φ ⟨_, adjoint.continuous.comp A.continuous⟩ '' S)
      {m : H} (hm : m ∈ M) (hm1 : ‖m‖ ≤ 1) : ‖⟪k, m⟫_ℂ‖ ≤ η := by
    rcases eq_or_ne m 0 with rfl | hm0; · simp [hη.le]
    have hmp : 0 < ‖m‖ := norm_pos_iff.mpr hm0; let m₀ : H := ((‖m‖⁻¹ : ℝ) : ℂ) • m
    have hu := hM_near m₀ (M.smul_mem _ hm) (by simp [m₀, norm_smul, inv_mul_cancel₀ hmp.ne']) k hk
    rw [show m = (‖m‖ : ℂ) • m₀ by simp [m₀, smul_smul, mul_inv_cancel₀ hmp.ne'],
      inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmp.le]
    exact (mul_le_mul hm1 hu (norm_nonneg _) zero_le_one).trans_eq (one_mul η)
  refine ⟨M, hMZ, hM_cl, hM_codim, fun t {z} hz hz1 {m} hm hm1 ↦ ?_⟩
  have hzS : (⟨t, ⟨z, hz⟩⟩ : Icc01 × Z) ∈ S := ⟨trivial, by simpa [mem_closedBall] using hz1⟩
  exact ⟨by rw [← inner_conj_symm, RCLike.norm_conj]; exact hle (Or.inl ⟨_, hzS, rfl⟩) hm hm1,
    by rw [← adjoint_inner_left]; exact hle (Or.inr ⟨_, hzS, rfl⟩) hm hm1⟩
private lemma oneDimSeq (A : C(Icc01, H →L[ℂ] H)) (c : ℂ) {θ : ℝ} (hθ : 0 < θ) (hW : ∀ t,
    closedBall (0 : ℂ) (‖(c • 1 : Euc 1 →L[ℂ] Euc 1)‖ + θ) ⊆ (A t).essentialNumericalRange)
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ R : ℕ → C(Icc01, Euc 1 →L[ℂ] H), (∀ n t, Isometry (R n t)) ∧ (∀ n, HasLipBoundOn
      (fun s ↦ R n (proj01 s)) Icc01 (lipA A θ n)) ∧ (∀ n, CS (R n) ≤ M ∧
      FiniteDimensional ℂ (CS (R n))) ∧ (∀ n t, ‖(A t).compression (R n t) - c • 1‖ ≤
      θ / 2 ^ (n + 1)) ∧ (∀ n t, ‖R (n + 1) t - R n t‖ ≤ (1 / Real.sqrt 2) ^ n) := by
  let D_c := c01 (c • 1 : Euc 1 →L[ℂ] Euc 1)
  have hδA := hasModulusOfContinuity_modulusOfContinuity A
  have hδD : HasModulusOfContinuity D_c (fun _ ↦ 0) :=
    ⟨isModulusOfContinuity_zero, fun _ _ ↦ by simp [D_c]⟩
  let IsSt n (W : C(Icc01, Euc 1 →L[ℂ] H)) : Prop := (∀ t, Isometry (W t)) ∧
    HasLipBoundOn (fun s ↦ W (proj01 s)) Icc01 (lipA A θ n) ∧ (CS W ≤ M ∧ FiniteDimensional ℂ
      (CS W)) ∧ (∀ t, ‖(A t).compression (W t) - D_c t‖ ≤ θ / 2 ^ (n + 1)) ∧
    HasModulusOfContinuity (fun t ↦ (A t).compression (W t))
      (t5CompModSeq θ A.modulusOfContinuity (fun _ ↦ 0) n)
  have hA_we t := closedBall_subset_essentialNumericalRange_imp (by positivity) (hW t)
  have hbase : ∃ W₀, IsSt 0 W₀ := by
    obtain ⟨W₀, h1, h2, h3, h4, h5⟩ := approx_finiteDim_compression_lip_of_modulus A
      (fun t ↦ (hA_we t).1) D_c (fun t ↦ by simpa [D_c] using (lt_add_of_pos_right
        ‖(c • 1 : Euc 1 →L[ℂ] Euc 1)‖ hθ).trans_le (hA_we t).2) (half_pos hθ) M hM hδA hδD
    exact ⟨W₀, h1, h2, h3, fun t ↦ by simpa using h4 t, h5⟩
  have hstep n (p : { W // IsSt n W }) : ∃ W', IsSt (n + 1) W' ∧
      ∀ t, ‖W' t - p.1 t‖ ≤ (1 / Real.sqrt 2) ^ n := by
    obtain ⟨W', h1, h2, h3, h4, h5, h6⟩ := approx_finiteDim_compression_refine_of_modulus A D_c hW
      (by positivity) (div_lt_self hθ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2)
      (Nat.succ_ne_zero n))) M hM p.1 p.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 hδA hδD
      (by positivity : 0 < θ / 2 ^ (n + 2))
    rw [show 2 * (θ / 2 ^ (n + 1)) / θ = (1 / 2 : ℝ) ^ n by
      rw [pow_succ', one_div_pow]; field_simp [hθ.ne'], sqrtHalfPow] at h5
    exact ⟨W', ⟨h1, h2, h3, h4, h6⟩, h5⟩
  let st : ∀ n : ℕ, { W // IsSt n W } := Nat.rec ⟨_, Classical.choose_spec hbase⟩ fun k p ↦
    ⟨_, (Classical.choose_spec (hstep k p)).1⟩
  exact ⟨fun n ↦ (st n).1, fun n ↦ (st n).2.1, fun n ↦ (st n).2.2.1, fun n ↦ (st n).2.2.2.1,
    fun n ↦ (st n).2.2.2.2.1, fun n t ↦ (Classical.choose_spec (hstep n _)).2 t⟩
private structure P6RowStage (A : C(Icc01, H →L[ℂ] H)) (d : ℕ → ℂ) (θ : ℝ) (k : ℕ) where
  V : Fin (k + 1) → C(Icc01, Euc (k + 1) →L[ℂ] H)
  lip : Fin (k + 1) → ℝ
  hiso : ∀ j t, Isometry (V j t)
  hfin : ∀ j, FiniteDimensional ℂ (CS (V j))
  herr : ∀ j t,
    ‖(A t).compression (V j t) - diagFin d (k + 1)‖ ≤ (θ / 2 ^ (j.1 + 1)) * (2 - (1 / 2 : ℝ) ^ k)
  hstep : ∀ (j : ℕ) (hj : j + 1 ≤ k) t,
    ‖V ⟨j + 1, by omega⟩ t - V ⟨j, by omega⟩ t‖ ≤ (1 / Real.sqrt 2) ^ j
  hlip_ge : ∀ j, lipA A θ j.1 ≤ lip j
  hlip : ∀ j, HasLipBoundOn (fun s ↦ V j (proj01 s)) Icc01 (lip j)
private lemma rowBase (A : C(Icc01, H →L[ℂ] H)) (d : ℕ → ℂ) {C : ℝ} (hd : ∀ n, ‖d n‖ ≤ C)
    {θ : ℝ} (hθ : 0 < θ) (hW : ∀ t, closedBall (0 : ℂ) (C + 2 * θ) ⊆ (A t).essentialNumericalRange)
    : Nonempty (P6RowStage A d θ 0) := by
  have hW1 t : closedBall (0 : ℂ) (‖(d 0 • 1 : Euc 1 →L[ℂ] Euc 1)‖ + θ) ⊆
      (A t).essentialNumericalRange :=
    (closedBall_subset_closedBall (by linarith [(normSmul1Le (d 0)).trans (hd 0)])).trans (hW t)
  obtain ⟨R, hR_iso, hR_lip, hR_span, hR_err, -⟩ := oneDimSeq A (d 0) hθ hW1 ⊤ isClosed_univ
  have hD_eq : diagFin d 1 = d 0 • 1 := by ext x i; fin_cases i; simp [diagFin, clmFD]
  refine ⟨⟨fun _ ↦ R 0, fun _ ↦ lipA A θ 0, fun _ ↦ hR_iso 0, fun _ ↦ (hR_span 0).2, fun j t ↦ ?_,
    fun _ hj _ ↦ by omega, fun j ↦ by fin_cases j; exact le_rfl,
    fun j ↦ by fin_cases j; exact hR_lip 0⟩⟩
  fin_cases j; rw [hD_eq]; exact (hR_err 0 t).trans_eq (by norm_num)
private lemma rowStep (A : C(Icc01, H →L[ℂ] H)) (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ n, ‖d n‖ ≤ C) {θ : ℝ} (hθ : 0 < θ) (hW : ∀ t, closedBall (0 : ℂ) (C + 2 * θ) ⊆
      (A t).essentialNumericalRange) {k : ℕ} (prev : P6RowStage A d θ k) :
    ∃ nxt : P6RowStage A d θ (k + 1), (∀ (j : Fin (k + 1)) t x, nxt.V j.castSucc t
      (inclInit (k + 1) x) = prev.V j t x) ∧ (∀ j : Fin (k + 1), nxt.lip j.castSucc = prev.lip j)
    := by
  let rowSpan (n : ℕ) : Submodule ℂ H := if hn : n < k + 1 then CS (prev.V ⟨n, hn⟩) else ⊥
  have hF_fin n : FiniteDimensional ℂ (rowSpan n) := by
    by_cases hn : n < k + 1
    · have := prev.hfin ⟨n, hn⟩
      exact Module.Finite.equiv (LinearEquiv.ofEq (rowSpan n) _ (dite_eq_left hn)).symm
    · exact Module.Finite.equiv (LinearEquiv.ofEq (rowSpan n) _ (dite_eq_right hn)).symm
  let Z_all := finPrefixSup rowSpan k; have := finiteDimensional_finPrefixSup rowSpan hF_fin k
  have hV_le_Z (j : Fin (k + 1)) : CS (prev.V j) ≤ Z_all := by
    have h := le_finPrefixSup rowSpan (Nat.lt_succ_iff.mp j.2)
    dsimp only [rowSpan] at h; rw [dite_eq_left j.2] at h; exact h
  let η' : ℝ := θ / 2 ^ (2 * k + 3)
  obtain ⟨M, hMZ, hM_cl, hM_codim, hZM⟩ := nearOrthUnit A Z_all (by positivity : 0 < η')
  have hW1 t : closedBall (0 : ℂ) (‖(d (k + 1) • 1 : Euc 1 →L[ℂ] Euc 1)‖ + θ) ⊆
      (A t).essentialNumericalRange := (closedBall_subset_closedBall
    (by linarith [(normSmul1Le (d (k + 1))).trans (hd (k + 1))])).trans (hW t)
  obtain ⟨R, hR_iso, hR_lip, hR_span, hR_err, hR_step⟩ := oneDimSeq A (d (k + 1)) hθ hW1 M hM_cl
  have horth (j₁ : Fin (k + 1)) (n₂ : ℕ) t₁ t₂ u v : ⟪prev.V j₁ t₁ u, R n₂ t₂ v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal Z_all _).mp (hMZ ((hR_span n₂).1 (apply_mem_closedSpanOpRange _ t₂
      v))) _ (hV_le_Z j₁ (apply_mem_closedSpanOpRange _ t₁ u))
  let W_ext j : C(Icc01, Euc (k + 2) →L[ℂ] H) := ⟨fun t ↦ orthSum (k + 1) (prev.V j t)
    (R j.1 t), ((prev.V j).continuous.clm_comp continuous_const).add
      ((R j.1).continuous.clm_comp continuous_const)⟩
  have hW_iso j t : Isometry (W_ext j t) :=
    isoOrth (k + 1) (prev.hiso j t) (hR_iso j.1 t) (horth j j.1 t t)
  have hW_fin j : FiniteDimensional ℂ (CS (W_ext j)) := by
    let G := CS (prev.V j) ⊔ CS (R j.1); have := prev.hfin j; have := (hR_span j.1).2
    exact finiteDimensional_closedSpanOpRange_of_le (W_ext j) ((closedSpanOpRange_le_iff _
      G.isClosed_of_finiteDimensional).mpr fun t _ ↦ G.add_mem (Submodule.mem_sup_left
        (apply_mem_closedSpanOpRange _ t _)) (Submodule.mem_sup_right
        (apply_mem_closedSpanOpRange _ t _)))
  have hW_lip j : HasLipBoundOn (fun s ↦ W_ext j (proj01 s)) Icc01 (prev.lip j) :=
    ⟨(prev.hlip j).nonneg, fun s hs t ht ↦ by
      rw [show W_ext j (proj01 t) - W_ext j (proj01 s) = orthSum (k + 1) (prev.V j (proj01 t) -
        prev.V j (proj01 s)) (R j.1 (proj01 t) - R j.1 (proj01 s)) by
        ext x; simp [W_ext, orthSum]; abel]
      refine normOrthLe (k + 1) (mul_nonneg (prev.hlip j).nonneg (abs_nonneg _))
        ((prev.hlip j).norm_sub_le hs ht) (((hR_lip j.1).norm_sub_le hs ht).trans
          (mul_le_mul_of_nonneg_right (prev.hlip_ge j) (abs_nonneg _)))
        fun u v ↦ by simp only [sub_apply, inner_sub_left, inner_sub_right, horth, sub_zero]⟩
  have hW_err j t : ‖(A t).compression (W_ext j t) - diagFin d (k + 2)‖ ≤
      (θ / 2 ^ (j.1 + 1)) * (2 - (1 / 2 : ℝ) ^ (k + 1)) := by
    have h12 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h12' : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    let e_V := (θ / 2 ^ (j.1 + 1)) * (2 - (1 / 2 : ℝ) ^ k)
    have heV_nn : 0 ≤ e_V := mul_nonneg (by positivity) (by linarith)
    refine opNorm_le_of_unit_inner_le _ (mul_nonneg (by positivity) (by linarith))
      fun x y hx hy ↦ ?_
    let x₁ := projInit (k + 1) x; let x₂ := projLast (k + 1) x
    let y₁ := projInit (k + 1) y; let y₂ := projLast (k + 1) y
    have hx_sq : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1 := by simpa [hx] using normSqSplit (k + 1) x
    have hy_sq : ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 = 1 := by simpa [hy] using normSqSplit (k + 1) y
    let z₁ := ⟪y₁, ((A t).compression (prev.V j t) - diagFin d (k + 1)) x₁⟫_ℂ
    let z₂ := ⟪y₂, ((A t).compression (R j.1 t) - d (k + 1) • 1) x₂⟫_ℂ
    let z₃ := ⟪prev.V j t y₁, A t (R j.1 t x₂)⟫_ℂ; let z₄ := ⟪R j.1 t y₂, A t (prev.V j t x₁)⟫_ℂ
    have hexp :
        ⟪y, ((A t).compression (W_ext j t) - diagFin d (k + 2)) x⟫_ℂ = z₁ + z₂ + z₃ + z₄ := by
      have hid :
          ⟪y, diagFin d (k + 2) x⟫_ℂ = ⟪y₁, diagFin d (k + 1) x₁⟫_ℂ + ⟪y₂, d (k + 1) • x₂⟫_ℂ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
          Fin.sum_univ_castSucc, Fin.sum_univ_one]; rfl
      rw [sub_apply, inner_sub_right, (A t).inner_compression_apply, hid]
      change ⟪prev.V j t y₁ + R j.1 t y₂, A t (prev.V j t x₁ + R j.1 t x₂)⟫_ℂ - _ = _
      simp only [z₁, z₂, z₃, z₄, map_add, inner_add_left, inner_add_right, sub_apply,
        inner_sub_right, (A t).inner_compression_apply, smul_apply, one_apply_eq_self]; ring
    have hunit {m} {W : Euc m →L[ℂ] H} (hW : Isometry W) {u : Euc m} (hu : ‖u‖ ^ 2 ≤ 1) :
        ‖W u‖ ≤ 1 := by
      rw [hW.norm_map_of_map_zero (map_zero _)]; nlinarith [norm_nonneg u]
    have hc1 := (hZM t (hV_le_Z j (apply_mem_closedSpanOpRange _ t y₁))
      (hunit (prev.hiso j t) (by linarith [sq_nonneg ‖y₂‖])) ((hR_span j.1).1
      (apply_mem_closedSpanOpRange _ t x₂)) (hunit (hR_iso j.1 t) (by linarith [sq_nonneg ‖x₁‖]))).2
    have hc2 := (hZM t (hV_le_Z j (apply_mem_closedSpanOpRange _ t x₁))
      (hunit (prev.hiso j t) (by linarith [sq_nonneg ‖x₂‖])) ((hR_span j.1).1
      (apply_mem_closedSpanOpRange _ t y₂)) (hunit (hR_iso j.1 t) (by linarith [sq_nonneg ‖y₁‖]))).1
    have h2η : 2 * η' ≤ (θ / 2 ^ (j.1 + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [show 2 * η' = θ / 2 ^ (2 * k + 2) by
        dsimp [η']; rw [show 2 * k + 3 = 2 * k + 2 + 1 by omega, pow_succ]; field_simp,
        one_div_pow, div_mul_div_comm, mul_one, ← pow_add]
      exact div_le_div_of_nonneg_left hθ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hmul : e_V * (‖x₁‖ * ‖y₁‖) + e_V * (‖x₂‖ * ‖y₂‖) ≤ e_V :=
      (mul_add _ _ _).symm.trans_le (mul_le_of_le_one_right heV_nn
        (by nlinarith [sq_nonneg (‖x₁‖ - ‖y₁‖), sq_nonneg (‖x₂‖ - ‖y₂‖)]))
    have hbud : e_V + (θ / 2 ^ (j.1 + 1)) * (1 / 2 : ℝ) ^ (k + 1) = (θ / 2 ^ (j.1 + 1)) *
        (2 - (1 / 2 : ℝ) ^ (k + 1)) := by dsimp [e_V]; rw [pow_succ (1 / 2 : ℝ) k]; ring
    have hd1 := innerOpLe _ (prev.herr j t) x₁ y₁
    have hd2 := innerOpLe _ ((hR_err j.1 t).trans (le_mul_of_one_le_right (by positivity)
      (show (1 : ℝ) ≤ 2 - (1 / 2 : ℝ) ^ k by linarith))) x₂ y₂
    rw [hexp]; linarith [norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
  let D_next := c01 (diagFin d (k + 2))
  have hW_2θ t : closedBall (0 : ℂ) (‖D_next t‖ + 2 * θ) ⊆ (A t).essentialNumericalRange :=
    (closedBall_subset_closedBall (by
      change ‖diagFin d (k + 2)‖ + 2 * θ ≤ C + 2 * θ
      linarith [normDiagLe d hC hd (k + 2)])).trans (hW t)
  have herr_k t : ‖(A t).compression (W_ext (Fin.last k) t) - D_next t‖ ≤ θ / 2 ^ k :=
    (hW_err (Fin.last k) t).trans (Fin.val_last k ▸ halfErrLe hθ k (k + 1))
  obtain ⟨l_last, _, V_last, hlast_iso, ⟨-, hlast_fin⟩, hlast_lip, hlast_err, hlast_dist⟩ :=
    approx_finiteDim_compression_refine A D_next hW_2θ (by positivity : 0 < θ / 2 ^ k)
      (by linarith [div_le_self hθ.le (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2))])
      ⊤ isClosed_univ (W_ext (Fin.last k)) (hW_iso (Fin.last k)) ⟨le_top, hW_fin (Fin.last k)⟩
      (hW_lip (Fin.last k)) herr_k (by positivity : 0 < θ / 2 ^ (k + 2))
  let V' : Fin (k + 2) → C(Icc01, Euc (k + 2) →L[ℂ] H) := Fin.snoc W_ext V_last
  let lip' : Fin (k + 2) → ℝ := Fin.snoc prev.lip (max l_last (lipA A θ (k + 1)))
  refine ⟨⟨V', lip', Fin.lastCases (fun t ↦ by simpa [V'] using hlast_iso t) (fun i t ↦ by
        simpa [V'] using hW_iso i t), Fin.lastCases ((by simp [V'] : V' (Fin.last (k + 1)) =
        V_last) ▸ hlast_fin) (fun i ↦ (by simp [V'] : V' i.castSucc = W_ext i) ▸ hW_fin i),
      Fin.lastCases (fun t ↦ by
        simp only [V', Fin.snoc_last, Fin.val_last]
        have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        exact (hlast_err t).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
        (fun i t ↦ by simpa [V'] using hW_err i t), fun j hj t ↦ ?_,
      Fin.lastCases (by simp [lip']) (fun i ↦ by simpa [lip'] using prev.hlip_ge i),
      Fin.lastCases (by simp only [V', lip', Fin.snoc_last]; exact ⟨le_trans hlast_lip.nonneg
        (le_max_left _ _), fun s hs t ht ↦ (hlast_lip.norm_sub_le hs ht).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩)
        (fun i ↦ by simpa [V', lip'] using hW_lip i)⟩,
    fun j t x ↦ by simp only [V', Fin.snoc_castSucc, W_ext]; exact orthIncl _ _ _ x,
    fun j ↦ by simp [lip']⟩
  rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hj) with rfl | hlt
  · rw [show (⟨j + 1, by omega⟩ : Fin (j + 2)) = Fin.last (j + 1) from Fin.ext rfl,
      show (⟨j, by omega⟩ : Fin (j + 2)) = (Fin.last j).castSucc from Fin.ext rfl]
    simp only [V', Fin.snoc_last, Fin.snoc_castSucc]
    rw [show 2 * (θ / 2 ^ j) / (2 * θ) = (1 / 2 : ℝ) ^ j by
      rw [one_div_pow]; field_simp [hθ.ne'], sqrtHalfPow] at hlast_dist
    exact hlast_dist t
  · let i₁ : Fin (k + 1) := ⟨j + 1, by omega⟩; let i₀ : Fin (k + 1) := ⟨j, by omega⟩
    rw [show (⟨j + 1, by omega⟩ : Fin (k + 2)) = i₁.castSucc from Fin.ext rfl,
      show (⟨j, by omega⟩ : Fin (k + 2)) = i₀.castSucc from Fin.ext rfl]
    simp only [V', Fin.snoc_castSucc, W_ext]
    change ‖orthSum (k + 1) (prev.V i₁ t) (R i₁.1 t) - orthSum (k + 1) (prev.V i₀ t) (R i₀.1 t)‖ ≤ _
    rw [show orthSum (k + 1) (prev.V i₁ t) (R i₁.1 t) - orthSum (k + 1) (prev.V i₀ t) (R i₀.1 t) =
      orthSum (k + 1) (prev.V i₁ t - prev.V i₀ t) (R i₁.1 t - R i₀.1 t) by
      ext x; simp [orthSum]; abel]
    exact normOrthLe (k + 1) (by positivity) (prev.hstep j (by omega) t) (hR_step j t)
      fun u v ↦ by simp only [sub_apply, inner_sub_left, inner_sub_right, horth, sub_zero]
end
end
end PrivateHelpers

section StationaryDiagonalCompression
open ContinuousLinearMap
/-- Continuous isometric compression of `A` onto a fixed bounded diagonal operator `D`. -/
theorem stationary_diagonal_continuous_compression
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hX_inf : ¬ FiniteDimensional ℂ X)
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (hA : ∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange)
    (D : X →L[ℂ] X) (hD_diag : D.IsDiagonalOperator)
    (hD : ∀ t, ‖D‖ < Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange)) :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧ ∀ t, (A t).compression (V t) = D := by
  obtain ⟨b, d, hd_eig⟩ := (isDiagonalOperator_iff_exists_hilbertBasis_nat hX_inf D).mp hD_diag
  have hd_le n : ‖d n‖ ≤ ‖D‖ := by
    simpa [hd_eig n, norm_smul, b.orthonormal.1 n] using D.le_opNorm (b n)
  obtain ⟨θ, hθ, hW⟩ := posMarginWE A hA hD; have hC : 0 ≤ ‖D‖ := norm_nonneg D
  let rowSeq : ∀ k : ℕ, P6RowStage A d θ k := Nat.rec (Classical.choice (rowBase A d hd_le hθ hW))
    fun m prev ↦ Classical.choose (rowStep A d hC hd_le hθ hW prev)
  have hrow_ext k := (Classical.choose_spec (rowStep A d hC hd_le hθ hW (rowSeq k))).1
  have hrow_lip k := (Classical.choose_spec (rowStep A d hC hd_le hθ hW (rowSeq k))).2
  have hrow_lipC n k (hnk : n ≤ k) : (rowSeq k).lip ⟨n, Nat.lt_succ_of_le hnk⟩ =
      (rowSeq n).lip (Fin.last n) := by
    induction k, hnk using Nat.le_induction with | base => rfl | succ m hnm ih =>
      rw [show (⟨n, Nat.lt_succ_of_le (Nat.le_succ_of_le hnm)⟩ : Fin (m + 2)) =
        (⟨n, Nat.lt_succ_of_le hnm⟩ : Fin (m + 1)).castSucc from Fin.ext rfl, hrow_lip m, ih]
  let D_lp : L2Nat →L[ℂ] L2Nat := (b.repr : X →L[ℂ] L2Nat) ∘L D ∘L (b.repr.symm : L2Nat →L[ℂ] X)
  have hD_lp_conj : D_lp.compression (b.repr : X →L[ℂ] L2Nat) = D := by
    ext x; simp [D_lp, compression_def, LinearIsometryEquiv.adjoint_eq_symm]
  have hD_lp_embed m (x y : Euc m) : ⟪embedFin m y, D_lp (embedFin m x)⟫_ℂ =
      ⟪y, diagFin d m x⟫_ℂ := by
    have hsingle i c : D_lp (lp.single 2 i c) = lp.single 2 i (d i * c) := by
      have h1 : D_lp (lp.single 2 i 1) = d i • lp.single 2 i 1 := by
        change b.repr (D (b.repr.symm (lp.single 2 i 1))) = d i • lp.single 2 i 1
        rw [b.repr_symm_single, hd_eig i, map_smul, b.repr_self]
      rw [show lp.single (E := fun _ : ℕ ↦ ℂ) 2 i c = c • lp.single 2 i (1 : ℂ) by
        rw [← lp.single_smul, smul_eq_mul, mul_one], map_smul, h1, smul_smul, mul_comm,
        ← lp.single_smul, smul_eq_mul, mul_one]
    dsimp only [embedFin]; rw [map_sum, sum_inner]; conv_rhs => rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum, Finset.sum_eq_single j]
    · rw [hsingle, lp.inner_single_left, lp.single_apply_self]; rfl
    · intro i _ hij; rw [hsingle, lp.inner_single_left, lp.single_apply,
        Pi.single_eq_of_ne (Fin.val_ne_of_ne hij.symm), inner_zero_right]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  let u n t i : H := (rowSeq (max n i)).V ⟨n, Nat.lt_succ_of_le (le_max_left n i)⟩ t
    (EuclideanSpace.single ⟨i, Nat.lt_succ_of_le (le_max_right n i)⟩ 1)
  have hu_eq n i k (hnk : n ≤ k) (hik : i ≤ k) t : (rowSeq k).V ⟨n, Nat.lt_succ_of_le hnk⟩ t
      (EuclideanSpace.single ⟨i, Nat.lt_succ_of_le hik⟩ 1) = u n t i := by
    induction k, max_le hnk hik using Nat.le_induction with | base => rfl | succ m hm ih =>
      have hnm := (le_max_left n i).trans hm; have him := (le_max_right n i).trans hm
      rw [show (⟨n, Nat.lt_succ_of_le hnk⟩ : Fin (m + 2)) = (⟨n, Nat.lt_succ_of_le hnm⟩ :
          Fin (m + 1)).castSucc from Fin.ext rfl, show EuclideanSpace.single (⟨i, Nat.lt_succ_of_le
          hik⟩ : Fin (m + 2)) (1 : ℂ) = inclInit (m + 1) (EuclideanSpace.single ⟨i,
          Nat.lt_succ_of_le him⟩ 1) by rw [inclSingle]; rfl, hrow_ext m, ih hnm him]
  have hu_orth n t : Orthonormal ℂ (u n t) := by
    rw [orthonormal_iff_ite]; intro i j; let k := max n (max i j)
    have hnk := le_max_left n (max i j)
    have hik := (le_max_left i j).trans (le_max_right n (max i j))
    have hjk := (le_max_right i j).trans (le_max_right n (max i j))
    rw [← hu_eq n i k hnk hik t, ← hu_eq n j k hnk hjk t]; let W_li : Euc (k + 1) →ₗᵢ[ℂ] H :=
      { ((rowSeq k).V ⟨n, Nat.lt_succ_of_le hnk⟩ t).toLinearMap with
        norm_map' := fun x ↦ ((rowSeq k).hiso _ t).norm_map_of_map_zero (map_zero _) x }
    change ⟪W_li _, W_li _⟫_ℂ = _; rw [W_li.inner_map_map]; simpa [Fin.ext_iff] using
      (orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin (k + 1))))
        ⟨i, Nat.lt_succ_of_le hik⟩ ⟨j, Nat.lt_succ_of_le hjk⟩
  let W_raw n t : L2Nat →L[ℂ] H :=
    (hu_orth n t).orthogonalFamily.linearIsometry.toContinuousLinearMap
  have hW_raw_embed n k (hnk : n ≤ k) t (x : Euc (k + 1)) :
      W_raw n t (embedFin (k + 1) x) = (rowSeq k).V ⟨n, Nat.lt_succ_of_le hnk⟩ t x := by
    have hx_sum : x = ∑ i : Fin (k + 1), x i • EuclideanSpace.single i (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    dsimp only [embedFin, W_raw]; rw [map_sum]; conv_rhs => rw [hx_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (hu_orth n t).orthogonalFamily.linearIsometry (lp.single 2 i.1 (x i)) = _
    rw [OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply,
      map_smul, hu_eq n i.1 k hnk (Nat.lt_succ_iff.mp i.2) t]
  have hW_raw_lip n t s : ‖W_raw n t - W_raw n s‖ ≤ (rowSeq n).lip (Fin.last n) * dist t s := by
    have hL := ((rowSeq n).hlip (Fin.last n)).nonneg
    refine normLeEmbed _ n (mul_nonneg hL dist_nonneg) fun m f ↦ ?_
    have hnk : n ≤ m + n := Nat.le_add_left n m
    rw [sub_apply, hW_raw_embed n (m + n) hnk t, hW_raw_embed n (m + n) hnk s, ← sub_apply]
    have hb := ((rowSeq (m + n)).hlip ⟨n, Nat.lt_succ_of_le hnk⟩).norm_sub_le s.2 t.2
    dsimp only [proj01] at hb; rw [Set.projIcc_of_mem zero_le_one t.2,
      Set.projIcc_of_mem zero_le_one s.2, ← Real.dist_eq, ← Subtype.dist_eq,
      hrow_lipC n (m + n) hnk] at hb
    exact ((((rowSeq (m + n)).V ⟨n, Nat.lt_succ_of_le hnk⟩ t - (rowSeq (m + n)).V ⟨n,
      Nat.lt_succ_of_le hnk⟩ s).le_opNorm (truncFin (m + n + 1) f)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
      (normTruncLe _ f) (mul_nonneg hL dist_nonneg))
  let W_seq n : C(Icc01, L2Nat →L[ℂ] H) := ⟨W_raw n, Metric.continuous_iff.mpr fun t ε hε ↦ by
    let L := (rowSeq n).lip (Fin.last n) + 1
    have hL_pos : 0 < L := by linarith [((rowSeq n).hlip (Fin.last n)).nonneg]
    refine ⟨ε / L, div_pos hε hL_pos, fun s hst ↦ ?_⟩; rw [dist_eq_norm]
    exact (hW_raw_lip n s t).trans_lt ((mul_le_mul_of_nonneg_right (by dsimp [L]; linarith)
      dist_nonneg).trans_lt ((mul_lt_mul_of_pos_left hst hL_pos).trans_eq
        (mul_div_cancel₀ ε hL_pos.ne')))⟩
  have hW_seq_step n t : ‖W_seq (n + 1) t - W_seq n t‖ ≤ (1 / Real.sqrt 2) ^ n :=
    normLeEmbed _ (n + 1) (by positivity) fun m f ↦ by
      let k := m + (n + 1); change ‖W_raw (n + 1) t _ - W_raw n t _‖ ≤ _
      rw [hW_raw_embed (n + 1) k (by omega) t, hW_raw_embed n k (by omega) t, ← sub_apply]
      exact (((rowSeq k).V ⟨n + 1, by omega⟩ t - (rowSeq k).V ⟨n, by omega⟩ t).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right ((rowSeq k).hstep n (by omega) t) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (normTruncLe _ f) (by positivity)))
  have hW_seq_err n t : ‖(A t).compression (W_seq n t) - D_lp‖ ≤ θ / 2 ^ n := by
    refine opNorm_le_of_unit_inner_le _ (by positivity) fun f g hf hg ↦ ?_
    let T := (A t).compression (W_seq n t) - D_lp
    refine le_of_tendsto ((continuous_norm.tendsto ⟪g, T f⟫_ℂ).comp (((continuous_inner (𝕜 := ℂ)
      ).tendsto (g, T f)).comp (((tendstoEmbed g).comp (Filter.tendsto_add_atTop_nat n)).prodMk_nhds
        ((T.continuous.tendsto f).comp ((tendstoEmbed f).comp (Filter.tendsto_add_atTop_nat n))))))
      (Filter.Eventually.of_forall fun m ↦ ?_)
    let k := m + n; let xk := truncFin (k + 1) f; let yk := truncFin (k + 1) g
    have hinner_eq : ⟪embedFin (k + 1) yk, T (embedFin (k + 1) xk)⟫_ℂ =
        ⟪yk, ((A t).compression ((rowSeq k).V ⟨n, by omega⟩ t) - diagFin d (k + 1)) xk⟫_ℂ := by
      dsimp only [T]; rw [sub_apply, inner_sub_right, (A t).inner_compression_apply]
      change ⟪W_raw n t (embedFin (k + 1) yk), A t (W_raw n t (embedFin (k + 1) xk))⟫_ℂ -
        ⟪embedFin (k + 1) yk, D_lp (embedFin (k + 1) xk)⟫_ℂ = _
      rw [hW_raw_embed n k (Nat.le_add_left n m) t xk, hW_raw_embed n k (Nat.le_add_left n m) t yk,
        hD_lp_embed, ← (A t).inner_compression_apply, ← inner_sub_right, ← sub_apply]
    have h3 := ((rowSeq k).herr ⟨n, by omega⟩ t).trans (halfErrLe hθ n k)
    have hxy : ‖xk‖ * ‖yk‖ ≤ 1 := by
      nlinarith [normTruncLe (k + 1) f, normTruncLe (k + 1) g, norm_nonneg xk, norm_nonneg yk,
        hf, hg]
    change ‖⟪embedFin (k + 1) yk, T (embedFin (k + 1) xk)⟫_ℂ‖ ≤ θ / 2 ^ n
    rw [hinner_eq]; refine (innerOpLe _ h3 xk yk).trans ?_
    nlinarith [show 0 ≤ θ / 2 ^ n by positivity]
  let q : ℝ := 1 / Real.sqrt 2; have hq_lt : q < 1 := (div_lt_one (by positivity)).mpr
    (by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)
  obtain ⟨V_lp, hV_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q 1 hq_lt (f := W_seq) fun n ↦ by
      rw [one_mul, dist_comm, dist_eq_norm]
      change ‖W_seq (n + 1) - W_seq n‖ ≤ q ^ n
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ hW_seq_step n t)
  have hV_pt t : Filter.Tendsto (fun n ↦ W_seq n t) Filter.atTop (nhds (V_lp t)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ ContinuousMap.dist_apply_le_dist t) (tendsto_iff_dist_tendsto_zero.mp hV_lim))
  have hV_lp_iso t : Isometry (V_lp t) :=
    AddMonoidHomClass.isometry_of_norm (V_lp t) fun f ↦ tendsto_nhds_unique
      (((continuous_norm.tendsto _).comp (((apply ℂ H f).continuous.tendsto (V_lp t)).comp
        (hV_pt t))).congr fun n ↦
        (hu_orth n t).orthogonalFamily.linearIsometry.isometry.norm_map_of_map_zero (map_zero _) f)
      tendsto_const_nhds
  have hV_lp_comp t : (A t).compression (V_lp t) = D_lp := by
    have hcont : Continuous (fun W : L2Nat →L[ℂ] H ↦ (A t).compression W) := by
      simp_rw [compression_def]
      exact adjoint.continuous.clm_comp (continuous_const.clm_comp continuous_id)
    have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul θ; rw [mul_zero] at hmul
    exact tendsto_nhds_unique ((hcont.tendsto (V_lp t)).comp (hV_pt t))
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ hW_seq_err n t) (hmul.congr fun n ↦ by rw [one_div_pow]; ring)))
  refine ⟨⟨fun t ↦ V_lp t ∘L (b.repr : X →L[ℂ] L2Nat), V_lp.continuous.clm_comp continuous_const⟩,
    fun t ↦ (hV_lp_iso t).comp b.repr.isometry, fun t ↦ ?_⟩
  change (A t).compression (V_lp t ∘L (b.repr : X →L[ℂ] L2Nat)) = D
  rw [compression_comp, hV_lp_comp t, hD_lp_conj]
/-- Infimum-form continuous isometric compression onto a fixed bounded diagonal operator `D`. -/
theorem stationary_diagonal_continuous_compression_sInf
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hX_inf : ¬ FiniteDimensional ℂ X)
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (hA : ∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange)
    (D : X →L[ℂ] X) (hD_diag : D.IsDiagonalOperator)
    (hD : ‖D‖ < sInf (Set.range fun t ↦
      Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange))) :
    ∃ V : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] H),
      (∀ t, Isometry (V t)) ∧ ∀ t, (A t).compression (V t) = D :=
  stationary_diagonal_continuous_compression hX_inf A hA D hD_diag fun t ↦
    hD.trans_le (csInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact Metric.infDist_nonneg⟩ ⟨t, rfl⟩)
end StationaryDiagonalCompression

section BilateralShiftAndUnitaryDilation
universe u
/-- Continuous isometric compression of `D` onto a bilateral shift `U` (`‖D t‖ < 1` form). -/
theorem bilateralShift_continuous_compression {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {U : Y →L[ℂ] Y}
    (hU : U.IsBilateralShiftOfInfiniteMultiplicity) (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X))
    (hD : ∀ t, ‖D t‖ < 1) : ∃ W : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] Y),
      (∀ t, Isometry (W t)) ∧ ∀ t, U.compression (W t) = D t :=
  ContinuousLinearMap.exists_continuous_isometry_compression_bilateralShift hU D hD
/-- Continuous isometric compression of `D` onto a bilateral shift `U` (`sSup` form). -/
theorem bilateralShift_continuous_compression_sSup {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {U : Y →L[ℂ] Y}
    (hU : U.IsBilateralShiftOfInfiniteMultiplicity) (D : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] X))
    (hD : sSup (Set.range fun t ↦ ‖D t‖) < 1) : ∃ W : C(Set.Icc (0 : ℝ) 1, X →L[ℂ] Y),
      (∀ t, Isometry (W t)) ∧ ∀ t, U.compression (W t) = D t :=
  bilateralShift_continuous_compression hU D fun t ↦
    (le_csSup (isCompact_range D.continuous.norm).bddAbove ⟨t, rfl⟩).trans_lt hD
/-- Diagonal dilation of a unitary `U` on `Y` in `PiLp 2 (fun _ : Fin 3 ↦ Y)` (`‖D‖ ≤ 1 + ε`). -/
theorem unitary_diagonal_dilation_piLpFinThree {Y : Type u} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] {U : Y →L[ℂ] Y}
    (hU : U ∈ unitary (Y →L[ℂ] Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D_diag : PiLp 2 (fun _ : Fin 3 ↦ Y) →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ Y))
      (V : Y →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ Y)),
      D_diag.IsDiagonalOperator ∧ ‖D_diag‖ ≤ 1 + ε ∧ Isometry V ∧ D_diag.compression V = U :=
  ContinuousLinearMap.exists_isometry_compression_isDiagonalOperator_piLpFinThree_of_unitary hU hε
/-- Existential Hilbert-space diagonal dilation of a unitary `U` on `Y` with `‖D‖ ≤ 1 + ε`. -/
theorem unitary_diagonal_dilation {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] {U : Y →L[ℂ] Y}
    (hU : U ∈ unitary (Y →L[ℂ] Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (_ : TopologicalSpace.SeparableSpace X) (D_diag : X →L[ℂ] X) (V : Y →L[ℂ] X),
      (¬ FiniteDimensional ℂ Y → ¬ FiniteDimensional ℂ X) ∧
        D_diag.IsDiagonalOperator ∧ ‖D_diag‖ ≤ 1 + ε ∧ Isometry V ∧ D_diag.compression V = U :=
  ContinuousLinearMap.exists_isometry_compression_isDiagonalOperator_of_unitary hU hε
end BilateralShiftAndUnitaryDilation

section MainContinuousCompression
open ContinuousLinearMap
/-- Pointwise continuous isometric compression of `A` onto `D` by essential-range radius. -/
theorem continuous_compression {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z] (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (hA : ∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange)
    (D : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] Z))
    (hD : ∀ t, ‖D t‖ < Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange)) :
    ∃ S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H),
      (∀ t, Isometry (S t)) ∧ ∀ t, (A t).compression (S t) = D t := by
  let f t := Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange)
  have hf_pos t : 0 < f t := (norm_nonneg (D t)).trans_lt (hD t)
  have hinv : Continuous (fun t : Icc01 ↦ ((f t : ℂ)⁻¹)) := (Complex.ofRealCLM.continuous.comp
    (continuous_infDist_frontier_essentialNumericalRange (notFinDim A hA) A.continuous
      continuous_const hA)).inv₀ fun t ↦ Complex.ofReal_ne_zero.mpr (hf_pos t).ne'
  let A' : C(Icc01, H →L[ℂ] H) := ⟨fun t ↦ ((f t : ℂ)⁻¹) • A t, hinv.smul A.continuous⟩
  let D' : C(Icc01, Z →L[ℂ] Z) := ⟨fun t ↦ ((f t : ℂ)⁻¹) • D t, hinv.smul D.continuous⟩
  have hball1 t : Metric.ball (0 : ℂ) 1 ⊆ (A' t).essentialNumericalRange := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    change z ∈ (((f t : ℂ)⁻¹) • A t).essentialNumericalRange; rw [essentialNumericalRange_smul]
    refine ⟨(f t : ℂ) * z, Convex.ball_subset_of_le_infDist_frontier
      (A t).isCompact_essentialNumericalRange (hA t) le_rfl ?_,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hf_pos t).ne') z⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hf_pos t).le]; exact mul_lt_of_lt_one_right (hf_pos t) hz
  have hD'_lt1 t : ‖D' t‖ < 1 := by
    change ‖((f t : ℂ)⁻¹) • D t‖ < 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hf_pos t).le]
    exact (inv_mul_lt_iff₀ (hf_pos t)).mpr (by simpa [mul_one] using hD t)
  obtain ⟨D_diag, W, hD_diag, hD_diag_norm, hW_iso, hW_comp⟩ :=
    exists_continuous_isometry_compression_isDiagonalOperator_of_norm_lt zero_lt_one D' hD'_lt1
  let r₀ : ℝ := (‖D_diag‖ + 1) / 2
  have hr₀ : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀' : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg D_diag]
  have hA'_we t := closedBall_subset_essentialNumericalRange_imp hr₀'
    ((Metric.closedBall_subset_ball hr₀).trans (hball1 t))
  have := separableSpace_piLp_fin_three_lp_int_nat
  obtain ⟨V, hV_iso, hV_comp⟩ := stationary_diagonal_continuous_compression
    not_finiteDimensional_piLp_fin_three_lp_int_nat A' (fun t ↦ (hA'_we t).1) D_diag hD_diag
    fun t ↦ lt_of_lt_of_le (by dsimp [r₀]; linarith : ‖D_diag‖ < r₀) (hA'_we t).2
  refine ⟨⟨fun t ↦ V t ∘L W t, V.continuous.clm_comp W.continuous⟩,
    fun t ↦ (hV_iso t).comp (hW_iso t), fun t ↦ ?_⟩
  have hc : (f t : ℂ) • ((((f t : ℂ)⁻¹) • A t).compression (V t ∘L W t)) =
      (f t : ℂ) • (((f t : ℂ)⁻¹) • D t) := by
    change (f t : ℂ) • ((A' t).compression (V t ∘L W t)) = (f t : ℂ) • D' t
    rw [compression_comp, hV_comp t, hW_comp t]
  rwa [compression_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hf_pos t).ne'), one_smul, one_smul] at hc
/-- Uniform max-min continuous isometric compression of `A` onto `D` (`sSup < sInf` form). -/
theorem continuous_compression_sSup {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z] (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (hA : ∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange)
    (D : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] Z)) (hD : sSup (Set.range fun t ↦ ‖D t‖) <
      sInf (Set.range fun t ↦ Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange))) :
    ∃ S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H),
      (∀ t, Isometry (S t)) ∧ ∀ t, (A t).compression (S t) = D t :=
  continuous_compression A hA D fun t ↦ (le_csSup (isCompact_range D.continuous.norm).bddAbove
    ⟨t, rfl⟩).trans_lt (hD.trans_le (csInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact Metric.infDist_nonneg⟩
    ⟨t, rfl⟩))
end MainContinuousCompression

section SubspaceGapContinuity
open ContinuousLinearMap (adjoint compression_def compression_comp isClosed_range_of_isometry
  isUnitarilyEquiv_iff_compression id_apply)
variable {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
/-- Range subspace `LinearMap.range T.toLinearMap ≤ H` of `T : Z →L[ℂ] H`. -/
def rangeSubspace (T : Z →L[ℂ] H) : Submodule ℂ H := LinearMap.range T.toLinearMap
omit [CompleteSpace H] [CompleteSpace Z] in
/-- Definitional unfolding of `rangeSubspace`. -/
theorem rangeSubspace_def (T : Z →L[ℂ] H) : rangeSubspace T = LinearMap.range T.toLinearMap := rfl
omit [CompleteSpace H] in
/-- When `T : Z →L[ℂ] H` is an isometry on complete `Z`, `rangeSubspace T` is closed in `H`. -/
theorem isClosed_rangeSubspace_of_isometry {T : Z →L[ℂ] H} (hT : Isometry T) :
    IsClosed (rangeSubspace T : Set H) := isClosed_range_of_isometry hT
/-- Complete-space helper for `rangeSubspace T` when `T` is an isometry. -/
theorem completeSpace_rangeSubspace_of_isometry {T : Z →L[ℂ] H} (hT : Isometry T) :
    CompleteSpace (rangeSubspace T) := (isClosed_rangeSubspace_of_isometry hT).completeSpace_coe
/-- Orthogonal-projection helper for `rangeSubspace T` when `T` is an isometry. -/
theorem hasOrthogonalProjection_rangeSubspace_of_isometry {T : Z →L[ℂ] H} (hT : Isometry T) :
    (rangeSubspace T).HasOrthogonalProjection :=
  have := completeSpace_rangeSubspace_of_isometry hT
  Submodule.HasOrthogonalProjection.ofCompleteSpace _
private abbrev csR {T : Z →L[ℂ] H} (hT : Isometry T) := completeSpace_rangeSubspace_of_isometry hT
private abbrev opR {T : Z →L[ℂ] H} (hT : Isometry T) :=
  hasOrthogonalProjection_rangeSubspace_of_isometry hT
omit [CompleteSpace H] [CompleteSpace Z] in
/-- Canonical unitary equivalence `Z ≃ₗᵢ[ℂ] rangeSubspace T` induced by an isometry `T`. -/
noncomputable def rangeUnitary {T : Z →L[ℂ] H} (hT : Isometry T) : Z ≃ₗᵢ[ℂ] rangeSubspace T :=
  { LinearEquiv.ofInjective T.toLinearMap hT.injective with
    norm_map' := fun z ↦ hT.norm_map_of_map_zero (map_zero T) z }
omit [CompleteSpace H] [CompleteSpace Z] in
/-- Composing `(rangeSubspace T).subtypeL` with `rangeUnitary hT` recovers `T`. -/
theorem subtypeL_comp_rangeUnitary {T : Z →L[ℂ] H} (hT : Isometry T) :
    (rangeSubspace T).subtypeL ∘L (rangeUnitary hT : Z →L[ℂ] rangeSubspace T) = T := by ext z; rfl
/-- Continuous family `t ↦ (S t).comp (adjoint (S t))` on `H`. -/
noncomputable def rangeProj (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H)) :
    C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H) :=
  ⟨fun t ↦ (S t).comp (adjoint (S t)), S.continuous.clm_comp (adjoint.continuous.comp S.continuous)⟩
/-- Definitional unfolding of `rangeProj`. -/
theorem rangeProj_def (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H)) : rangeProj S =
    ⟨fun t ↦ (S t).comp (adjoint (S t)),
      S.continuous.clm_comp (adjoint.continuous.comp S.continuous)⟩ := rfl
/-- Pointwise evaluation of `rangeProj`. -/
@[simp, grind =] theorem rangeProj_apply (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H))
    (t : Set.Icc (0 : ℝ) 1) : rangeProj S t = (S t).comp (adjoint (S t)) := rfl
/-- When `S t` is an isometry, `rangeProj S t` equals `(rangeSubspace (S t)).starProjection`. -/
theorem rangeProj_eq_starProjection (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H)) {t : Set.Icc (0 : ℝ) 1}
    (hSt : Isometry (S t)) : have := hasOrthogonalProjection_rangeSubspace_of_isometry hSt
    rangeProj S t = (rangeSubspace (S t)).starProjection := by
  dsimp only; have := csR hSt; have := opR hSt
  conv_lhs => rw [rangeProj_apply, ← subtypeL_comp_rangeUnitary hSt,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    LinearIsometryEquiv.adjoint_eq_symm]
  ext x; exact congrArg Subtype.val ((rangeUnitary hSt).apply_symm_apply _)
/-- When `S t` is an isometry, `rangeProj S t` factors through `orthogonalProjectionOnto`. -/
theorem rangeProj_eq_subtypeL_comp_orthogonalProjectionOnto (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H))
    {t : Set.Icc (0 : ℝ) 1} (hSt : Isometry (S t)) :
    have := hasOrthogonalProjection_rangeSubspace_of_isometry hSt
    rangeProj S t =
      (rangeSubspace (S t)).subtypeL.comp (rangeSubspace (S t)).orthogonalProjectionOnto :=
  rangeProj_eq_starProjection S hSt
/-- Explicit unitary conjugation relating subspace compression on `rangeSubspace (S t)` to `D t`. -/
theorem rangeUnitary_conj_subspace_compression {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)}
    {D : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] Z)} {S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H)}
    (hS : ∀ t, Isometry (S t)) (hcomp : ∀ t, (A t).compression (S t) = D t)
    (t : Set.Icc (0 : ℝ) 1) : have := completeSpace_rangeSubspace_of_isometry (hS t)
    ((rangeUnitary (hS t)).symm : rangeSubspace (S t) →L[ℂ] Z) ∘L
      ((A t).compression (rangeSubspace (S t)).subtypeL) ∘L
      (rangeUnitary (hS t) : Z →L[ℂ] rangeSubspace (S t)) = D t := by
  dsimp only; have := csR (hS t); rw [← LinearIsometryEquiv.adjoint_eq_symm, ← compression_def,
    ← compression_comp, subtypeL_comp_rangeUnitary (hS t), hcomp t]
/-- The subspace compression on `rangeSubspace (S t)` is unitarily equivalent to `D t`. -/
theorem isUnitarilyEquiv_subspace_compression {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)}
    {D : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] Z)} {S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H)}
    (hS : ∀ t, Isometry (S t)) (hcomp : ∀ t, (A t).compression (S t) = D t)
    (t : Set.Icc (0 : ℝ) 1) : have := completeSpace_rangeSubspace_of_isometry (hS t)
    ContinuousLinearMap.IsUnitarilyEquiv
      ((A t).compression (rangeSubspace (S t)).subtypeL) (D t) := by
  dsimp only; have := csR (hS t); rw [isUnitarilyEquiv_iff_compression]
  exact ⟨rangeUnitary (hS t), by rw [← compression_comp, subtypeL_comp_rangeUnitary, hcomp t]⟩
/-- Identity between `‖rangeProj S t - rangeProj S s‖` and the projection gap of the ranges. -/
theorem norm_rangeProj_sub_eq_projectionGap (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H))
    (hS : ∀ t, Isometry (S t)) (t s : Set.Icc (0 : ℝ) 1) :
    have := hasOrthogonalProjection_rangeSubspace_of_isometry (hS t)
    have := hasOrthogonalProjection_rangeSubspace_of_isometry (hS s)
    ‖rangeProj S t - rangeProj S s‖ =
      (rangeSubspace (S t)).projectionGap (rangeSubspace (S s)) := by
  dsimp only; have := opR (hS t); have := opR (hS s); rw [rangeProj_eq_starProjection S (hS t),
    rangeProj_eq_starProjection S (hS s), Submodule.projectionGap_def]
private lemma dirGapLe {T₁ T₂ : Z →L[ℂ] H} (hT₁ : Isometry T₁) (hT₂ : Isometry T₂) :
    have := opR hT₁; have := opR hT₂
    (rangeSubspace T₁).directedProjectionGap (rangeSubspace T₂) ≤ ‖T₁ - T₂‖ := by
  dsimp only; have := opR hT₁; have := opR hT₂
  refine (Submodule.directedProjectionGap_le_iff _ _ (norm_nonneg _)).mpr fun u ⟨z, hzu⟩ ↦ ?_
  subst hzu; change ‖(rangeSubspace T₂)ᗮ.starProjection (T₁ z)‖ ≤ ‖T₁ - T₂‖ * ‖T₁ z‖
  have hz0 : (rangeSubspace T₂)ᗮ.starProjection (T₂ z) = 0 := by rw
    [Submodule.starProjection_orthogonal, sub_apply, id_apply, Submodule.starProjection_eq_self_iff
    |>.mpr (⟨z, rfl⟩ : T₂ z ∈ rangeSubspace T₂), sub_self]
  rw [show (rangeSubspace T₂)ᗮ.starProjection (T₁ z) = (rangeSubspace T₂)ᗮ.starProjection
    ((T₁ - T₂) z) by rw [sub_apply, map_sub, hz0, sub_zero]]
  exact ((rangeSubspace T₂)ᗮ.norm_starProjection_apply_le _).trans
    (((T₁ - T₂).le_opNorm z).trans_eq (by rw [hT₁.norm_map_of_map_zero (map_zero T₁) z]))
/-- Lip-1 Grassmannian projection-gap bound `projectionGap ≤ ‖S t - S s‖`. -/
theorem projectionGap_rangeSubspace_le (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H))
    (hS : ∀ t, Isometry (S t)) (t s : Set.Icc (0 : ℝ) 1) :
    have := hasOrthogonalProjection_rangeSubspace_of_isometry (hS t)
    have := hasOrthogonalProjection_rangeSubspace_of_isometry (hS s)
    (rangeSubspace (S t)).projectionGap (rangeSubspace (S s)) ≤ ‖S t - S s‖ := by
  dsimp only; have := opR (hS t); have := opR (hS s); rw [Submodule.projectionGap_eq_max]
  exact max_le (dirGapLe (hS t) (hS s)) ((dirGapLe (hS s) (hS t)).trans_eq (norm_sub_rev _ _))
/-- Pointwise domination `(rangeProj S).modulusOfContinuity δ ≤ S.modulusOfContinuity δ`. -/
theorem modulusOfContinuity_rangeProj_le (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H))
    (hS : ∀ t, Isometry (S t)) (δ : ℝ) :
    (rangeProj S).modulusOfContinuity δ ≤ S.modulusOfContinuity δ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [ContinuousMap.modulusOfContinuity_of_nonpos hδ]
  · refine ((rangeProj S).modulusOfContinuity_le_iff hδ.le (S.modulusOfContinuity_nonneg δ)).mpr
      fun t s hts ↦ ?_; rw [dist_eq_norm, norm_rangeProj_sub_eq_projectionGap S hS t s]
    exact (projectionGap_rangeSubspace_le S hS t s).trans
      (dist_eq_norm (S t) (S s) ▸ S.dist_le_modulusOfContinuity hδ.le hts)
/-- Any modulus of continuity `δ` for `S` is also a modulus of continuity for `rangeProj S`. -/
theorem hasModulusOfContinuity_rangeProj (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H))
    (hS : ∀ t, Isometry (S t)) {δ : ℝ → ℝ} (hδ : HasModulusOfContinuity S δ) :
    HasModulusOfContinuity (rangeProj S) δ := ⟨hδ.1, fun t s ↦ by
  rw [dist_eq_norm, norm_rangeProj_sub_eq_projectionGap S hS t s]
  exact (projectionGap_rangeSubspace_le S hS t s).trans (dist_eq_norm (S t) (S s) ▸ hδ.2 t s)⟩
/-- Combined subspace-compression, projection-gap, and modulus-domination package for `S`. -/
theorem continuous_compression_subspace_gap {A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)}
    {D : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] Z)} (S : C(Set.Icc (0 : ℝ) 1, Z →L[ℂ] H))
    (hS : ∀ t, Isometry (S t)) (hcomp : ∀ t, (A t).compression (S t) = D t) :
    (∀ t, have := hasOrthogonalProjection_rangeSubspace_of_isometry (hS t)
      rangeProj S t =
        (rangeSubspace (S t)).subtypeL.comp (rangeSubspace (S t)).orthogonalProjectionOnto ∧
        rangeProj S t = (rangeSubspace (S t)).starProjection) ∧
    (∀ t, have := completeSpace_rangeSubspace_of_isometry (hS t)
      ContinuousLinearMap.IsUnitarilyEquiv
        ((A t).compression (rangeSubspace (S t)).subtypeL) (D t)) ∧
    (∀ t s, have := hasOrthogonalProjection_rangeSubspace_of_isometry (hS t)
      have := hasOrthogonalProjection_rangeSubspace_of_isometry (hS s)
      ‖rangeProj S t - rangeProj S s‖ =
        (rangeSubspace (S t)).projectionGap (rangeSubspace (S s)) ∧
      (rangeSubspace (S t)).projectionGap (rangeSubspace (S s)) ≤ ‖S t - S s‖) ∧
    (∀ δ, (rangeProj S).modulusOfContinuity δ ≤ S.modulusOfContinuity δ) ∧
    (∀ {δ}, HasModulusOfContinuity S δ → HasModulusOfContinuity (rangeProj S) δ) :=
  ⟨fun t ↦ ⟨rangeProj_eq_subtypeL_comp_orthogonalProjectionOnto S (hS t),
      rangeProj_eq_starProjection S (hS t)⟩, isUnitarilyEquiv_subspace_compression hS hcomp,
    fun t s ↦ ⟨norm_rangeProj_sub_eq_projectionGap S hS t s,
      projectionGap_rangeSubspace_le S hS t s⟩,
    modulusOfContinuity_rangeProj_le S hS, fun hδ ↦ hasModulusOfContinuity_rangeProj S hS hδ⟩
end SubspaceGapContinuity

section NonVacuityWitness
open ContinuousLinearMap (quadCycleL2 essentialNumericalRange_smul
  zero_mem_interior_essentialNumericalRange_quadCycleL2)
/-- Infinite-dimensional non-vacuity witness for `continuous_compression_sSup` on `l²(ℕ)`. -/
theorem continuous_compression_quadCycleL2_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H) :=
      ContinuousMap.const _ ((4 : ℂ) • ContinuousLinearMap.quadCycleL2)
    let c : ℝ := Metric.infDist (0 : ℂ)
      (frontier (((4 : ℂ) • ContinuousLinearMap.quadCycleL2).essentialNumericalRange)) / 2
    let D : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H) :=
      ⟨fun t ↦ ((c * (t : ℝ) : ℝ) : ℂ) • (1 : H →L[ℂ] H),
        (Complex.ofRealCLM.continuous.comp
          (continuous_const.mul continuous_subtype_val)).smul continuous_const⟩
    ¬ FiniteDimensional ℂ H ∧ (∀ t, (0 : ℂ) ∈ interior (A t).essentialNumericalRange) ∧
      sSup (Set.range fun t ↦ ‖D t‖) <
        sInf (Set.range fun t ↦ Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange)) ∧
      ∃ S : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H), (∀ t, Isometry (S t)) ∧
        (∀ t, (A t).compression (S t) = D t) ∧
        S ⟨1, zero_le_one, le_rfl⟩ ≠ S ⟨0, le_rfl, zero_le_one⟩ := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2; have : TopologicalSpace.SeparableSpace H :=
    lp.separableSpace (by norm_num)
  let B : H →L[ℂ] H := (4 : ℂ) • quadCycleL2; let A : C(Icc01, H →L[ℂ] H) := c01 B
  let c : ℝ := Metric.infDist (0 : ℂ) (frontier B.essentialNumericalRange) / 2
  let D : C(Icc01, H →L[ℂ] H) := ⟨fun t ↦ ((c * (t : ℝ) : ℝ) : ℂ) • (1 : H →L[ℂ] H),
    (Complex.ofRealCLM.continuous.comp (continuous_const.mul continuous_subtype_val)).smul
      continuous_const⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp zero_mem_interior_essentialNumericalRange_quadCycleL2)
  have hB_we := closedBall_subset_essentialNumericalRange_imp (B := B) (by positivity : 0 < 2 * r)
    fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      dsimp only [B]; rw [essentialNumericalRange_smul]
      refine ⟨z / 4, hball ?_, by ring⟩
      rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_ofNat]; linarith
  have hc_pos : 0 < c := by dsimp [c]; linarith [hB_we.2]
  have hsSup_lt : sSup (Set.range fun t ↦ ‖D t‖) < sInf (Set.range fun t ↦
      Metric.infDist (0 : ℂ) (frontier (A t).essentialNumericalRange)) := by
    have hD_le t : ‖D t‖ ≤ c := by
      change ‖((c * (t : ℝ) : ℝ) : ℂ) • (1 : H →L[ℂ] H)‖ ≤ c
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc_pos.le t.2.1)]
      exact (mul_le_mul_of_nonneg_left ((1 : H →L[ℂ] H).opNorm_le_bound zero_le_one (by simp))
        (mul_nonneg hc_pos.le t.2.1)).trans (by nlinarith [t.2.2, hc_pos.le])
    have hsup : sSup (Set.range fun t ↦ ‖D t‖) ≤ c :=
      csSup_le ⟨_, ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩⟩ (by rintro _ ⟨t, rfl⟩; exact hD_le t)
    have hinf : 2 * c ≤ sInf (Set.range fun t ↦ Metric.infDist (0 : ℂ)
      (frontier (A t).essentialNumericalRange)) := le_csInf ⟨_, ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩⟩
        (by rintro _ ⟨t, rfl⟩; dsimp [A, c]; linarith)
    linarith
  obtain ⟨S, hS_iso, hS_comp⟩ := continuous_compression_sSup A (fun _ ↦ hB_we.1) D hsSup_lt
  refine ⟨notFinDim A fun _ ↦ hB_we.1, fun _ ↦ hB_we.1, hsSup_lt, S, hS_iso, hS_comp, fun h_eq ↦ ?_⟩
  let t₁ : Icc01 := ⟨1, zero_le_one, le_rfl⟩; let t₀ : Icc01 := ⟨0, le_rfl, zero_le_one⟩
  have h1 := hS_comp t₁; have h0 := hS_comp t₀
  have hDt₁ : D t₁ = (c : ℂ) • (1 : H →L[ℂ] H) := by
    change (((c * 1 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) = _; simp
  have hDt₀ : D t₀ = 0 := by change (((c * 0 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) = 0; simp
  rw [hDt₁] at h1; rw [hDt₀, show A t₀ = A t₁ from rfl, ← h_eq] at h0
  have heq := DFunLike.congr_fun (h1.symm.trans h0) (lp.single 2 0 (1 : ℂ))
  simp only [smul_apply, one_apply_eq_self, zero_apply, smul_eq_zero] at heq
  rcases heq with hc0 | h0; · exact Complex.ofReal_ne_zero.mpr hc_pos.ne' hc0
  · have := congr_arg (fun v : H ↦ v 0) h0; simp at this
end NonVacuityWitness

end Papers.arxiv_2512_15467
