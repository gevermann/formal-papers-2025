module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02117.StarReduction

/-!
# Star-Reduced SDP Formulation, Dual SDP, Weak Duality, and KKT Equivalence

This module formalizes the star-reduced optimization problem (`eq:Eq201811023654`), the
semidefinite program (`eq:Eq201801262501`, `eq:Eq201801272653`), its dual (`eq:Eq201801272673`,
`eq:Eq20171114916`), weak duality, and complementary slackness / KKT equivalence
(`eq:Eq20171114938`) from Section 4.1 of Saber Jafarizadeh, *"Fastest mixing reversible Markov
chain on friendship graph: Trade-off between transition probabilities among friends and convergence
rate"* (arXiv:2501.02117v1) under standard Lean axioms. Reduced KKT equations and Section 4.1
errata counterexamples live in `StarSdpKkt.lean` and `StarSdpErrata.lean`.

## Main declarations

* `Papers.arxiv_2501_02117.IsStarReducedFeasible`, `IsStarSdpFeasible`,
  `starSdpUpperMat`, `starSdpLowerMat`, `starSdpUpperMat_posSemidef_and_lowerMat_posSemidef_iff`,
  `isStarSdpFeasible_and_nonneg_iff_isStarReducedFeasible`,
  `isStarSdpFeasible_iff_isStarReducedFeasible`: repaired star SDP primal constraints and exact
  equivalence with reduced SLEM feasibility.
* `Papers.arxiv_2501_02117.StarDualVar`, `dualZ1`, `dualZ2`, `dualObjConst`,
  `IsStarDualFeasible`, `starDualObj`, `starSdp_duality_gap_eq`, `starSdp_weak_duality`,
  `SatisfiesStarKkt`, `starSdp_eq_dualObj_iff_kkt`: dual SDP, weak duality, and KKT equivalence.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace Papers.arxiv_2501_02117

/-! ### Star SDP Primal Formulation -/

/-- Reduced star-graph feasibility (`eq:Eq201811023654` together with blade-leaf bounds):
nonnegative spoke rates $\mu_i$, leaf degree bounds $\mu_i + q_{2i-1,2i}/\pi_{2i-1} \le 1$ and
$\mu_i + q_{2i-1,2i}/\pi_{2i} \le 1$, hub degree bound $\sum_i \mu_i \vartheta_i^2 \le 1$, star
SLEM bound $\mu(\boldsymbol{P}_0) \le s$, and single-blade eigenvalue bounds
$|\overline{s}_i| \le s$. -/
def IsStarReducedFeasible {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend μ : Fin m → ℝ)
    (s : ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ μ i) ∧
    (∀ i : Fin m, μ i + qFriend i / π (bladeLeft i) ≤ 1) ∧
    (∀ i : Fin m, μ i + qFriend i / π (bladeRight i) ≤ 1) ∧
    (∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2 ≤ 1) ∧
    slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) ≤ s ∧
    ∀ i : Fin m,
      |1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
        (π (bladeLeft i) * π (bladeRight i))| ≤ s

/-- Unfolding lemma for `IsStarReducedFeasible`. -/
theorem isStarReducedFeasible_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend μ : Fin m → ℝ)
    (s : ℝ) : IsStarReducedFeasible π qFriend μ s ↔
      (∀ i : Fin m, 0 ≤ μ i) ∧
        (∀ i : Fin m, μ i + qFriend i / π (bladeLeft i) ≤ 1) ∧
        (∀ i : Fin m, μ i + qFriend i / π (bladeRight i) ≤ 1) ∧
        (∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2 ≤ 1) ∧
        slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) ≤ s ∧
        ∀ i : Fin m,
          |1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))| ≤ s := Iff.rfl

/-- When `0 ≤ qFriend` and `π > 0`, `IsStarReducedFeasible` yields `IsFeasibleGivenFriends` for
`balancedFriendshipWeights π qFriend μ`. -/
theorem IsStarReducedFeasible.to_isFeasibleGivenFriends {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {qFriend μ : Fin m → ℝ} (hqf : ∀ i : Fin m, 0 ≤ qFriend i) {s : ℝ}
    (hred : IsStarReducedFeasible π qFriend μ s) :
    IsFeasibleGivenFriends π qFriend (balancedFriendshipWeights π qFriend μ) := by
  rcases (isStarReducedFeasible_def _ _ _ _).mp hred with ⟨hμ, hL, hR, h0, _, _⟩
  exact (isFeasibleGivenFriends_balancedFriendshipWeights_iff hπ qFriend μ).mpr
    ⟨hqf, hμ, hL, hR, h0⟩

/-- Upper PSD matrix block in the repaired star SDP (`eq:Eq201801262501a`):
$(s - 1) I + \sum_i \mu_i v_i^* (v_i^*)^T + \widetilde{J}$. -/
noncomputable def starSdpUpperMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ)
    (s : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
    (∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i)) +
    projJ (starEquilibria π)

/-- Definitional formula for `starSdpUpperMat`. -/
theorem starSdpUpperMat_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ) (s : ℝ) :
    starSdpUpperMat π μ s = (s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
      (∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i)) +
      projJ (starEquilibria π) := by rfl

/-- Lower PSD matrix block in the repaired star SDP (`eq:Eq201801262501b`):
$(s + 1) I - \sum_i \mu_i v_i^* (v_i^*)^T - \widetilde{J}$. -/
noncomputable def starSdpLowerMat {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ)
    (s : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
    (∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i)) -
    projJ (starEquilibria π)

/-- Definitional formula for `starSdpLowerMat`. -/
theorem starSdpLowerMat_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (μ : Fin m → ℝ) (s : ℝ) :
    starSdpLowerMat π μ s = (s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      (∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i)) -
      projJ (starEquilibria π) := by rfl

private theorem diagInvSqrt_mul_symmLaplacian_star_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) (μ : Fin m → ℝ) :
    diagInvSqrtPi (starEquilibria π) * symmLaplacian (starWeightMatrix (starEquilibria π) μ) *
        diagInvSqrtPi (starEquilibria π) =
      ∑ i : Fin m, μ i • Matrix.vecMulVec (vStar π i) (vStar π i) := by
  have h1 := symmTransition_star_eq_one_sub_sum hπ μ
  rw [symmTransition_def] at h1
  exact sub_right_injective h1

/-- Exact equivalence between the upper/lower star SDP matrix inequalities and the star SLEM
bound $\mu(\boldsymbol{P}_0) \le s$. -/
theorem starSdpUpperMat_posSemidef_and_lowerMat_posSemidef_iff {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (μ : Fin m → ℝ) (s : ℝ) :
    (starSdpUpperMat π μ s).PosSemidef ∧ (starSdpLowerMat π μ s).PosSemidef ↔
      slem (starEquilibria π) (starWeightMatrix (starEquilibria π) μ) ≤ s := by
  have h := slem_le_iff_posSemidef (starEquilibria π)
    (isSymm_starWeightMatrix (starEquilibria π) μ) s
  rw [diagInvSqrt_mul_symmLaplacian_star_eq hπ μ] at h
  exact h.symm

/-- Standard-form star SDP feasibility (`eq:Eq201801262501a`–`g` / `eq:Eq201801272653`) using the
normalized projection matrix $\widetilde{J}$ (`projJ (starEquilibria π)`). -/
def IsStarSdpFeasible {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend μ : Fin m → ℝ)
    (s : ℝ) : Prop :=
  (starSdpUpperMat π μ s).PosSemidef ∧
    (starSdpLowerMat π μ s).PosSemidef ∧
    (∀ i : Fin m, 0 ≤ s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
      (π (bladeLeft i) * π (bladeRight i))) ∧
    (∀ i : Fin m, 0 ≤ s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
      (π (bladeLeft i) * π (bladeRight i))) ∧
    (∀ i : Fin m, 0 ≤ 1 - μ i - qFriend i / π (bladeLeft i)) ∧
    (∀ i : Fin m, 0 ≤ 1 - μ i - qFriend i / π (bladeRight i)) ∧
    0 ≤ 1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2

/-- Unfolding lemma for `IsStarSdpFeasible`. -/
theorem isStarSdpFeasible_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend μ : Fin m → ℝ)
    (s : ℝ) : IsStarSdpFeasible π qFriend μ s ↔
      (starSdpUpperMat π μ s).PosSemidef ∧
        (starSdpLowerMat π μ s).PosSemidef ∧
        (∀ i : Fin m, 0 ≤ s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
          (π (bladeLeft i) * π (bladeRight i))) ∧
        (∀ i : Fin m, 0 ≤ s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
          (π (bladeLeft i) * π (bladeRight i))) ∧
        (∀ i : Fin m, 0 ≤ 1 - μ i - qFriend i / π (bladeLeft i)) ∧
        (∀ i : Fin m, 0 ≤ 1 - μ i - qFriend i / π (bladeRight i)) ∧
        0 ≤ 1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2 := Iff.rfl

/-- Every `IsStarReducedFeasible` point satisfies `IsStarSdpFeasible`. -/
theorem IsStarReducedFeasible.to_isStarSdpFeasible {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {qFriend μ : Fin m → ℝ} {s : ℝ}
    (hred : IsStarReducedFeasible π qFriend μ s) :
    IsStarSdpFeasible π qFriend μ s := by
  rcases (isStarReducedFeasible_def _ _ _ _).mp hred with ⟨_, hL, hR, hsum, hslem, habs⟩
  obtain ⟨hU, hLo⟩ := (starSdpUpperMat_posSemidef_and_lowerMat_posSemidef_iff hπ μ s).mpr hslem
  refine ⟨hU, hLo, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hi := (abs_le.mp (habs i)).2; linarith
  · have hi := (abs_le.mp (habs i)).1; linarith
  · linarith [hL i]
  · linarith [hR i]
  · linarith

/-- `IsStarReducedFeasible` holds if and only if `IsStarSdpFeasible` and `∀ i, 0 ≤ μ i`. -/
theorem isStarSdpFeasible_and_nonneg_iff_isStarReducedFeasible {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π) (qFriend μ : Fin m → ℝ) (s : ℝ) :
    IsStarSdpFeasible π qFriend μ s ∧ (∀ i : Fin m, 0 ≤ μ i) ↔
      IsStarReducedFeasible π qFriend μ s := by
  constructor
  · rintro ⟨⟨hU, hLo, hc, hd, he, hf, hg⟩, hμ⟩
    refine ⟨hμ, fun i ↦ ?_, fun i ↦ ?_, ?_,
      (starSdpUpperMat_posSemidef_and_lowerMat_posSemidef_iff hπ μ s).mp ⟨hU, hLo⟩, fun i ↦ ?_⟩
    · linarith [he i]
    · linarith [hf i]
    · linarith
    · rw [abs_le]; constructor <;> linarith [hc i, hd i]
  · intro hred
    exact ⟨hred.to_isStarSdpFeasible hπ, ((isStarReducedFeasible_def _ _ _ _).mp hred).1⟩

/-- Under `0 ≤ μ`, `IsStarSdpFeasible` is equivalent to `IsStarReducedFeasible`. -/
theorem isStarSdpFeasible_iff_isStarReducedFeasible {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    (hπ : IsPositiveDist π) {qFriend μ : Fin m → ℝ} (hμ : ∀ i : Fin m, 0 ≤ μ i) (s : ℝ) :
    IsStarSdpFeasible π qFriend μ s ↔ IsStarReducedFeasible π qFriend μ s := by
  rw [← isStarSdpFeasible_and_nonneg_iff_isStarReducedFeasible hπ qFriend μ s]
  exact ⟨fun h ↦ ⟨h, hμ⟩, fun h ↦ h.1⟩

/-! ### Dual SDP, Weak Duality, and Complementary Slackness
(`eq:Eq201801272673`, `eq:Eq20171114938`) -/

/-- Dual SDP variables $\boldsymbol{Z} = [\boldsymbol{Z}_1^T, \dots, \boldsymbol{Z}_7^T]^T$
parameterized by coefficients $a, b, c, d, e, f \in \mathbb{R}^m$ and $g \in \mathbb{R}$. -/
@[ext]
structure StarDualVar (m : ℕ) where
  /-- Coefficients $a_i$ of $\boldsymbol{Z}_1 = \sum_i a_i \boldsymbol{v}_i^*$. -/
  a : Fin m → ℝ
  /-- Coefficients $b_i$ of $\boldsymbol{Z}_2 = \sum_i b_i \boldsymbol{v}_i^*$. -/
  b : Fin m → ℝ
  /-- Coefficients $c_i$ of $\boldsymbol{Z}_3 = \sum_i c_i \boldsymbol{e}_i$. -/
  c : Fin m → ℝ
  /-- Coefficients $d_i$ of $\boldsymbol{Z}_4 = \sum_i d_i \boldsymbol{e}_i$. -/
  d : Fin m → ℝ
  /-- Coefficients $e_i$ of $\boldsymbol{Z}_5 = \sum_i e_i \boldsymbol{e}_i$. -/
  e : Fin m → ℝ
  /-- Coefficients $f_i$ of $\boldsymbol{Z}_6 = \sum_i f_i \boldsymbol{e}_i$. -/
  f : Fin m → ℝ
  /-- Scalar component $g = \boldsymbol{Z}_7$. -/
  g : ℝ

/-- First dual vector block $\boldsymbol{Z}_1 = \sum_{i=1}^m a_i \boldsymbol{v}_i^*$. -/
noncomputable def dualZ1 {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (Z : StarDualVar m) :
    Fin (m + 1) → ℝ :=
  ∑ i : Fin m, Z.a i • vStar π i

/-- Definitional formula for `dualZ1`. -/
theorem dualZ1_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (Z : StarDualVar m) :
    dualZ1 π Z = ∑ i : Fin m, Z.a i • vStar π i := by rfl

/-- Second dual vector block $\boldsymbol{Z}_2 = \sum_{i=1}^m b_i \boldsymbol{v}_i^*$. -/
noncomputable def dualZ2 {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (Z : StarDualVar m) :
    Fin (m + 1) → ℝ :=
  ∑ i : Fin m, Z.b i • vStar π i

/-- Definitional formula for `dualZ2`. -/
theorem dualZ2_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (Z : StarDualVar m) :
    dualZ2 π Z = ∑ i : Fin m, Z.b i • vStar π i := by rfl

/-- Diagonal entry of $\boldsymbol{D}_1$:
$q_{2i-1,2i}(\pi_{2i-1} + \pi_{2i})/(\pi_{2i-1}\pi_{2i}) - 1$. -/
noncomputable def dualObjConst {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  qFriend i * (π (bladeLeft i) + π (bladeRight i)) / (π (bladeLeft i) * π (bladeRight i)) - 1

/-- Definitional formula for `dualObjConst`. -/
theorem dualObjConst_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend : Fin m → ℝ) (i : Fin m) :
    dualObjConst π qFriend i = qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
      (π (bladeLeft i) * π (bladeRight i)) - 1 := by rfl

/-- Every basis vector $\boldsymbol{v}_i^*$ lies in the kernel of the stationary projector
$\widetilde{\boldsymbol{J}}$ (`projJ (starEquilibria π)`). -/
theorem projJ_mulVec_vStar {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (i : Fin m) : projJ (starEquilibria π) *ᵥ vStar π i = 0 := by
  have hsum : (∑ v : Fin (m + 1), Real.sqrt (starEquilibria π v) * vStar π i v) = 0 := by
    rw [Fin.sum_univ_succ, starEquilibria_zero, vStar_apply_zero, mul_comm,
      starSqrtRatio_mul_sqrt_center hπ i]
    have hsucc : (∑ j : Fin m, Real.sqrt (starEquilibria π j.succ) * vStar π i j.succ) =
        -Real.sqrt (π (bladeLeft i) + π (bladeRight i)) := by
      rw [Finset.sum_eq_single i]
      · simp [starEquilibria_succ]
      · intro j _ hji
        simp [vStar_apply_succ, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsucc, add_neg_cancel]
  ext u
  simp only [mulVec, dotProduct, projJ_apply, Pi.zero_apply]
  calc
    ∑ v : Fin (m + 1), (Real.sqrt (starEquilibria π u) * Real.sqrt (starEquilibria π v) /
          ∑ k : Fin (m + 1), starEquilibria π k) * vStar π i v =
        (Real.sqrt (starEquilibria π u) / ∑ k : Fin (m + 1), starEquilibria π k) *
          ∑ v : Fin (m + 1), Real.sqrt (starEquilibria π v) * vStar π i v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = 0 := by rw [hsum, mul_zero]

/-- $\widetilde{\boldsymbol{J}} \boldsymbol{Z}_1 = 0$. -/
theorem projJ_mulVec_dualZ1 {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (Z : StarDualVar m) : projJ (starEquilibria π) *ᵥ dualZ1 π Z = 0 := by
  rw [dualZ1_def, mulVec_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mulVec_smul, projJ_mulVec_vStar hπ i, smul_zero]

/-- $\widetilde{\boldsymbol{J}} \boldsymbol{Z}_2 = 0$. -/
theorem projJ_mulVec_dualZ2 {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (Z : StarDualVar m) : projJ (starEquilibria π) *ᵥ dualZ2 π Z = 0 := by
  rw [dualZ2_def, mulVec_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mulVec_smul, projJ_mulVec_vStar hπ i, smul_zero]

/-- Dual SDP feasibility (`eq:Eq201801272673`, `eq:Eq20171114916`): normalization
$\mathrm{Tr}[\boldsymbol{F}_s \boldsymbol{Z}\boldsymbol{Z}^T] = 1$ and trace equations
$\mathrm{Tr}[\boldsymbol{F}_i \boldsymbol{Z}\boldsymbol{Z}^T] = 0$ for $i = 1, \dots, m$. -/
def IsStarDualFeasible {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (Z : StarDualVar m) : Prop :=
  (dotProduct (dualZ1 π Z) (dualZ1 π Z) + dotProduct (dualZ2 π Z) (dualZ2 π Z) +
      (∑ i : Fin m, Z.c i ^ 2) + (∑ i : Fin m, Z.d i ^ 2) = 1) ∧
    ∀ i : Fin m,
      (dotProduct (vStar π i) (dualZ1 π Z)) ^ 2 - (dotProduct (vStar π i) (dualZ2 π Z)) ^ 2 +
        Z.c i ^ 2 - Z.d i ^ 2 - Z.e i ^ 2 - Z.f i ^ 2 - (Z.g * starSqrtRatio π i) ^ 2 = 0

/-- Unfolding lemma for `IsStarDualFeasible`. -/
theorem isStarDualFeasible_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (Z : StarDualVar m) :
    IsStarDualFeasible π Z ↔
      (dotProduct (dualZ1 π Z) (dualZ1 π Z) + dotProduct (dualZ2 π Z) (dualZ2 π Z) +
          (∑ i : Fin m, Z.c i ^ 2) + (∑ i : Fin m, Z.d i ^ 2) = 1) ∧
        ∀ i : Fin m,
          (dotProduct (vStar π i) (dualZ1 π Z)) ^ 2 - (dotProduct (vStar π i) (dualZ2 π Z)) ^ 2 +
            Z.c i ^ 2 - Z.d i ^ 2 - Z.e i ^ 2 - Z.f i ^ 2 -
            (Z.g * starSqrtRatio π i) ^ 2 = 0 := Iff.rfl

/-- Dual objective $-\mathrm{Tr}[\boldsymbol{F}_0 \boldsymbol{Z}\boldsymbol{Z}^T]$ in
`eq:Eq201801272673` (using the normalized projector $\widetilde{\boldsymbol{J}}$). -/
noncomputable def starDualObj {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend : Fin m → ℝ)
    (Z : StarDualVar m) : ℝ :=
  dotProduct (dualZ1 π Z) (dualZ1 π Z) - dotProduct (dualZ2 π Z) (dualZ2 π Z) -
    (∑ i : Fin m, dualObjConst π qFriend i * Z.c i ^ 2) +
    (∑ i : Fin m, dualObjConst π qFriend i * Z.d i ^ 2) -
    (∑ i : Fin m, (1 - qFriend i / π (bladeLeft i)) * Z.e i ^ 2) -
    (∑ i : Fin m, (1 - qFriend i / π (bladeRight i)) * Z.f i ^ 2) -
    Z.g ^ 2

/-- Definitional formula for `starDualObj`. -/
theorem starDualObj_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend : Fin m → ℝ)
    (Z : StarDualVar m) : starDualObj π qFriend Z =
      dotProduct (dualZ1 π Z) (dualZ1 π Z) - dotProduct (dualZ2 π Z) (dualZ2 π Z) -
        (∑ i : Fin m, dualObjConst π qFriend i * Z.c i ^ 2) +
        (∑ i : Fin m, dualObjConst π qFriend i * Z.d i ^ 2) -
        (∑ i : Fin m, (1 - qFriend i / π (bladeLeft i)) * Z.e i ^ 2) -
        (∑ i : Fin m, (1 - qFriend i / π (bladeRight i)) * Z.f i ^ 2) -
        Z.g ^ 2 := by rfl

private theorem dotProduct_sum_smul_vecMulVec {n : Type*} [Fintype n] {m : ℕ} (μ : Fin m → ℝ)
    (v : Fin m → n → ℝ) (z : n → ℝ) :
    dotProduct z ((∑ i : Fin m, μ i • Matrix.vecMulVec (v i) (v i)) *ᵥ z) =
      ∑ i : Fin m, μ i * (dotProduct (v i) z) ^ 2 := by
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, Matrix.vecMulVec_apply]
  calc
    ∑ x : n, z x * ∑ y : n, v i x * v i y * z y =
        ∑ x : n, (z x * v i x) * ∑ y : n, v i y * z y := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = (∑ x : n, z x * v i x) * (∑ y : n, v i y * z y) := (Finset.sum_mul _ _ _).symm
    _ = (∑ y : n, v i y * z y) ^ 2 := by
      rw [sq]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Exact primal-dual gap identity for any `IsStarDualFeasible` dual point `Z`:
$s - \mathrm{starDualObj}(\pi, q_{\mathrm{friend}}, Z)$ equals the sum of the primal-dual
complementary products. -/
theorem starSdp_duality_gap_eq {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (qFriend μ : Fin m → ℝ) (s : ℝ) {Z : StarDualVar m} (hdual : IsStarDualFeasible π Z) :
    s - starDualObj π qFriend Z =
      dotProduct (dualZ1 π Z) (starSdpUpperMat π μ s *ᵥ dualZ1 π Z) +
        dotProduct (dualZ2 π Z) (starSdpLowerMat π μ s *ᵥ dualZ2 π Z) +
        (∑ i : Fin m,
          ((s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
              (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 +
            (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
              (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 +
            (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 +
            (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2)) +
        (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) * Z.g ^ 2 := by
  have hq1 : dotProduct (dualZ1 π Z) (starSdpUpperMat π μ s *ᵥ dualZ1 π Z) =
      (s - 1) * dotProduct (dualZ1 π Z) (dualZ1 π Z) +
        ∑ i : Fin m, μ i * (dotProduct (vStar π i) (dualZ1 π Z)) ^ 2 := by
    rw [starSdpUpperMat_def, add_mulVec, add_mulVec, smul_mulVec, one_mulVec,
      projJ_mulVec_dualZ1 hπ Z, add_zero, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_sum_smul_vecMulVec]
  have hq2 : dotProduct (dualZ2 π Z) (starSdpLowerMat π μ s *ᵥ dualZ2 π Z) =
      (s + 1) * dotProduct (dualZ2 π Z) (dualZ2 π Z) -
        ∑ i : Fin m, μ i * (dotProduct (vStar π i) (dualZ2 π Z)) ^ 2 := by
    rw [starSdpLowerMat_def, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
      projJ_mulVec_dualZ2 hπ Z, sub_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_sum_smul_vecMulVec]
  rcases (isStarDualFeasible_def π Z).mp hdual with ⟨hnorm, htr⟩
  have hμsum : ∑ i : Fin m, μ i *
      ((dotProduct (vStar π i) (dualZ1 π Z)) ^ 2 - (dotProduct (vStar π i) (dualZ2 π Z)) ^ 2 +
        Z.c i ^ 2 - Z.d i ^ 2 - Z.e i ^ 2 - Z.f i ^ 2 - (Z.g * starSqrtRatio π i) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [htr i, mul_zero]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hμsum
  have hs : s * (dotProduct (dualZ1 π Z) (dualZ1 π Z) + dotProduct (dualZ2 π Z) (dualZ2 π Z) +
      (∑ i : Fin m, Z.c i ^ 2) + (∑ i : Fin m, Z.d i ^ 2)) = s := by
    rw [hnorm, mul_one]
  rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum] at hs
  rw [hq1, hq2, starDualObj_def]
  simp only [dualObjConst_def]
  have hsplit : ∀ i : Fin m,
      (s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
          (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 =
        s * Z.c i ^ 2 + μ i * Z.c i ^ 2 +
          (qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i)) - 1) * Z.c i ^ 2 := fun _ ↦ by ring
  have hsplit_d : ∀ i : Fin m,
      (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
          (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 =
        s * Z.d i ^ 2 - μ i * Z.d i ^ 2 -
          (qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i)) - 1) * Z.d i ^ 2 := fun _ ↦ by ring
  have hsplit_e : ∀ i : Fin m,
      (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 =
        (1 - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 - μ i * Z.e i ^ 2 := fun _ ↦ by ring
  have hsplit_f : ∀ i : Fin m,
      (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2 =
        (1 - qFriend i / π (bladeRight i)) * Z.f i ^ 2 - μ i * Z.f i ^ 2 := fun _ ↦ by ring
  have hg_eq : (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) * Z.g ^ 2 =
      Z.g ^ 2 - ∑ i : Fin m, μ i * (Z.g * starSqrtRatio π i) ^ 2 := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hsplit, hsplit_d, hsplit_e, hsplit_f, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [hs, hμsum, hg_eq]

/-- **Weak Duality (`eq:Eq201801272653` / `eq:Eq201801272673`)**: every dual feasible value is at
most every primal feasible objective $s$. -/
theorem starSdp_weak_duality {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {qFriend μ : Fin m → ℝ} {s : ℝ} (hprim : IsStarSdpFeasible π qFriend μ s)
    {Z : StarDualVar m} (hdual : IsStarDualFeasible π Z) :
    starDualObj π qFriend Z ≤ s := by
  rcases (isStarSdpFeasible_def π qFriend μ s).mp hprim with ⟨hU, hLo, hc, hd, he, hf, hg⟩
  have hgap := starSdp_duality_gap_eq hπ qFriend μ s hdual
  have h1 : 0 ≤ dotProduct (dualZ1 π Z) (starSdpUpperMat π μ s *ᵥ dualZ1 π Z) := by
    simpa [star_trivial] using hU.dotProduct_mulVec_nonneg (dualZ1 π Z)
  have h2 : 0 ≤ dotProduct (dualZ2 π Z) (starSdpLowerMat π μ s *ᵥ dualZ2 π Z) := by
    simpa [star_trivial] using hLo.dotProduct_mulVec_nonneg (dualZ2 π Z)
  have h3 : 0 ≤ ∑ i : Fin m,
      ((s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
          (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 +
        (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
          (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 +
        (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 +
        (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ by
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (hc i) (sq_nonneg _))
        (mul_nonneg (hd i) (sq_nonneg _))) (mul_nonneg (he i) (sq_nonneg _)))
        (mul_nonneg (hf i) (sq_nonneg _))
  have h4 : 0 ≤ (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) * Z.g ^ 2 :=
    mul_nonneg hg (sq_nonneg _)
  linarith

/-- Complementary slackness / KKT conditions (`eq:Eq20171114938a`–`g`, correcting the subscript
typo $\mu_i \mapsto \mu_j$ inside the sum in `eq:Eq20171114938b`). -/
def SatisfiesStarKkt {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend μ : Fin m → ℝ) (s : ℝ)
    (Z : StarDualVar m) : Prop :=
  (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
        ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z = 0) ∧
    (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
        ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z = 0) ∧
    (∀ i : Fin m, Z.c i * (s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
        (π (bladeLeft i) * π (bladeRight i))) = 0) ∧
    (∀ i : Fin m, Z.d i * (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
        (π (bladeLeft i) * π (bladeRight i))) = 0) ∧
    (∀ i : Fin m, Z.e i * (1 - μ i - qFriend i / π (bladeLeft i)) = 0) ∧
    (∀ i : Fin m, Z.f i * (1 - μ i - qFriend i / π (bladeRight i)) = 0) ∧
    Z.g * (1 - ∑ j : Fin m, μ j * (starSqrtRatio π j) ^ 2) = 0

/-- Unfolding lemma for `SatisfiesStarKkt`. -/
theorem satisfiesStarKkt_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend μ : Fin m → ℝ) (s : ℝ)
    (Z : StarDualVar m) : SatisfiesStarKkt π qFriend μ s Z ↔
      (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
            ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z = 0) ∧
        (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
            ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z = 0) ∧
        (∀ i : Fin m, Z.c i * (s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) = 0) ∧
        (∀ i : Fin m, Z.d i * (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) = 0) ∧
        (∀ i : Fin m, Z.e i * (1 - μ i - qFriend i / π (bladeLeft i)) = 0) ∧
        (∀ i : Fin m, Z.f i * (1 - μ i - qFriend i / π (bladeRight i)) = 0) ∧
        Z.g * (1 - ∑ j : Fin m, μ j * (starSqrtRatio π j) ^ 2) = 0 := Iff.rfl

private theorem eq_zero_of_mul_sq_eq_zero {a x : ℝ} (h : a * x ^ 2 = 0) : x * a = 0 := by
  rcases mul_eq_zero.mp h with ha | hx
  · rw [ha, mul_zero]
  · rw [sq_eq_zero_iff.mp hx, zero_mul]

/-- **Complementary Slackness Equivalence**: for primal-feasible $(\mu, s)$ and dual-feasible
$\boldsymbol{Z}$, zero duality gap $\mathrm{starDualObj}(\pi, q_{\mathrm{friend}}, \boldsymbol{Z})
= s$ holds if and only if the KKT conditions (`eq:Eq20171114938`) hold. -/
theorem starSdp_eq_dualObj_iff_kkt {m : ℕ} {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {qFriend μ : Fin m → ℝ} {s : ℝ} (hprim : IsStarSdpFeasible π qFriend μ s)
    {Z : StarDualVar m} (hdual : IsStarDualFeasible π Z) :
    starDualObj π qFriend Z = s ↔ SatisfiesStarKkt π qFriend μ s Z := by
  rcases (isStarSdpFeasible_def π qFriend μ s).mp hprim with ⟨hU, hLo, hc, hd, he, hf, hg⟩
  have hgap := starSdp_duality_gap_eq hπ qFriend μ s hdual
  constructor
  · intro heq
    have hzero : dotProduct (dualZ1 π Z) (starSdpUpperMat π μ s *ᵥ dualZ1 π Z) +
        dotProduct (dualZ2 π Z) (starSdpLowerMat π μ s *ᵥ dualZ2 π Z) +
        (∑ i : Fin m,
          ((s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
              (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 +
            (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
              (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 +
            (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 +
            (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2)) +
        (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) * Z.g ^ 2 = 0 := by
      linarith
    have h1nn : 0 ≤ dotProduct (dualZ1 π Z) (starSdpUpperMat π μ s *ᵥ dualZ1 π Z) := by
      simpa [star_trivial] using hU.dotProduct_mulVec_nonneg (dualZ1 π Z)
    have h2nn : 0 ≤ dotProduct (dualZ2 π Z) (starSdpLowerMat π μ s *ᵥ dualZ2 π Z) := by
      simpa [star_trivial] using hLo.dotProduct_mulVec_nonneg (dualZ2 π Z)
    have h3nn : 0 ≤ ∑ i : Fin m,
        ((s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 +
          (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 +
          (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 +
          (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2) :=
      Finset.sum_nonneg fun i _ ↦
        add_nonneg (add_nonneg (add_nonneg (mul_nonneg (hc i) (sq_nonneg _))
          (mul_nonneg (hd i) (sq_nonneg _))) (mul_nonneg (he i) (sq_nonneg _)))
          (mul_nonneg (hf i) (sq_nonneg _))
    have h4nn : 0 ≤ (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) * Z.g ^ 2 :=
      mul_nonneg hg (sq_nonneg _)
    have h1z : dotProduct (dualZ1 π Z) (starSdpUpperMat π μ s *ᵥ dualZ1 π Z) = 0 := by linarith
    have h2z : dotProduct (dualZ2 π Z) (starSdpLowerMat π μ s *ᵥ dualZ2 π Z) = 0 := by linarith
    have h3z : ∑ i : Fin m,
        ((s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 +
          (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 +
          (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 +
          (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2) = 0 := by linarith
    have h4z : (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) * Z.g ^ 2 = 0 := by linarith
    have hk1 : (((s - 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) +
        ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ1 π Z) = 0 := by
      have hm := mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hU h1z
      rwa [starSdpUpperMat_def, add_mulVec, projJ_mulVec_dualZ1 hπ Z, add_zero] at hm
    have hk2 : (((s + 1) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
        ∑ j : Fin m, μ j • Matrix.vecMulVec (vStar π j) (vStar π j)) *ᵥ dualZ2 π Z) = 0 := by
      have hm := mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hLo h2z
      rwa [starSdpLowerMat_def, sub_mulVec, projJ_mulVec_dualZ2 hπ Z, sub_zero] at hm
    have hterm : ∀ i : Fin m,
        (s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 +
          (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 +
          (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 +
          (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        add_nonneg (add_nonneg (add_nonneg (mul_nonneg (hc j) (sq_nonneg _))
          (mul_nonneg (hd j) (sq_nonneg _))) (mul_nonneg (he j) (sq_nonneg _)))
          (mul_nonneg (hf j) (sq_nonneg _))).mp h3z i (Finset.mem_univ i)
    refine ⟨hk1, hk2, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
      eq_zero_of_mul_sq_eq_zero h4z⟩
    · have hi := hterm i
      have hc0 := mul_nonneg (hc i) (sq_nonneg (Z.c i))
      have hd0 := mul_nonneg (hd i) (sq_nonneg (Z.d i))
      have he0 := mul_nonneg (he i) (sq_nonneg (Z.e i))
      have hf0 := mul_nonneg (hf i) (sq_nonneg (Z.f i))
      exact eq_zero_of_mul_sq_eq_zero (by linarith)
    · have hi := hterm i
      have hc0 := mul_nonneg (hc i) (sq_nonneg (Z.c i))
      have hd0 := mul_nonneg (hd i) (sq_nonneg (Z.d i))
      have he0 := mul_nonneg (he i) (sq_nonneg (Z.e i))
      have hf0 := mul_nonneg (hf i) (sq_nonneg (Z.f i))
      exact eq_zero_of_mul_sq_eq_zero (by linarith)
    · have hi := hterm i
      have hc0 := mul_nonneg (hc i) (sq_nonneg (Z.c i))
      have hd0 := mul_nonneg (hd i) (sq_nonneg (Z.d i))
      have he0 := mul_nonneg (he i) (sq_nonneg (Z.e i))
      have hf0 := mul_nonneg (hf i) (sq_nonneg (Z.f i))
      exact eq_zero_of_mul_sq_eq_zero (by linarith)
    · have hi := hterm i
      have hc0 := mul_nonneg (hc i) (sq_nonneg (Z.c i))
      have hd0 := mul_nonneg (hd i) (sq_nonneg (Z.d i))
      have he0 := mul_nonneg (he i) (sq_nonneg (Z.e i))
      have hf0 := mul_nonneg (hf i) (sq_nonneg (Z.f i))
      exact eq_zero_of_mul_sq_eq_zero (by linarith)
  · rintro ⟨hk1, hk2, hkc, hkd, hke, hkf, hkg⟩
    have hm1 : starSdpUpperMat π μ s *ᵥ dualZ1 π Z = 0 := by
      rw [starSdpUpperMat_def, add_mulVec, projJ_mulVec_dualZ1 hπ Z, hk1, add_zero]
    have hm2 : starSdpLowerMat π μ s *ᵥ dualZ2 π Z = 0 := by
      rw [starSdpLowerMat_def, sub_mulVec, projJ_mulVec_dualZ2 hπ Z, hk2, sub_zero]
    have hsum : (∑ i : Fin m,
        ((s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 +
          (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 +
          (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 +
          (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h1 : (s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.c i ^ 2 =
            Z.c i * (Z.c i * (s - 1 + μ i + qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
              (π (bladeLeft i) * π (bladeRight i)))) := by ring
        have h2 : (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
            (π (bladeLeft i) * π (bladeRight i))) * Z.d i ^ 2 =
            Z.d i * (Z.d i * (s + 1 - μ i - qFriend i * (π (bladeLeft i) + π (bladeRight i)) /
              (π (bladeLeft i) * π (bladeRight i)))) := by ring
        have h3 : (1 - μ i - qFriend i / π (bladeLeft i)) * Z.e i ^ 2 =
            Z.e i * (Z.e i * (1 - μ i - qFriend i / π (bladeLeft i))) := by ring
        have h4 : (1 - μ i - qFriend i / π (bladeRight i)) * Z.f i ^ 2 =
            Z.f i * (Z.f i * (1 - μ i - qFriend i / π (bladeRight i))) := by ring
        rw [h1, h2, h3, h4, hkc i, hkd i, hke i, hkf i]
        ring
    have hg0 : (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) * Z.g ^ 2 = 0 := by
      calc (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2) * Z.g ^ 2 =
            Z.g * (Z.g * (1 - ∑ i : Fin m, μ i * (starSqrtRatio π i) ^ 2)) := by ring
        _ = 0 := by rw [hkg, mul_zero]
    rw [hm1, hm2, dotProduct_zero, dotProduct_zero, hsum, hg0] at hgap
    linarith

end Papers.arxiv_2501_02117
