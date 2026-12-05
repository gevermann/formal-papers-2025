module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05181.DGapProperties
public import Papers.arxiv_2503_05181.DGapSecondOrder
public import Papers.arxiv_2503_05181.LC1Optimality

/-!
# Asymptotic Convergence of the D-Gap Penalty Method

Formalization of Section IV (*Convergence Analysis*) of Kangyu Lin and Toshiyuki Ohtsuka,
*"A Gap Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
Convergence Analysis"* (`arXiv:2503.05181`), proved under standard Lean axioms:

- `limitPoint_isFeasible` (`Lemma 1`, Section IV.A): feasibility of limit points `z̄` of
  stationary points `{z^k}` of `P_{gap}(μ^k)` as `μ^k → +∞`.
- `gapMultLam`, `gapMultEta`, `limitPoint_clarke_multipliers`, `limitPoint_isClarkeStationary`
  (`Theorem 2`, Section IV.B): boundedness of the induced multiplier sequence `(u^k, v^k, w^k)`
  and Clarke stationarity of `z̄` under `MPCC-LICQ`.
- `limitPoint_isStronglyStationary` (`Theorem 3`, Section IV.C): strong stationarity of `z̄`
  under `MPCC-LICQ`, `ULSC`, and the second-order necessary condition of `P_{gap}(μ^k)`.

## Main declarations

- `Papers.«arxiv-2503.05181».limitPoint_isFeasible`
- `Papers.«arxiv-2503.05181».limitPoint_clarke_multipliers`
- `Papers.«arxiv-2503.05181».limitPoint_isClarkeStationary`
- `Papers.«arxiv-2503.05181».limitPoint_isStronglyStationary`

## Source correspondence

- `root.tex`, Lemma 1 (`lemma: feasibility of limit point`): `limitPoint_isFeasible`.
- `root.tex`, Theorem 2 (`theorem: Clarke stationarity of limit point`):
  `gapMultLam`, `gapMultEta`, `limitPoint_clarke_multipliers`, `limitPoint_isClarkeStationary`.
- `root.tex`, Theorem 3 (`theorem: strong stationarity of limit point`):
  `limitPoint_isStronglyStationary`.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2503_05181

/-! ### 1. Feasibility of Limit Points (Lemma 1) -/

section FeasibilityLimit

/-- **Feasibility of limit points** (`Lemma 1`, `root.tex`, eqs. `(29)`–`(30)`):
if `0 < a < b`, `μ^k → +∞`, `z^k` satisfies `h(z^k) = 0` and the boundedness assumption
`|J(z^k) + μ^k φ^{ab}(z^k)| ≤ M`, and `zBar` is a limit point of `{z^k}` at which `J` and `h`
are continuous, then `zBar` is feasible for `P`. -/
theorem limitPoint_isFeasible {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hfeas_gap : ∀ k, P.h (z k) = 0)
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ_cont : ContinuousAt P.J zBar)
    (hh_cont : ContinuousAt P.h zBar) :
    P.IsFeasible zBar := by
  have hb : 0 < b := lt_trans ha hab
  refine ⟨?_, ?_⟩
  · have hlim1 : Tendsto (fun k ↦ P.h (z (φ k))) atTop (𝓝 (P.h zBar)) :=
      hh_cont.tendsto.comp hz_sub
    have hlim2 : Tendsto (fun k ↦ P.h (z (φ k))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hfeas_gap (φ k)).symm
    exact tendsto_nhds_unique hlim1 hlim2
  · obtain ⟨M, hM⟩ := hbdd
    have hgap_tend0 : Tendsto (fun k ↦ dGap a b (z (φ k)).2.1 (z (φ k)).2.2) atTop (𝓝 0) := by
      have hμ_sub : Tendsto (fun k ↦ μ (φ k)) atTop atTop :=
        hμ_tend.comp hφ.tendsto_atTop
      have hJ_sub : Tendsto (fun k ↦ P.J (z (φ k))) atTop (𝓝 (P.J zBar)) :=
        hJ_cont.tendsto.comp hz_sub
      have hev_J : ∀ᶠ k in atTop, P.J zBar - 1 < P.J (z (φ k)) :=
        hJ_sub.eventually (Ioi_mem_nhds (sub_one_lt _))
      have hupper : Tendsto (fun k ↦ (M + (1 - P.J zBar)) / μ (φ k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hμ_sub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun k ↦ dGap_nonneg ha hab _ _) ?_
      filter_upwards [hev_J] with k hkJ
      rw [le_div_iff₀ (hμ_pos (φ k))]
      have h1 := (abs_le.mp (hM (φ k))).2
      linarith
    have hgap_cont : Continuous
        (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦ dGap a b p.1 p.2) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (hasFDerivAt_dGap ha.ne' hb.ne' p).differentiableAt.continuousAt
    have hpair_tend : Tendsto (fun k ↦ ((z (φ k)).2.1, (z (φ k)).2.2)) atTop
        (𝓝 (zBar.2.1, zBar.2.2)) :=
      continuous_snd.continuousAt.tendsto.comp hz_sub
    have hgap_lim := hgap_cont.continuousAt.tendsto.comp hpair_tend
    have hzero : dGap a b zBar.2.1 zBar.2.2 = 0 := tendsto_nhds_unique hgap_lim hgap_tend0
    exact (dGap_eq_zero_iff_isComplementarity ha hab _ _).mp hzero

end FeasibilityLimit

/-! ### 2. Induced Multiplier Sequences and Clarke Stationarity (Theorem 2) -/

section ClarkeLimit

/-- Induced `λ`-multiplier `v^k_i = -μ^k ∂_{λ_i} δ^{ab}(λ^k_i, η^k_i)` (`root.tex`, eq. `(37)`). -/
noncomputable def gapMultLam {nx nLam : ℕ} (a b μ : ℝ) (z : MPCCPoint nx nLam) :
    EuclideanSpace ℝ (Fin nLam) :=
  WithLp.toLp 2 fun i : Fin nLam ↦ -μ * scalarDGapGradLam a b (z.2.1 i) (z.2.2 i)

/-- Induced `η`-multiplier `w^k_i = -μ^k ∂_{η_i} δ^{ab}(λ^k_i, η^k_i)` (`root.tex`, eq. `(37)`). -/
noncomputable def gapMultEta {nx nLam : ℕ} (a b μ : ℝ) (z : MPCCPoint nx nLam) :
    EuclideanSpace ℝ (Fin nLam) :=
  WithLp.toLp 2 fun i : Fin nLam ↦ -μ * scalarDGapGradEta a b (z.2.1 i) (z.2.2 i)

@[simp] theorem gapMultLam_apply {nx nLam : ℕ} (a b μ : ℝ) (z : MPCCPoint nx nLam) (i : Fin nLam) :
    gapMultLam a b μ z i = -μ * scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) := by
  unfold gapMultLam; rfl

@[simp] theorem gapMultEta_apply {nx nLam : ℕ} (a b μ : ℝ) (z : MPCCPoint nx nLam) (i : Fin nLam) :
    gapMultEta a b μ z i = -μ * scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) := by
  unfold gapMultEta; rfl

private lemma fderiv_dGap_mpcc {nx nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (z : MPCCPoint nx nLam) :
    fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) z =
      ∑ i : Fin nLam,
        (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord i +
          scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord i) := by
  let projLamEta : MPCCPoint nx nLam →L[ℝ]
      EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
      (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))
  have hd_comp : HasFDerivAt (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2)
      ((∑ i : Fin nLam,
        (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (coordPairCLM i)).comp projLamEta) z :=
    (hasFDerivAt_dGap ha hb z.2).comp z projLamEta.hasFDerivAt
  rw [hd_comp.fderiv]
  refine ContinuousLinearMap.ext fun d ↦ ?_
  simp [projLamEta, projLamCoord_apply, projEtaCoord_apply, coordPairCLM_apply]

private lemma gap_stationarity_eq_weak_form {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b μ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {z : MPCCPoint nx nLam}
    {u : EuclideanSpace ℝ (Fin nh)}
    (hstat : fderiv ℝ (fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2) z +
      (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) = 0)
    (hJ : DifferentiableAt ℝ P.J z) :
    fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
      (∑ i : Fin nLam, gapMultLam a b μ z i • projLamCoord i) -
      (∑ i : Fin nLam, gapMultEta a b μ z i • projEtaCoord i) = 0 := by
  have hpen_diff : DifferentiableAt ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) z := by
    let projLamEta : MPCCPoint nx nLam →L[ℝ]
        EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) :=
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
        (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))
    exact ((hasFDerivAt_dGap ha hb z.2).differentiableAt).comp z projLamEta.differentiableAt
  have hfd_add : fderiv ℝ (fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2) z =
      fderiv ℝ P.J z + μ • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) z := by
    rw [fderiv_fun_add hJ (hpen_diff.const_mul μ), fderiv_const_mul hpen_diff]
  rw [hfd_add, fderiv_dGap_mpcc ha hb z] at hstat
  have hsum_v : (∑ i : Fin nLam, gapMultLam a b μ z i • projLamCoord (nx := nx) i) =
      -(μ • ∑ i : Fin nLam,
        scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord (nx := nx) i) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gapMultLam_apply, neg_mul,
      neg_smul (μ * scalarDGapGradLam a b (z.2.1 i) (z.2.2 i)) (projLamCoord i),
      mul_smul μ (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i)) (projLamCoord i)]
  have hsum_w : (∑ i : Fin nLam, gapMultEta a b μ z i • projEtaCoord (nx := nx) i) =
      -(μ • ∑ i : Fin nLam,
        scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord (nx := nx) i) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gapMultEta_apply, neg_mul,
      neg_smul (μ * scalarDGapGradEta a b (z.2.1 i) (z.2.2 i)) (projEtaCoord i),
      mul_smul μ (scalarDGapGradEta a b (z.2.1 i) (z.2.2 i)) (projEtaCoord i)]
  rw [hsum_v, hsum_w, sub_neg_eq_add, sub_neg_eq_add]
  have hdist : μ • ∑ i : Fin nLam,
      (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord (nx := nx) i +
        scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord (nx := nx) i) =
      (μ • ∑ i : Fin nLam,
        scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord (nx := nx) i) +
      (μ • ∑ i : Fin nLam,
        scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord (nx := nx) i) := by
    rw [Finset.sum_add_distrib, smul_add]
  rw [hdist] at hstat
  calc fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) +
        (μ • ∑ i : Fin nLam, scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord i) +
        (μ • ∑ i : Fin nLam, scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord i)
      = fderiv ℝ P.J z +
          ((μ • ∑ i : Fin nLam, scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord i) +
            (μ • ∑ i : Fin nLam, scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord i)) +
          (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) := by abel
    _ = 0 := hstat

private lemma eventually_gapMultEta_eq_zero_of_mem_activeLambda {nx nLam : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (μ : ℕ → ℝ)
    {z : ℕ → MPCCPoint nx nLam} {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ}
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    {i : Fin nLam} (hi : i ∈ activeLambda zBar) :
    ∀ᶠ m in atTop, gapMultEta a b (μ (φ m)) (z (φ m)) i = 0 := by
  obtain ⟨hlam0, heta_pos⟩ := (mem_activeLambda_iff zBar i).mp hi
  have hb : 0 < b := lt_trans ha hab
  have hlam_tend : Tendsto (fun m ↦ (z (φ m)).2.1 i) atTop (𝓝 0) := by
    rw [← hlam0]
    exact (projLamCoord i).continuous.continuousAt.tendsto.comp hz_sub
  have heta_tend : Tendsto (fun m ↦ (z (φ m)).2.2 i) atTop (𝓝 (zBar.2.2 i)) :=
    (projEtaCoord i).continuous.continuousAt.tendsto.comp hz_sub
  have hba_tend : Tendsto (fun m ↦ (z (φ m)).2.2 i - b * (z (φ m)).2.1 i) atTop
      (𝓝 (zBar.2.2 i - b * 0)) :=
    heta_tend.sub (tendsto_const_nhds.mul hlam_tend)
  have haa_tend : Tendsto (fun m ↦ (z (φ m)).2.2 i - a * (z (φ m)).2.1 i) atTop
      (𝓝 (zBar.2.2 i - a * 0)) :=
    heta_tend.sub (tendsto_const_nhds.mul hlam_tend)
  simp only [mul_zero, sub_zero] at hba_tend haa_tend
  filter_upwards [hba_tend.eventually (Ioi_mem_nhds heta_pos),
    haa_tend.eventually (Ioi_mem_nhds heta_pos)] with m hbm ham
  simp only [gapMultEta_apply]
  exact neg_mul_scalarDGapGradEta_eq_zero_of_gt ha hab (sub_pos.mp hbm) (sub_pos.mp ham)

private lemma eventually_gapMultLam_eq_zero_of_mem_activeEta {nx nLam : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (μ : ℕ → ℝ)
    {z : ℕ → MPCCPoint nx nLam} {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ}
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    {i : Fin nLam} (hi : i ∈ activeEta zBar) :
    ∀ᶠ m in atTop, gapMultLam a b (μ (φ m)) (z (φ m)) i = 0 := by
  obtain ⟨hlam_pos, heta0⟩ := (mem_activeEta_iff zBar i).mp hi
  have hb : 0 < b := lt_trans ha hab
  have hlam_tend : Tendsto (fun m ↦ (z (φ m)).2.1 i) atTop (𝓝 (zBar.2.1 i)) :=
    (projLamCoord i).continuous.continuousAt.tendsto.comp hz_sub
  have heta_tend : Tendsto (fun m ↦ (z (φ m)).2.2 i) atTop (𝓝 0) := by
    rw [← heta0]
    exact (projEtaCoord i).continuous.continuousAt.tendsto.comp hz_sub
  have hba_tend : Tendsto (fun m ↦ b * (z (φ m)).2.1 i - (z (φ m)).2.2 i) atTop
      (𝓝 (b * zBar.2.1 i - 0)) :=
    (tendsto_const_nhds.mul hlam_tend).sub heta_tend
  have haa_tend : Tendsto (fun m ↦ a * (z (φ m)).2.1 i - (z (φ m)).2.2 i) atTop
      (𝓝 (a * zBar.2.1 i - 0)) :=
    (tendsto_const_nhds.mul hlam_tend).sub heta_tend
  simp only [sub_zero] at hba_tend haa_tend
  filter_upwards [hba_tend.eventually (Ioi_mem_nhds (mul_pos hb hlam_pos)),
    haa_tend.eventually (Ioi_mem_nhds (mul_pos ha hlam_pos))] with m hbm ham
  simp only [gapMultLam_apply]
  exact neg_mul_scalarDGapGradLam_eq_zero_of_lt (sub_pos.mp hbm) (sub_pos.mp ham)

private lemma exists_subseq_norm_tendsto_atTop {V : Type*} [NormedAddCommGroup V]
    (f : ℕ → V) (hunbdd : ¬ Bornology.IsBounded (Set.range f)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ n, 0 < ‖f (ψ n)‖) ∧
      Tendsto (fun n ↦ ‖f (ψ n)‖) atTop atTop := by
  have hex : ∀ R : ℝ, ∃ m : ℕ, R < ‖f m‖ := by
    intro R
    by_contra h
    push Not at h
    apply hunbdd
    rw [Metric.isBounded_iff_subset_ball (0 : V)]
    refine ⟨max R 0 + 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith [h m, le_max_left R 0, le_max_right R 0]
  have hex_after : ∀ (k₀ : ℕ) (R : ℝ), ∃ m : ℕ, k₀ < m ∧ R < ‖f m‖ := by
    intro k₀ R
    by_contra h
    push Not at h
    let S : Finset ℕ := Finset.range (k₀ + 1)
    have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k₀)⟩
    let R' : ℝ := max R (S.sup' hSne fun m ↦ ‖f m‖)
    obtain ⟨m, hm⟩ := hex R'
    rcases lt_or_ge k₀ m with hgt | hle
    · have := h m hgt
      linarith [le_max_left R (S.sup' hSne fun m ↦ ‖f m‖)]
    · have hmS : m ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have hle_sup := Finset.le_sup' (fun m ↦ ‖f m‖) hmS
      linarith [le_max_right R (S.sup' hSne fun m ↦ ‖f m‖)]
  let ψ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0))
    (fun n prev ↦ Classical.choose (hex_after prev (n + 1 : ℝ)))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hex_after (ψ n) (n + 1 : ℝ))).1
  have hψ_bound : ∀ n : ℕ, (n : ℝ) < ‖f (ψ n)‖ := by
    intro n
    cases n with
    | zero => simpa [ψ] using Classical.choose_spec (hex 0)
    | succ n =>
      have hspec := (Classical.choose_spec (hex_after (ψ n) (n + 1 : ℝ))).2
      push_cast
      exact hspec
  refine ⟨ψ, hψ_mono, fun n ↦ lt_of_le_of_lt (Nat.cast_nonneg n) (hψ_bound n), ?_⟩
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith [hψ_bound n]

private lemma eq_zero_of_licq_limit {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {zBar : MPCCPoint nx nLam} (hf : P.IsFeasible zBar) (hlicq : P.HasMPCCLICQ zBar)
    {u : EuclideanSpace ℝ (Fin nh)} {v w : EuclideanSpace ℝ (Fin nLam)}
    (hstat : (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zBar) -
      (∑ i : Fin nLam, v i • projLamCoord i) -
      (∑ i : Fin nLam, w i • projEtaCoord i) = 0)
    (hw : ∀ i ∈ activeLambda zBar, w i = 0)
    (hv : ∀ i ∈ activeEta zBar, v i = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  classical
  have hv_act : ∀ i : Fin nLam, i ∉ activeLambda zBar ∪ biactiveSet zBar → v i = 0 := by
    intro i hi
    rcases hf.2.mem_active_or_biactive i with h1 | h2 | h3
    · exact absurd (Finset.mem_union_left _ h1) hi
    · exact hv i h2
    · exact absurd (Finset.mem_union_right _ h3) hi
  have hw_act : ∀ i : Fin nLam, i ∉ activeEta zBar ∪ biactiveSet zBar → w i = 0 := by
    intro i hi
    rcases hf.2.mem_active_or_biactive i with h1 | h2 | h3
    · exact hw i h1
    · exact absurd (Finset.mem_union_left _ h2) hi
    · exact absurd (Finset.mem_union_right _ h3) hi
  let c : Fin nh ⊕
      ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
        {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar}) → ℝ :=
    Sum.elim (fun j ↦ u j) (Sum.elim (fun i ↦ -v i.1) (fun i ↦ -w i.1))
  have hsum_zero : ∑ k, c k •
      (Sum.elim (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) zBar)
        (Sum.elim
          (fun i : {i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ↦
            (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam)))
          (fun i : {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar} ↦
            (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))))) k = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr]
    have hv_sub : (∑ i : {i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar},
        (-v i.1) • (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))) =
        -(∑ i : Fin nLam, v i • projLamCoord i) := by
      rw [Finset.sum_coe_sort (activeLambda zBar ∪ biactiveSet zBar)
        (fun i ↦ (-v i) • projLamCoord i)]
      have hsub := Finset.sum_subset (f := fun i ↦ (-v i) • projLamCoord (nx := nx) i)
        (Finset.subset_univ (activeLambda zBar ∪ biactiveSet zBar))
        fun i _ hi ↦ by rw [hv_act i hi, neg_zero, zero_smul]
      rw [hsub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ neg_smul (v i) (projLamCoord i)
    have hw_sub : (∑ i : {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar},
        (-w i.1) • (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))) =
        -(∑ i : Fin nLam, w i • projEtaCoord i) := by
      rw [Finset.sum_coe_sort (activeEta zBar ∪ biactiveSet zBar)
        (fun i ↦ (-w i) • projEtaCoord i)]
      have hsub := Finset.sum_subset (f := fun i ↦ (-w i) • projEtaCoord (nx := nx) i)
        (Finset.subset_univ (activeEta zBar ∪ biactiveSet zBar))
        fun i _ hi ↦ by rw [hw_act i hi, neg_zero, zero_smul]
      rw [hsub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ neg_smul (w i) (projEtaCoord i)
    rw [hv_sub, hw_sub, ← sub_eq_add_neg, ← add_sub_assoc]
    exact hstat
  have hc_zero := Fintype.linearIndependent_iff.mp hlicq c hsum_zero
  refine ⟨?_, ?_, ?_⟩
  · ext j; exact hc_zero (Sum.inl j)
  · ext i
    by_cases hi : i ∈ activeLambda zBar ∪ biactiveSet zBar
    · exact neg_eq_zero.mp (hc_zero (Sum.inr (Sum.inl ⟨i, hi⟩)))
    · exact hv_act i hi
  · ext i
    by_cases hi : i ∈ activeEta zBar ∪ biactiveSet zBar
    · exact neg_eq_zero.mp (hc_zero (Sum.inr (Sum.inr ⟨i, hi⟩)))
    · exact hw_act i hi

private lemma tendsto_finset_sum_of_add {ι V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    [ContinuousAdd V] (s : Finset ι) {f : ι → ℕ → V} {g : ι → V}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Convergent subsequence of multipliers and Clarke stationarity** (`Theorem 2`, `root.tex`,
eqs. `(31)`–`(39)`): under `MPCC-LICQ` at `zBar` and the assumptions of `Lemma 1`, the induced
multiplier sequence `(u^{φ(m)}, v^{φ(m)}, w^{φ(m)})` admits a convergent subsequence `(uBar, vBar,
wBar)` that satisfies the Clarke stationarity conditions at `zBar`. -/
theorem limitPoint_clarke_multipliers {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hstat : ∀ k, P.IsGapStationary a b (μ k) (z k))
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 1 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar) :
    ∃ (u : ℕ → EuclideanSpace ℝ (Fin nh)) (ψ : ℕ → ℕ)
      (uBar : EuclideanSpace ℝ (Fin nh)) (vBar wBar : EuclideanSpace ℝ (Fin nLam)),
      StrictMono ψ ∧
      Tendsto (fun m ↦ u (φ (ψ m))) atTop (𝓝 uBar) ∧
      Tendsto (fun m ↦ gapMultLam a b (μ (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 vBar) ∧
      Tendsto (fun m ↦ gapMultEta a b (μ (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 wBar) ∧
      P.IsFeasible zBar ∧
      fderiv ℝ P.J zBar + (∑ j : Fin nh, uBar j • fderiv ℝ (fun y ↦ P.h y j) zBar) -
        (∑ i : Fin nLam, vBar i • projLamCoord i) -
        (∑ i : Fin nLam, wBar i • projEtaCoord i) = 0 ∧
      (∀ i ∈ activeLambda zBar, wBar i = 0) ∧
      (∀ i ∈ activeEta zBar, vBar i = 0) ∧
      (∀ i ∈ biactiveSet zBar, 0 ≤ vBar i * wBar i) := by
  have hb : 0 < b := lt_trans ha hab
  have hh_cont : ContinuousAt P.h zBar := by
    have hdiff_pi : Differentiable ℝ (fun x ↦ (P.h x).ofLp) :=
      (contDiff_pi.mpr fun j ↦ hh j).differentiable one_ne_zero
    have heq : P.h = (WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).symm.toContinuousLinearMap ∘
        (fun x ↦ (P.h x).ofLp) := rfl
    rw [heq]
    exact ((WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).symm.toContinuousLinearMap.differentiable.comp
      hdiff_pi).continuous.continuousAt
  have hfeas : P.IsFeasible zBar :=
    limitPoint_isFeasible ha hab hμ_pos hμ_tend
      (fun k ↦ ((P.isGapStationary_iff_fderiv a b (μ k) (z k)).mp (hstat k)).1)
      hbdd hφ hz_sub hJ.continuous.continuousAt hh_cont
  choose u hu_eq using fun k ↦ ((P.isGapStationary_iff_fderiv a b (μ k) (z k)).mp (hstat k)).2
  have hweak_k : ∀ k : ℕ,
      fderiv ℝ P.J (z k) + (∑ j : Fin nh, u k j • fderiv ℝ (fun y ↦ P.h y j) (z k)) -
        (∑ i : Fin nLam, gapMultLam a b (μ k) (z k) i • projLamCoord i) -
        (∑ i : Fin nLam, gapMultEta a b (μ k) (z k) i • projEtaCoord i) = 0 := fun k ↦
    gap_stationarity_eq_weak_form ha.ne' hb.ne' (hu_eq k)
      ((hJ.differentiable one_ne_zero) (z k))
  have hw_ev : ∀ i ∈ activeLambda zBar,
      ∀ᶠ m in atTop, gapMultEta a b (μ (φ m)) (z (φ m)) i = 0 := fun i hi ↦
    eventually_gapMultEta_eq_zero_of_mem_activeLambda ha hab μ hz_sub hi
  have hv_ev : ∀ i ∈ activeEta zBar,
      ∀ᶠ m in atTop, gapMultLam a b (μ (φ m)) (z (φ m)) i = 0 := fun i hi ↦
    eventually_gapMultLam_eq_zero_of_mem_activeEta ha hab μ hz_sub hi
  let seq : ℕ → EuclideanSpace ℝ (Fin nh) × EuclideanSpace ℝ (Fin nLam) ×
      EuclideanSpace ℝ (Fin nLam) :=
    fun m ↦ (u (φ m), gapMultLam a b (μ (φ m)) (z (φ m)), gapMultEta a b (μ (φ m)) (z (φ m)))
  have hseq_bdd : Bornology.IsBounded (Set.range seq) := by
    by_contra hunbdd
    obtain ⟨ψ₁, hψ₁, hτ_pos, hτ_top⟩ := exists_subseq_norm_tendsto_atTop seq hunbdd
    let normSeq : ℕ → EuclideanSpace ℝ (Fin nh) × EuclideanSpace ℝ (Fin nLam) ×
        EuclideanSpace ℝ (Fin nLam) :=
      fun n ↦ (‖seq (ψ₁ n)‖)⁻¹ • seq (ψ₁ n)
    have hnormSeq_mem : ∀ n : ℕ, normSeq n ∈ Metric.sphere 0 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hτ_pos n)), inv_mul_cancel₀ (hτ_pos n).ne']
    obtain ⟨⟨uHat, vHat, wHat⟩, hunit_mem, χ, hχ, hunit_tend⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin nh) × EuclideanSpace ℝ (Fin nLam) ×
        EuclideanSpace ℝ (Fin nLam)) 1).tendsto_subseq hnormSeq_mem
    let idx : ℕ → ℕ := fun r ↦ φ (ψ₁ (χ r))
    have hidx_sub : Tendsto (z ∘ idx) atTop (𝓝 zBar) :=
      hz_sub.comp (hψ₁.tendsto_atTop.comp hχ.tendsto_atTop)
    have hτ_inv0 : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hτ_top.comp hχ.tendsto_atTop)
    have hu_tend : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹ • u (idx r)) atTop (𝓝 uHat) :=
      continuous_fst.continuousAt.tendsto.comp hunit_tend
    have hv_tend : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r)))
        atTop (𝓝 vHat) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hunit_tend
    have hw_tend : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r)))
        atTop (𝓝 wHat) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hunit_tend
    have hJ_tend : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹ • fderiv ℝ P.J (z (idx r)))
        atTop (𝓝 0) := by
      have hfdJ := ((hJ.continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hidx_sub
      simpa using hτ_inv0.smul hfdJ
    have hlim_stat : (∑ j : Fin nh, uHat j • fderiv ℝ (fun y ↦ P.h y j) zBar) -
        (∑ i : Fin nLam, vHat i • projLamCoord i) -
        (∑ i : Fin nLam, wHat i • projEtaCoord i) = 0 := by
      have hterm_h : Tendsto
          (fun r ↦ ∑ j : Fin nh,
            ((‖seq (ψ₁ (χ r))‖)⁻¹ • u (idx r)) j • fderiv ℝ (fun y ↦ P.h y j) (z (idx r)))
          atTop (𝓝 (∑ j : Fin nh, uHat j • fderiv ℝ (fun y ↦ P.h y j) zBar)) := by
        refine tendsto_finset_sum_of_add Finset.univ fun j _ ↦ ?_
        have hcj : Tendsto (fun r ↦ ((‖seq (ψ₁ (χ r))‖)⁻¹ • u (idx r)) j) atTop (𝓝 (uHat j)) :=
          (EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hu_tend
        have hfdj : Tendsto (fun r ↦ fderiv ℝ (fun y ↦ P.h y j) (z (idx r))) atTop
            (𝓝 (fderiv ℝ (fun y ↦ P.h y j) zBar)) :=
          (((hh j).continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hidx_sub
        exact hcj.smul hfdj
      have hterm_v : Tendsto
          (fun r ↦ ∑ i : Fin nLam,
            ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r))) i •
              projLamCoord (nx := nx) i)
          atTop (𝓝 (∑ i : Fin nLam, vHat i • projLamCoord i)) := by
        refine tendsto_finset_sum_of_add Finset.univ fun i _ ↦ ?_
        have hci : Tendsto
            (fun r ↦ ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r))) i)
            atTop (𝓝 (vHat i)) :=
          (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hv_tend
        exact hci.smul tendsto_const_nhds
      have hterm_w : Tendsto
          (fun r ↦ ∑ i : Fin nLam,
            ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r))) i •
              projEtaCoord (nx := nx) i)
          atTop (𝓝 (∑ i : Fin nLam, wHat i • projEtaCoord i)) := by
        refine tendsto_finset_sum_of_add Finset.univ fun i _ ↦ ?_
        have hci : Tendsto
            (fun r ↦ ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r))) i)
            atTop (𝓝 (wHat i)) :=
          (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hw_tend
        exact hci.smul tendsto_const_nhds
      have htot := ((hJ_tend.add hterm_h).sub hterm_v).sub hterm_w
      rw [zero_add] at htot
      have hzero_seq : ∀ r : ℕ,
          (‖seq (ψ₁ (χ r))‖)⁻¹ • fderiv ℝ P.J (z (idx r)) +
            (∑ j : Fin nh,
              ((‖seq (ψ₁ (χ r))‖)⁻¹ • u (idx r)) j • fderiv ℝ (fun y ↦ P.h y j) (z (idx r))) -
            (∑ i : Fin nLam,
              ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r))) i •
                projLamCoord i) -
            (∑ i : Fin nLam,
              ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r))) i •
                projEtaCoord i) = 0 := fun r ↦ by
        have hscaled := congrArg (fun L : StrongDual ℝ (MPCCPoint nx nLam) ↦
          (‖seq (ψ₁ (χ r))‖)⁻¹ • L) (hweak_k (idx r))
        simp only [smul_zero, smul_add, smul_sub, Finset.smul_sum, smul_smul] at hscaled ⊢
        exact hscaled
      exact tendsto_nhds_unique htot (tendsto_const_nhds.congr fun r ↦ (hzero_seq r).symm)
    have hwHat_zero : ∀ i ∈ activeLambda zBar, wHat i = 0 := by
      intro i hi
      have hci : Tendsto
          (fun r ↦ ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r))) i)
          atTop (𝓝 (wHat i)) :=
        (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hw_tend
      have hev0 : ∀ᶠ r in atTop,
          ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r))) i = 0 := by
        filter_upwards [(hψ₁.tendsto_atTop.comp hχ.tendsto_atTop).eventually (hw_ev i hi)] with r hr
        change ‖seq (ψ₁ (χ r))‖⁻¹ *
          (gapMultEta a b (μ (φ ((ψ₁ ∘ χ) r))) (z (φ ((ψ₁ ∘ χ) r)))).ofLp i = 0
        rw [hr, mul_zero]
      exact tendsto_nhds_unique hci (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
    have hvHat_zero : ∀ i ∈ activeEta zBar, vHat i = 0 := by
      intro i hi
      have hci : Tendsto
          (fun r ↦ ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r))) i)
          atTop (𝓝 (vHat i)) :=
        (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hv_tend
      have hev0 : ∀ᶠ r in atTop,
          ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r))) i = 0 := by
        filter_upwards [(hψ₁.tendsto_atTop.comp hχ.tendsto_atTop).eventually (hv_ev i hi)] with r hr
        change ‖seq (ψ₁ (χ r))‖⁻¹ *
          (gapMultLam a b (μ (φ ((ψ₁ ∘ χ) r))) (z (φ ((ψ₁ ∘ χ) r)))).ofLp i = 0
        rw [hr, mul_zero]
      exact tendsto_nhds_unique hci (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
    obtain ⟨hu0, hv0, hw0⟩ := eq_zero_of_licq_limit hfeas hlicq hlim_stat hwHat_zero hvHat_zero
    rw [Metric.mem_sphere, dist_zero_right, hu0, hv0, hw0] at hunit_mem
    simp at hunit_mem
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin nh) ×
    EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))).mp hseq_bdd
  obtain ⟨⟨uBar, vBar, wBar⟩, _, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin nh) × EuclideanSpace ℝ (Fin nLam) ×
      EuclideanSpace ℝ (Fin nLam)) R).tendsto_subseq (fun m ↦ hR ⟨m, rfl⟩)
  have huBar_tend : Tendsto (fun m ↦ u (φ (ψ m))) atTop (𝓝 uBar) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hvBar_tend : Tendsto (fun m ↦ gapMultLam a b (μ (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 vBar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hwBar_tend : Tendsto (fun m ↦ gapMultEta a b (μ (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 wBar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hz_sub2 : Tendsto (fun m ↦ z (φ (ψ m))) atTop (𝓝 zBar) :=
    hz_sub.comp hψ.tendsto_atTop
  refine ⟨u, ψ, uBar, vBar, wBar, hψ, huBar_tend, hvBar_tend, hwBar_tend, hfeas, ?_, ?_, ?_, ?_⟩
  · have hJ_fd := ((hJ.continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hz_sub2
    have hh_fd : Tendsto
        (fun m ↦ ∑ j : Fin nh, u (φ (ψ m)) j • fderiv ℝ (fun y ↦ P.h y j) (z (φ (ψ m))))
        atTop (𝓝 (∑ j : Fin nh, uBar j • fderiv ℝ (fun y ↦ P.h y j) zBar)) := by
      refine tendsto_finset_sum_of_add Finset.univ fun j _ ↦ ?_
      have hcj := (EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp huBar_tend
      have hfdj := (((hh j).continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hz_sub2
      exact hcj.smul hfdj
    have hv_fd : Tendsto
        (fun m ↦ ∑ i : Fin nLam,
          gapMultLam a b (μ (φ (ψ m))) (z (φ (ψ m))) i • projLamCoord (nx := nx) i)
        atTop (𝓝 (∑ i : Fin nLam, vBar i • projLamCoord i)) := by
      refine tendsto_finset_sum_of_add Finset.univ fun i _ ↦
        ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend).smul
          tendsto_const_nhds
    have hw_fd : Tendsto
        (fun m ↦ ∑ i : Fin nLam,
          gapMultEta a b (μ (φ (ψ m))) (z (φ (ψ m))) i • projEtaCoord (nx := nx) i)
        atTop (𝓝 (∑ i : Fin nLam, wBar i • projEtaCoord i)) := by
      refine tendsto_finset_sum_of_add Finset.univ fun i _ ↦
        ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend).smul
          tendsto_const_nhds
    have htot := ((hJ_fd.add hh_fd).sub hv_fd).sub hw_fd
    exact tendsto_nhds_unique htot (tendsto_const_nhds.congr fun m ↦ (hweak_k (φ (ψ m))).symm)
  · intro i hi
    have hci := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend
    have hev0 := hψ.tendsto_atTop.eventually (hw_ev i hi)
    exact tendsto_nhds_unique hci (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  · intro i hi
    have hci := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend
    have hev0 := hψ.tendsto_atTop.eventually (hv_ev i hi)
    exact tendsto_nhds_unique hci (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  · intro i _
    have hci_v := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend
    have hci_w := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend
    refine ge_of_tendsto' (hci_v.mul hci_w) fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have hv_val : (EuclideanSpace.proj i) (gapMultLam a b (μ (φ (ψ m))) (z (φ (ψ m)))) =
        -μ (φ (ψ m)) * scalarDGapGradLam a b
          ((z (φ (ψ m))).2.1 i) ((z (φ (ψ m))).2.2 i) := rfl
    have hw_val : (EuclideanSpace.proj i) (gapMultEta a b (μ (φ (ψ m))) (z (φ (ψ m)))) =
        -μ (φ (ψ m)) * scalarDGapGradEta a b
          ((z (φ (ψ m))).2.1 i) ((z (φ (ψ m))).2.2 i) := rfl
    rw [hv_val, hw_val]
    have hsq : 0 ≤ μ (φ (ψ m)) * μ (φ (ψ m)) := mul_self_nonneg _
    have hprod := scalarDGapGradLam_mul_gradEta_nonneg ha hab
      (x := (z (φ (ψ m))).2.1 i) (y := (z (φ (ψ m))).2.2 i)
    calc 0 ≤ (μ (φ (ψ m)) * μ (φ (ψ m))) *
            (scalarDGapGradLam a b ((z (φ (ψ m))).2.1 i) ((z (φ (ψ m))).2.2 i) *
              scalarDGapGradEta a b ((z (φ (ψ m))).2.1 i) ((z (φ (ψ m))).2.2 i)) :=
          mul_nonneg hsq hprod
      _ = (-μ (φ (ψ m)) * scalarDGapGradLam a b ((z (φ (ψ m))).2.1 i) ((z (φ (ψ m))).2.2 i)) *
            (-μ (φ (ψ m)) * scalarDGapGradEta a b ((z (φ (ψ m))).2.1 i) ((z (φ (ψ m))).2.2 i)) := by
          ring

/-- **Clarke stationarity of limit points** (`Theorem 2`, `root.tex`, eqs. `(31)`–`(39)`):
for `0 < a < b` and `μ^k → +∞`, any limit point `zBar` of stationary points `{z^k}` of
`P_{gap}(μ^k)` satisfying the boundedness condition of `Lemma 1` and `MPCC-LICQ` at `zBar` is a
Clarke stationary point of `P`. -/
theorem limitPoint_isClarkeStationary {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hstat : ∀ k, P.IsGapStationary a b (μ k) (z k))
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 1 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar) :
    P.IsClarkeStationary zBar := by
  obtain ⟨_, _, uBar, vBar, wBar, _, _, _, _, hfeas, hstat_bar, hw_bar, hv_bar, hbi_bar⟩ :=
    limitPoint_clarke_multipliers ha hab hμ_pos hμ_tend hstat hbdd hφ hz_sub hJ hh hlicq
  exact ⟨hfeas, uBar, vBar, wBar, hstat_bar, hw_bar, hv_bar, hbi_bar⟩

end ClarkeLimit

/-! ### 3. Strong Stationarity of Limit Points (Theorem 3) -/

section StrongLimit

private lemma exists_uniform_rightInverse_of_mpccLICQ {nx nLam nh : ℕ}
    {P : MPCCProblem nx nLam nh} {zBar : MPCCPoint nx nLam}
    (hlicq : P.HasMPCCLICQ zBar)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    {zSeq : ℕ → MPCCPoint nx nLam} (hz_tend : Tendsto zSeq atTop (𝓝 zBar))
    (rhs : Fin nh ⊕
      ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
        {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar}) → ℝ) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∃ d : MPCCPoint nx nLam,
      ‖d‖ ≤ C ∧
      (∀ j : Fin nh, fderiv ℝ (fun y ↦ P.h y j) (zSeq m) d = rhs (Sum.inl j)) ∧
      (∀ i : {i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar},
        d.2.1 i.1 = rhs (Sum.inr (Sum.inl i))) ∧
      (∀ i : {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar},
        d.2.2 i.1 = rhs (Sum.inr (Sum.inr i))) := by
  classical
  let IBar := Fin nh ⊕
    ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
      {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar})
  let A : MPCCPoint nx nLam → MPCCPoint nx nLam →L[ℝ] (IBar → ℝ) := fun y ↦
    ContinuousLinearMap.pi fun k : IBar ↦
      match k with
      | Sum.inl j => fderiv ℝ (fun q ↦ P.h q j) y
      | Sum.inr (Sum.inl i) => projLamCoord i.1
      | Sum.inr (Sum.inr i) => projEtaCoord i.1
  have hA_surj : LinearMap.range (A zBar).toLinearMap = ⊤ := by
    by_contra hne
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (A zBar).toLinearMap)
    have hWne : W ≠ ⊥ := by
      intro hbot
      rw [hbot] at hW
      have htop : LinearMap.range (A zBar).toLinearMap ⊔ ⊥ = ⊤ := hW.codisjoint.eq_top
      rw [sup_bot_eq] at htop
      exact hne htop
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hw₀_ne
    let pW : (IBar → ℝ) →ₗ[ℝ] W :=
      (LinearMap.snd ℝ (LinearMap.range (A zBar).toLinearMap) W).comp
        (Submodule.prodEquivOfIsCompl (LinearMap.range (A zBar).toLinearMap) W hW).symm.toLinearMap
    let c : (IBar → ℝ) →ₗ[ℝ] ℝ := ((LinearMap.proj r₀).comp W.subtype).comp pW
    have hc_range : ∀ v : MPCCPoint nx nLam, c (A zBar v) = 0 := by
      intro v
      have hmem : A zBar v ∈ LinearMap.range (A zBar).toLinearMap := ⟨v, rfl⟩
      have harg : (Submodule.prodEquivOfIsCompl (LinearMap.range (A zBar).toLinearMap) W hW)
          (⟨A zBar v, hmem⟩, 0) = A zBar v := add_zero _
      have hp : pW (A zBar v) = 0 := by
        dsimp [pW]
        rw [← harg, LinearEquiv.symm_apply_apply]
      simp [c, hp]
    have hcw₀ : c w₀ = w₀ r₀ := by
      have harg : (Submodule.prodEquivOfIsCompl (LinearMap.range (A zBar).toLinearMap) W hW)
          (0, ⟨w₀, hw₀_mem⟩) = w₀ := zero_add _
      have hp : pW w₀ = ⟨w₀, hw₀_mem⟩ := by
        dsimp [pW]
        conv_lhs => rw [← harg]
        rw [LinearEquiv.symm_apply_apply]
      simp [c, hp]
    let w : IBar → ℝ := fun k ↦ c (Pi.single k 1)
    have hw_zero : ∀ k : IBar, w k = 0 := by
      refine Fintype.linearIndependent_iff.mp hlicq w ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [FunLike.coe_sum, Finset.sum_apply, zero_apply]
      have hv_decomp : (A zBar v) = ∑ k : IBar, (A zBar v k) • Pi.single k (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
      have hcv : c (A zBar v) = 0 := hc_range v
      rw [hv_decomp, map_sum] at hcv
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hcv
      rw [smul_apply, smul_eq_mul, map_smul, smul_eq_mul]
      dsimp [w]
      rcases k with j | i | i <;> simp [A, mul_comm]
    have hcw₀_zero : c w₀ = 0 := by
      have hw₀_decomp : w₀ = ∑ k : IBar, w₀ k • Pi.single k (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw₀_decomp, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [smul_eq_mul, hw_zero k, w]
    exact hr₀ (hcw₀.symm.trans hcw₀_zero)
  obtain ⟨R_lin, hR_lin⟩ := LinearMap.exists_rightInverse_of_surjective _ hA_surj
  let R : (IBar → ℝ) →L[ℝ] MPCCPoint nx nLam := LinearMap.toContinuousLinearMap R_lin
  have hAR : (A zBar).comp R = 1 := by
    refine ContinuousLinearMap.ext fun u ↦ funext fun r ↦ ?_
    have h1 := congrArg (fun f : (IBar → ℝ) →ₗ[ℝ] (IBar → ℝ) ↦ f u r) hR_lin
    simpa [A, R] using h1
  let M : ℕ → (IBar → ℝ) →L[ℝ] (IBar → ℝ) := fun m ↦ (A (zSeq m)).comp R
  have hM_col_tend : ∀ k : IBar, Tendsto (fun m ↦ M m (Pi.single k 1)) atTop
      (𝓝 ((1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1))) := by
    intro k
    rw [tendsto_pi_nhds]
    intro r
    rcases r with j | i | i
    · have hfd : Tendsto (fun m ↦ fderiv ℝ (fun q ↦ P.h q j) (zSeq m)) atTop
          (𝓝 (fderiv ℝ (fun q ↦ P.h q j) zBar)) :=
        (((hh j).continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hz_tend
      have heval : Tendsto (fun m ↦ fderiv ℝ (fun q ↦ P.h q j) (zSeq m) (R (Pi.single k 1))) atTop
          (𝓝 (fderiv ℝ (fun q ↦ P.h q j) zBar (R (Pi.single k 1)))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (R (Pi.single k 1))).continuous.continuousAt.tendsto).comp
          hfd
      have hbar : fderiv ℝ (fun q ↦ P.h q j) zBar (R (Pi.single k 1)) =
          (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1) (Sum.inl j) := by
        have := congr_fun
          (congrArg (fun T : (IBar → ℝ) →L[ℝ] (IBar → ℝ) ↦ T (Pi.single k 1)) hAR) (Sum.inl j)
        simpa [A] using this
      simpa [M, A, hbar] using heval
    · have hbar : (R (Pi.single k 1)).2.1 i.1 =
          (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1) (Sum.inr (Sum.inl i)) := by
        have := congr_fun
          (congrArg (fun T : (IBar → ℝ) →L[ℝ] (IBar → ℝ) ↦ T (Pi.single k 1)) hAR)
          (Sum.inr (Sum.inl i))
        simpa [A] using this
      simp [M, A, hbar]
    · have hbar : (R (Pi.single k 1)).2.2 i.1 =
          (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1) (Sum.inr (Sum.inr i)) := by
        have := congr_fun
          (congrArg (fun T : (IBar → ℝ) →L[ℝ] (IBar → ℝ) ↦ T (Pi.single k 1)) hAR)
          (Sum.inr (Sum.inr i))
        simpa [A] using this
      simp [M, A, hbar]
  have hM_decomp : ∀ T : (IBar → ℝ) →L[ℝ] (IBar → ℝ),
      T = ∑ k : IBar,
        (ContinuousLinearMap.smulRightL ℝ (IBar → ℝ) (IBar → ℝ)
          (ContinuousLinearMap.proj k)) (T (Pi.single k 1)) := by
    intro T
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hu : u = ∑ k : IBar, u k • Pi.single k (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    rfl
  have hM_tend : Tendsto M atTop (𝓝 (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))) := by
    have hsum : ∀ s : Finset IBar, Tendsto
        (fun m ↦ ∑ k ∈ s,
          (ContinuousLinearMap.smulRightL ℝ (IBar → ℝ) (IBar → ℝ)
            (ContinuousLinearMap.proj k)) (M m (Pi.single k 1)))
        atTop
        (𝓝 (∑ k ∈ s,
          (ContinuousLinearMap.smulRightL ℝ (IBar → ℝ) (IBar → ℝ)
            (ContinuousLinearMap.proj k))
            ((1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((ContinuousLinearMap.smulRightL ℝ (IBar → ℝ) (IBar → ℝ)
          (ContinuousLinearMap.proj a)).continuous.continuousAt.tendsto).comp
          (hM_col_tend a)).add ih
    simpa only [← hM_decomp] using hsum Finset.univ
  have hM_unit : ∀ᶠ m in atTop, IsUnit (M m) :=
    hM_tend.eventually (Units.isOpen.mem_nhds isUnit_one)
  have hM_near : ∀ᶠ m in atTop, ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) - M m‖ ≤ 1 / 2 := by
    have hsub : Tendsto (fun m ↦ (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) - M m) atTop
        (𝓝 (0 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))) := by
      simpa using (tendsto_const_nhds (x := (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)))).sub hM_tend
    filter_upwards [hsub.norm.eventually
      (gt_mem_nhds (by norm_num : ‖(0 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ < 1 / 2))] with m hm
    exact hm.le
  refine ⟨‖R‖ * (2 * ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖) * ‖rhs‖, ?_⟩
  filter_upwards [hM_unit, hM_near] with m hunit hnear
  let um : ((IBar → ℝ) →L[ℝ] (IBar → ℝ))ˣ := hunit.unit
  let uminv : (IBar → ℝ) →L[ℝ] (IBar → ℝ) := ↑(um⁻¹)
  have hmul_inv : M m * uminv = 1 := um.mul_inv
  have hinv_id : uminv = 1 + (1 - M m) * uminv := by
    calc uminv = 1 * uminv := (one_mul _).symm
      _ = (M m + (1 - M m)) * uminv := by rw [add_sub_cancel]
      _ = M m * uminv + (1 - M m) * uminv := add_mul _ _ _
      _ = 1 + (1 - M m) * uminv := by rw [hmul_inv]
  have hinv_norm : ‖uminv‖ ≤ 2 * ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ := by
    have htri : ‖uminv‖ ≤ ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ + ‖1 - M m‖ * ‖uminv‖ := by
      have h1 : ‖uminv‖ ≤ ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ + ‖(1 - M m) * uminv‖ := by
        calc ‖uminv‖ = ‖1 + (1 - M m) * uminv‖ := congrArg norm hinv_id
          _ ≤ ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ + ‖(1 - M m) * uminv‖ := norm_add_le _ _
      linarith [norm_mul_le (1 - M m) uminv]
    have hhalf : ‖1 - M m‖ * ‖uminv‖ ≤ (1 / 2) * ‖uminv‖ :=
      mul_le_mul_of_nonneg_right hnear (norm_nonneg _)
    linarith
  refine ⟨R (uminv rhs), ?_, ?_, ?_, ?_⟩
  · calc ‖R (uminv rhs)‖
        ≤ ‖R‖ * ‖uminv rhs‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖uminv‖ * ‖rhs‖) :=
          mul_le_mul_of_nonneg_left (uminv.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖R‖ * ((2 * ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖) * ‖rhs‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖R‖ * (2 * ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖) * ‖rhs‖ := by ring
  · intro j
    have hsol : A (zSeq m) (R (uminv rhs)) = rhs := by
      change (M m * uminv) rhs = rhs
      rw [hmul_inv]
      rfl
    exact congr_fun hsol (Sum.inl j)
  · intro i
    have hsol : A (zSeq m) (R (uminv rhs)) = rhs := by
      change (M m * uminv) rhs = rhs
      rw [hmul_inv]
      rfl
    exact congr_fun hsol (Sum.inr (Sum.inl i))
  · intro i
    have hsol : A (zSeq m) (R (uminv rhs)) = rhs := by
      change (M m * uminv) rhs = rhs
      rw [hmul_inv]
      rfl
    exact congr_fun hsol (Sum.inr (Sum.inr i))

/-- **Strong stationarity of limit points** (`Theorem 3`, `root.tex`, eqs. `(40)`–`(47)`):
if `0 < a < b`, `μ^k → +∞`, `z^k` satisfies both first-order stationarity and the second-order
necessary condition of `P_{gap}(μ^k)`, the boundedness condition of `Lemma 1` holds, and both
`MPCC-LICQ` and `ULSC` hold at a limit point `zBar`, then `zBar` is a strongly stationary point
of `P`. -/
theorem limitPoint_isStronglyStationary {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hstat : ∀ k, P.IsGapStationary a b (μ k) (z k))
    (hsonc : ∀ k : ℕ, ∀ d ∈ criticalCone P.h (z k),
      0 ≤ secondDirDeriv (fun y : MPCCPoint nx nLam ↦ P.J y + μ k * dGap a b y.2.1 y.2.2)
        (z k) d d)
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 2 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar)
    (hulsc : P.HasULSC zBar) :
    P.IsStronglyStationary zBar := by
  classical
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨u, ψ, uBar, vBar, wBar, hψ, huBar_tend, hvBar_tend, hwBar_tend,
    hfeas, hstat_bar, hw_bar, hv_bar, hbi_bar⟩ :=
    limitPoint_clarke_multipliers ha hab hμ_pos hμ_tend hstat hbdd hφ hz_sub
      (hJ.of_le (by norm_num)) hh hlicq
  rcases hulsc with ⟨_, uU, vU, wU, hstatU, hwU, hvU, hbiU⟩
  obtain ⟨_, hv_eq, hw_eq⟩ :=
    hlicq.unique_multipliers hfeas hstat_bar hw_bar hv_bar hstatU hwU hvU
  have hbi_ne : ∀ i ∈ biactiveSet zBar, vBar i * wBar i ≠ 0 := by
    intro i hi
    rw [hv_eq, hw_eq]
    exact hbiU i hi
  by_contra hnot_strong
  have hex_neg : ∃ i₀ ∈ biactiveSet zBar, vBar i₀ < 0 ∧ wBar i₀ < 0 := by
    by_contra hall
    push Not at hall
    apply hnot_strong
    refine ⟨hfeas, uBar, vBar, wBar, hstat_bar, hw_bar, hv_bar, fun i hi ↦ ?_⟩
    have hprod_nonneg : 0 ≤ vBar i * wBar i := hbi_bar i hi
    have hprod_ne : vBar i * wBar i ≠ 0 := hbi_ne i hi
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod_ne) with hv_neg | hv_pos
    · have hw_nonneg : 0 ≤ wBar i := hall i hi hv_neg
      have hnonpos : vBar i * wBar i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv_neg.le hw_nonneg
      exact absurd (le_antisymm hnonpos hprod_nonneg) hprod_ne
    · have hw_nonneg : 0 ≤ wBar i := by
        by_contra hw_lt
        push Not at hw_lt
        have hneg : vBar i * wBar i < 0 := mul_neg_of_pos_of_neg hv_pos hw_lt
        linarith
      exact ⟨hv_pos.le, hw_nonneg⟩
  obtain ⟨i₀, hi₀_bi, hv₀_neg, hw₀_neg⟩ := hex_neg
  let J2 : Finset (Fin nLam) := (biactiveSet zBar).filter fun i ↦ vBar i < 0 ∧ wBar i < 0
  let J4 : Finset (Fin nLam) := (biactiveSet zBar).filter fun i ↦ 0 < vBar i ∧ 0 < wBar i
  have hi₀_J2 : i₀ ∈ J2 := Finset.mem_filter.mpr ⟨hi₀_bi, hv₀_neg, hw₀_neg⟩
  have hbi_split : ∀ i ∈ biactiveSet zBar, i ∈ J2 ∨ i ∈ J4 := by
    intro i hi
    have hprod_pos : 0 < vBar i * wBar i := lt_of_le_of_ne (hbi_bar i hi) (hbi_ne i hi).symm
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod_pos with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, hv, hw⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hv, hw⟩)
  let ρ : ℕ → ℕ := fun m ↦ φ (ψ m)
  have hρ_mono : StrictMono ρ := hφ.comp hψ
  have hz_ρ : Tendsto (fun m ↦ z (ρ m)) atTop (𝓝 zBar) := hz_sub.comp hψ.tendsto_atTop
  have hμ_ρ : Tendsto (fun m ↦ μ (ρ m)) atTop atTop := hμ_tend.comp hρ_mono.tendsto_atTop
  let IBar := Fin nh ⊕
    ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
      {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar})
  let rhs : IBar → ℝ :=
    Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun i ↦ if i.1 ∈ J2 then 1 else 0) (fun i ↦ if i.1 ∈ J2 then -1 else 0))
  obtain ⟨C, hd_ev⟩ := exists_uniform_rightInverse_of_mpccLICQ hlicq hh hz_ρ rhs
  have hJ2_reg : ∀ᶠ m in atTop, ∀ i ∈ J2,
      (z (ρ m)).2.2 i < b * (z (ρ m)).2.1 i ∧ a * (z (ρ m)).2.1 i < (z (ρ m)).2.2 i := by
    rw [eventually_all_finset]
    intro i hi
    obtain ⟨_, hv_lt, hw_lt⟩ := Finset.mem_filter.mp hi
    have hvi := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend
    have hwi := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend
    filter_upwards [hvi.eventually (Iio_mem_nhds hv_lt),
      hwi.eventually (Iio_mem_nhds hw_lt)] with m hvm hwm
    exact (neg_mul_scalarDGapGrad_lt_zero_iff ha hab (hμ_pos (ρ m))).mp ⟨hvm, hwm⟩
  have hJ4_reg : ∀ᶠ m in atTop, ∀ i ∈ J4,
      b * (z (ρ m)).2.1 i < (z (ρ m)).2.2 i ∧ (z (ρ m)).2.2 i < a * (z (ρ m)).2.1 i := by
    rw [eventually_all_finset]
    intro i hi
    obtain ⟨_, hv_gt, hw_gt⟩ := Finset.mem_filter.mp hi
    have hvi := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend
    have hwi := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend
    filter_upwards [hvi.eventually (Ioi_mem_nhds hv_gt),
      hwi.eventually (Ioi_mem_nhds hw_gt)] with m hvm hwm
    exact (neg_mul_scalarDGapGrad_pos_iff ha hab (hμ_pos (ρ m))).mp ⟨hvm, hwm⟩
  have hIL_reg : ∀ᶠ m in atTop, ∀ i ∈ activeLambda zBar,
      b * (z (ρ m)).2.1 i < (z (ρ m)).2.2 i ∧ a * (z (ρ m)).2.1 i < (z (ρ m)).2.2 i := by
    rw [eventually_all_finset]
    intro i hi
    obtain ⟨hlam0, heta_pos⟩ := (mem_activeLambda_iff zBar i).mp hi
    have hlam_t : Tendsto (fun m ↦ (z (ρ m)).2.1 i) atTop (𝓝 0) := by
      rw [← hlam0]
      exact (projLamCoord i).continuous.continuousAt.tendsto.comp hz_ρ
    have heta_t : Tendsto (fun m ↦ (z (ρ m)).2.2 i) atTop (𝓝 (zBar.2.2 i)) :=
      (projEtaCoord i).continuous.continuousAt.tendsto.comp hz_ρ
    have hb_t : Tendsto (fun m ↦ (z (ρ m)).2.2 i - b * (z (ρ m)).2.1 i) atTop (𝓝 (zBar.2.2 i)) := by
      simpa using heta_t.sub (tendsto_const_nhds.mul hlam_t)
    have ha_t : Tendsto (fun m ↦ (z (ρ m)).2.2 i - a * (z (ρ m)).2.1 i) atTop (𝓝 (zBar.2.2 i)) := by
      simpa using heta_t.sub (tendsto_const_nhds.mul hlam_t)
    filter_upwards [hb_t.eventually (Ioi_mem_nhds heta_pos),
      ha_t.eventually (Ioi_mem_nhds heta_pos)] with m hbm ham
    exact ⟨sub_pos.mp hbm, sub_pos.mp ham⟩
  have hIE_reg : ∀ᶠ m in atTop, ∀ i ∈ activeEta zBar,
      (z (ρ m)).2.2 i < b * (z (ρ m)).2.1 i ∧ (z (ρ m)).2.2 i < a * (z (ρ m)).2.1 i := by
    rw [eventually_all_finset]
    intro i hi
    obtain ⟨hlam_pos, heta0⟩ := (mem_activeEta_iff zBar i).mp hi
    have hlam_t : Tendsto (fun m ↦ (z (ρ m)).2.1 i) atTop (𝓝 (zBar.2.1 i)) :=
      (projLamCoord i).continuous.continuousAt.tendsto.comp hz_ρ
    have heta_t : Tendsto (fun m ↦ (z (ρ m)).2.2 i) atTop (𝓝 0) := by
      rw [← heta0]
      exact (projEtaCoord i).continuous.continuousAt.tendsto.comp hz_ρ
    have hb_t : Tendsto (fun m ↦ b * (z (ρ m)).2.1 i - (z (ρ m)).2.2 i) atTop
        (𝓝 (b * zBar.2.1 i)) := by
      simpa using (tendsto_const_nhds.mul hlam_t).sub heta_t
    have ha_t : Tendsto (fun m ↦ a * (z (ρ m)).2.1 i - (z (ρ m)).2.2 i) atTop
        (𝓝 (a * zBar.2.1 i)) := by
      simpa using (tendsto_const_nhds.mul hlam_t).sub heta_t
    filter_upwards [hb_t.eventually (Ioi_mem_nhds (mul_pos hb hlam_pos)),
      ha_t.eventually (Ioi_mem_nhds (mul_pos ha hlam_pos))] with m hbm ham
    exact ⟨sub_pos.mp hbm, sub_pos.mp ham⟩
  let Idx := Fin nx ⊕ (Fin nLam ⊕ Fin nLam)
  let basis : Idx → MPCCPoint nx nLam :=
    Sum.elim (fun k ↦ (EuclideanSpace.single k 1, 0, 0))
      (Sum.elim (fun i ↦ (0, EuclideanSpace.single i 1, 0))
        (fun i ↦ (0, 0, EuclideanSpace.single i 1)))
  let coord : Idx → MPCCPoint nx nLam → ℝ :=
    Sum.elim (fun k v ↦ v.1 k) (Sum.elim (fun i v ↦ v.2.1 i) (fun i v ↦ v.2.2 i))
  have hv_decomp : ∀ v : MPCCPoint nx nLam, v = ∑ α : Idx, coord α v • basis α := by
    intro v
    rcases v with ⟨vx, vlam, veta⟩
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [coord, basis, Sum.elim_inl, Sum.elim_inr]
    ext i
    · simp [Prod.fst_sum, EuclideanSpace.single, Pi.single_apply]
    · simp [Prod.snd_sum, Prod.fst_sum, EuclideanSpace.single, Pi.single_apply]
    · simp [Prod.snd_sum, EuclideanSpace.single, Pi.single_apply]
  have hcoord_le : ∀ (α : Idx) (v : MPCCPoint nx nLam), |coord α v| ≤ ‖v‖ := by
    intro α v
    rcases α with k | i | i
    · calc |v.1 k| = ‖v.1 k‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v.1‖ := PiLp.norm_apply_le v.1 k
        _ ≤ ‖v‖ := norm_fst_le v
    · calc |v.2.1 i| = ‖v.2.1 i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v.2.1‖ := PiLp.norm_apply_le v.2.1 i
        _ ≤ ‖v.2‖ := norm_fst_le v.2
        _ ≤ ‖v‖ := norm_snd_le v
    · calc |v.2.2 i| = ‖v.2.2 i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v.2.2‖ := PiLp.norm_apply_le v.2.2 i
        _ ≤ ‖v.2‖ := norm_snd_le v.2
        _ ≤ ‖v‖ := norm_snd_le v
  let M_J : ℝ := ∑ α : Idx, ∑ β : Idx,
    (|fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β)| + 1)
  have hhess_bdd : ∀ᶠ m in atTop, ∀ α β : Idx,
      |fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β)| ≤
        |fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β)| + 1 := by
    have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ P.J)) zBar :=
      ((hJ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousAt
    rw [eventually_all]
    intro α
    rw [eventually_all]
    intro β
    have hentry : Tendsto (fun m ↦ fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β))
        atTop (𝓝 (fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (basis β)).continuous.continuousAt.tendsto).comp
        (((ContinuousLinearMap.apply ℝ (MPCCPoint nx nLam →L[ℝ] ℝ)
          (basis α)).continuous.continuousAt.tendsto).comp
          (hcont.tendsto.comp hz_ρ))
    filter_upwards [hentry.eventually (Ioo_mem_nhds
      (by linarith : fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β) - 1 <
        fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β))
      (by linarith : fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β) <
        fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β) + 1))] with m hm
    rcases hm with ⟨hm1, hm2⟩
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β))]
    · linarith [le_abs_self (fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β))]
  let c₀ : ℝ := -(a / 2) * (1 : ℝ) ^ 2 + (1 : ℝ) * (-1 : ℝ) - (1 / (2 * b)) * (-1 : ℝ) ^ 2
  have hc₀_neg : c₀ < 0 := wedge2_quad_neg ha hab (by norm_num)
  let B : ℝ := (1 / 2 : ℝ) * M_J * max C 0 ^ 2
  have hcontra_ev : ∀ᶠ m in atTop, μ (ρ m) * c₀ + B < 0 := by
    have hlim : Tendsto (fun m ↦ μ (ρ m) * c₀ + B) atTop atBot :=
      (Tendsto.atTop_mul_const_of_neg hc₀_neg hμ_ρ).atBot_add tendsto_const_nhds
    exact hlim.eventually (eventually_lt_atBot (0 : ℝ))
  have hall_ev := (hd_ev.and (hJ2_reg.and (hJ4_reg.and
    (hIL_reg.and (hIE_reg.and (hhess_bdd.and hcontra_ev)))))).exists
  obtain ⟨m, ⟨d, hd_norm, hd_h, hd_lam, hd_eta⟩, hJ2m, hJ4m, hILm, hIEm, hhessm, hnegm⟩ := hall_ev
  have hd_cone : d ∈ criticalCone P.h (z (ρ m)) := by
    rw [mem_criticalCone_iff]
    ext j
    have hh_pi : DifferentiableAt ℝ (fun y ↦ (P.h y).ofLp) (z (ρ m)) :=
      ((contDiff_pi.mpr fun k ↦ hh k).differentiable one_ne_zero) (z (ρ m))
    have hh_diff : DifferentiableAt ℝ P.h (z (ρ m)) := by
      have heq : P.h = (WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).symm.toContinuousLinearMap ∘
          (fun y ↦ (P.h y).ofLp) := rfl
      rw [heq]
      exact (WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
        (z (ρ m)) hh_pi
    let projEucl : EuclideanSpace ℝ (Fin nh) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) j).comp
        (WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).toContinuousLinearMap
    have hcomp : HasFDerivAt (fun y ↦ (P.h y).ofLp j)
        (projEucl.comp (fderiv ℝ P.h (z (ρ m)))) (z (ρ m)) :=
      projEucl.hasFDerivAt.comp (z (ρ m)) hh_diff.hasFDerivAt
    have hj := hd_h j
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply] at hj
    simpa [projEucl, rhs] using hj
  have hstat_d : fderiv ℝ P.J (z (ρ m)) d +
      μ (ρ m) * fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) (z (ρ m)) d = 0 := by
    obtain ⟨_, uk, huk⟩ := (P.isGapStationary_iff_fderiv a b (μ (ρ m)) (z (ρ m))).mp (hstat (ρ m))
    have hpen_diff : DifferentiableAt ℝ
        (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) (z (ρ m)) := by
      let projLamEta : MPCCPoint nx nLam →L[ℝ]
          EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) :=
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
          (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))
      exact ((hasFDerivAt_dGap ha.ne' hb.ne' (z (ρ m)).2).differentiableAt).comp (z (ρ m))
        projLamEta.differentiableAt
    have h0 := congrArg (fun L : StrongDual ℝ (MPCCPoint nx nLam) ↦ L d) huk
    simp only [add_apply, sum_apply, smul_apply, zero_apply, smul_eq_mul] at h0
    rw [fderiv_fun_add ((hJ.differentiable (by norm_num)) (z (ρ m)))
        (hpen_diff.const_mul (μ (ρ m))),
      fderiv_const_mul hpen_diff, add_apply, smul_apply, smul_eq_mul] at h0
    have hsum0 : (∑ j : Fin nh, uk j * fderiv ℝ (fun y ↦ P.h y j) (z (ρ m)) d) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hd_h j, rhs]
    linarith
  have hsum_eq : ∑ i : Fin nLam,
      (secondDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
          ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i) (d.2.1 i, d.2.2 i) -
        firstDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
          ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i)) =
      (J2.card : ℝ) * c₀ := by
    have hterm : ∀ i : Fin nLam,
        (secondDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
            ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i) (d.2.1 i, d.2.2 i) -
          firstDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
            ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i)) =
        if i ∈ J2 then c₀ else 0 := by
      intro i
      rcases hfeas.2.mem_active_or_biactive i with hiL | hiE | hiB
      · have hi_notJ2 : i ∉ J2 := by
          intro hmem
          have hbi := (Finset.mem_filter.mp hmem).1
          linarith [((mem_activeLambda_iff zBar i).mp hiL).2,
            ((mem_biactiveSet_iff zBar i).mp hbi).2]
        have hd0 : d.2.1 i = 0 := by
          simpa [rhs, hi_notJ2] using hd_lam ⟨i, Finset.mem_union_left _ hiL⟩
        obtain ⟨hbm, ham⟩ := hILm i hiL
        rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_gt ha.ne' hb.ne' hbm ham, hd0]
        simp [hi_notJ2]
      · have hi_notJ2 : i ∉ J2 := by
          intro hmem
          have hbi := (Finset.mem_filter.mp hmem).1
          linarith [((mem_activeEta_iff zBar i).mp hiE).1,
            ((mem_biactiveSet_iff zBar i).mp hbi).1]
        have hd0 : d.2.2 i = 0 := by
          simpa [rhs, hi_notJ2] using hd_eta ⟨i, Finset.mem_union_left _ hiE⟩
        obtain ⟨hbm, ham⟩ := hIEm i hiE
        rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv_lt_lt ha.ne' hb.ne' hbm ham, hd0]
        simp [hi_notJ2]
      · rcases hbi_split i hiB with hi2 | hi4
        · have hd1 : d.2.1 i = 1 := by
            simpa [rhs, hi2] using hd_lam ⟨i, Finset.mem_union_right _ hiB⟩
          have hd2 : d.2.2 i = -1 := by
            simpa [rhs, hi2] using hd_eta ⟨i, Finset.mem_union_right _ hiB⟩
          obtain ⟨hbm, ham⟩ := hJ2m i hi2
          rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv_lt_gt ha.ne' hb.ne' hbm ham, hd1, hd2]
          simp [hi2, c₀]
        · have hi_notJ2 : i ∉ J2 := by
            intro hmem
            linarith [(Finset.mem_filter.mp hmem).2.1, (Finset.mem_filter.mp hi4).2.1]
          have hd1 : d.2.1 i = 0 := by
            simpa [rhs, hi_notJ2] using hd_lam ⟨i, Finset.mem_union_right _ hiB⟩
          have hd2 : d.2.2 i = 0 := by
            simpa [rhs, hi_notJ2] using hd_eta ⟨i, Finset.mem_union_right _ hiB⟩
          obtain ⟨hbm, ham⟩ := hJ4m i hi4
          rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_lt ha.ne' hb.ne' hbm ham, hd1, hd2]
          simp [hi_notJ2]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hquad_le : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) d d ≤ B := by
    have hd_nonneg : 0 ≤ max C 0 := le_max_right C 0
    have hd_le_max : ‖d‖ ≤ max C 0 := le_trans hd_norm (le_max_left C 0)
    have hdecomp_val : fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) d d =
        ∑ α : Idx, ∑ β : Idx,
          coord α d * coord β d * fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β) := by
      have hd_eq := hv_decomp d
      calc fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) d d
          = fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (∑ α : Idx, coord α d • basis α) d := by
              rw [← hd_eq]
        _ = ∑ α : Idx, coord α d * fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) d := by
              rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [map_smul, smul_apply, smul_eq_mul]
        _ = ∑ α : Idx, ∑ β : Idx,
              coord α d * coord β d * fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β) := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [show fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) d =
                fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (∑ β : Idx, coord β d • basis β) from
                congrArg _ hd_eq]
              rw [map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [map_smul, smul_eq_mul]
              ring
    have hnorm_val : fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) d d ≤ M_J * max C 0 ^ 2 := by
      rw [hdecomp_val]
      calc ∑ α : Idx, ∑ β : Idx,
              coord α d * coord β d * fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β)
          ≤ ∑ α : Idx, ∑ β : Idx,
              (|fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β)| + 1) * max C 0 ^ 2 := by
            refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
            have hα : |coord α d| ≤ max C 0 := le_trans (hcoord_le α d) hd_le_max
            have hβ : |coord β d| ≤ max C 0 := le_trans (hcoord_le β d) hd_le_max
            have h1 : coord α d * coord β d *
                fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β) ≤
                |coord α d| * |coord β d| *
                  |fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β)| := by
              calc coord α d * coord β d *
                    fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β)
                  ≤ |coord α d * coord β d *
                      fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β)| := le_abs_self _
                _ = |coord α d| * |coord β d| *
                      |fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β)| := by
                    rw [abs_mul, abs_mul]
            have h2 : |coord α d| * |coord β d| *
                |fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) (basis α) (basis β)| ≤
                max C 0 * max C 0 *
                  (|fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β)| + 1) := by
              exact mul_le_mul (mul_le_mul hα hβ (abs_nonneg _) hd_nonneg) (hhessm α β)
                (abs_nonneg _) (mul_nonneg hd_nonneg hd_nonneg)
            linarith [show max C 0 * max C 0 *
                (|fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β)| + 1) =
              (|fderiv ℝ (fderiv ℝ P.J) zBar (basis α) (basis β)| + 1) * max C 0 ^ 2 by ring]
        _ = M_J * max C 0 ^ 2 := by
            simp only [M_J, Finset.sum_mul]
    dsimp [B]
    linarith
  have hcard_ge1 : (1 : ℝ) ≤ (J2.card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i₀, hi₀_J2⟩)
  have hsum_le_c0 : (J2.card : ℝ) * c₀ ≤ c₀ := by nlinarith
  have h2nd := hsonc (ρ m) d hd_cone
  rw [secondDirDeriv_gapObj ha.ne' hb.ne' hJ.contDiffAt hstat_d, hsum_eq] at h2nd
  have hμ_nonneg : 0 ≤ μ (ρ m) := (hμ_pos (ρ m)).le
  nlinarith

end StrongLimit

end Papers.arxiv_2503_05181
