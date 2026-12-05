module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Wenyi Su, Anastasios
   Kyrillidis, "Provable Model-Parallel Distributed Principal Component Analysis with Parallel
   Deflation", arXiv:2502.17615 (v1), https://arxiv.org/abs/2502.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17615.SpectralPerturbation
public import Papers.arxiv_2502_17615.SequenceRecurrence
import Mathlib.Tactic.FinCases

/-!
# End-to-End Convergence Theory for Parallel Deflation

Combines Lambert-$W_{-1}$ delay-decay bounds, Davis-Kahan eigenvector perturbation estimates, and
coupled sequence recurrences to prove finite- and infinite-horizon convergence, asymptotic
convergence, and 3D joint intended-domain non-vacuity under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_17615.startSchedule_strictMono_and_ge`, `norm_parallelDeflationVec_eq_one`
* `Papers.arxiv_2502_17615.norm_parallelDeflationVec_sub_uTop_le`,
  `norm_parallelDeflationVec_sub_uTop_recurrence`, `norm_parallelDeflationVec_sub_uStar_le`,
  `parallelDeflationVec_worker_zero_error`
* `Papers.arxiv_2502_17615.parallelDeflationVec_convergence_of_rate_bound`,
  `parallelDeflationVec_convergence`, `parallelDeflationVec_convergence_finite`,
  `tendsto_parallelDeflationVec_uStar`
* `Papers.arxiv_2502_17615.hatW_le_two_mul_max_one_log_inv`,
  `startScheduleStep_le_of_chatzigeorgiou`: Remark 2 explicit schedule separation upper bounds.
* `Papers.arxiv_2502_17615.joint_nonvacuity_parallelDeflation_d3_K3`

## Source correspondence

* Section 4 & Appendix B (`main.tex`, lines 314–347, 479–647,
  `arXiv:2502.17615v1`): `\label{theo:conv_theo}`,
  Remark 2 (lines 340–344),
  `\label{eq:rec_cond_2_raw}`.

## Formalization Notes

* `\label{theo:conv_theo}` (`main.tex:316, 324`) requires `IsLeadingUnitEigenvector` and
  `IsHemisphereAligned`, sets $m_1 = \mathcal{F}_1$ (`convRate`), and separates
  `workerContractionSup ... < 1` from `workerContractionMax`. See `README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2502_17615

/-! ### Schedule active-phase and unit-norm preservation lemmas -/

/-- Any valid starting-round schedule with rates in $(0, 1)$ satisfies $s_k + 2 \le s_{k+1}$, is
strictly monotone, satisfies $k + 1 \le s_k$, and has $1 \le s_k$ for all $k$. -/
theorem startSchedule_strictMono_and_ge {d K : ℕ} {lamStar : Fin d → ℝ} {m : Fin K → ℝ}
    {s : Fin K → ℕ} (hm : ∀ k, m k ∈ Set.Ioo (0 : ℝ) 1)
    (hs : IsValidStartSchedule lamStar m s) : StrictMono s ∧ (∀ k : Fin K, k.1 + 1 ≤ s k) ∧
      (∀ k : Fin K, 1 ≤ s k) ∧ ∀ (k : Fin K) (hk1 : k.1 + 1 < K), s k + 2 ≤ s ⟨k.1 + 1, hk1⟩ := by
  have hs_def := (isValidStartSchedule_def lamStar m s).mp hs
  have hstep : ∀ (k : Fin K) (hk1 : k.1 + 1 < K), s k + 2 ≤ s ⟨k.1 + 1, hk1⟩ := fun k hk1 ↦ by
    have hmk := hm k; have hineq := hs_def.2 k k hk1 le_rfl
    have h1 : 1 < ((k.1 + 1 : ℝ) * m k + 1) / (1 - m k) := (one_lt_div (sub_pos.mpr hmk.2)).mpr
      (by nlinarith [hmk.1, Nat.cast_nonneg (α := ℝ) k.1])
    have h2 : 0 < hatW ((extEigenvalue lamStar (k.1 + 1) - extEigenvalue lamStar (k.1 + 2)) /
        (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k.1) * (Real.log (1 / m k)) ^ 2) /
        Real.log (1 / m k) := div_pos (hatW_pos _) (Real.log_pos (one_lt_one_div hmk.1 hmk.2))
    have hmax := le_max_right (hatW (m k * Real.log (1 / m k)) / Real.log (1 / m k))
      (((k.1 + 1 : ℝ) * m k + 1) / (1 - m k))
    exact Nat.succ_le_of_lt
      (by exact_mod_cast (by linarith : (s k : ℝ) + 1 < (s ⟨k.1 + 1, hk1⟩ : ℝ)))
  have hge : ∀ n (hn : n < K), n + 1 ≤ s ⟨n, hn⟩ := by
    intro n; induction n with
    | zero => exact fun hn ↦ by rw [hs_def.1 hn]
    | succ n ih =>
      intro hn; have := hstep ⟨n, by omega⟩ hn; dsimp only at this; have := ih (by omega); omega
  refine ⟨fun ⟨a, _⟩ ⟨b, hb⟩ hab ↦ ?_, fun k ↦ hge k.1 k.2,
    fun k ↦ Nat.le_trans (by omega) (hge k.1 k.2), hstep⟩
  change a < b at hab; induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact Nat.lt_of_lt_of_le (by omega) (hstep ⟨a, by omega⟩ hb)
    · exact (ih (by omega) hlt).trans (Nat.lt_of_lt_of_le (by omega) (hstep ⟨b, by omega⟩ hb))

/-- Parallel deflation preserves unit Euclidean norm across all rounds and workers whenever
initial vectors have unit norm and `top1` preserves the unit sphere. -/
theorem norm_parallelDeflationVec_eq_one {d K : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {top1 uTop F} (hTop1 : IsContractiveTop1Solver top1 uTop F)
    {vInit : Fin K → EuclideanSpace ℝ (Fin d)} (hvInit : ∀ k, ‖vInit k‖ = 1) (ℓ : ℕ)
    (k : Fin K) : ‖parallelDeflationVec S top1 vInit ℓ k‖ = 1 := by
  induction ℓ generalizing k with
  | zero => rw [parallelDeflationVec_zero]; exact hvInit k
  | succ ℓ ih =>
    rcases lt_or_ge (ℓ + 1) (k.1 + 1) with hlt | hge
    · rw [parallelDeflationVec_of_lt S top1 vInit k hlt]; exact hvInit k
    · rw [parallelDeflationVec_of_ge S top1 vInit k hge]
      exact ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 _
        (isHermitian_parallelDeflationMatrix hS top1 vInit k (ℓ + 1))).2.2.1 _ (ih k)

/-! ### Per-round error propagation -/

/-- One-step contraction inequality for active worker `k` at round $\ell \ge k + 1$ toward the
leading unit eigenvector of $\mathbf{S}_{k,\ell}$. -/
theorem norm_parallelDeflationVec_sub_uTop_le {d K : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {top1 uTop F} (hTop1 : IsContractiveTop1Solver top1 uTop F)
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) {ℓ : ℕ} (hℓ : k.1 + 1 ≤ ℓ) :
    ‖parallelDeflationVec S top1 vInit ℓ k - uTop (parallelDeflationMatrix S top1 vInit k ℓ)‖ ≤
      F (parallelDeflationMatrix S top1 vInit k ℓ) * ‖parallelDeflationVec S top1 vInit (ℓ - 1) k
        - uTop (parallelDeflationMatrix S top1 vInit k ℓ)‖ := by
  rw [parallelDeflationVec_of_ge S top1 vInit k hℓ]
  exact ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 _
    (isHermitian_parallelDeflationMatrix hS top1 vInit k ℓ)).2.2.2 _

/-- Coupled per-round recurrence bounding solver tracking error against $\mathbf{u}_k^\star$ for
active worker `k` at round $\ell \ge k + 1$. -/
theorem norm_parallelDeflationVec_sub_uTop_recurrence {d K : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {top1 uTop F} (hTop1 : IsContractiveTop1Solver top1 uTop F)
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (uStar_k : EuclideanSpace ℝ (Fin d)) (k : Fin K)
    {ℓ : ℕ} (hℓ : k.1 + 1 ≤ ℓ) : ‖parallelDeflationVec S top1 vInit ℓ k - uTop
        (parallelDeflationMatrix S top1 vInit k ℓ)‖ ≤ F (parallelDeflationMatrix S top1 vInit k ℓ)
      * (‖parallelDeflationVec S top1 vInit (ℓ - 1) k - uTop (parallelDeflationMatrix S top1 vInit
          k (ℓ - 1))‖ + ‖uTop (parallelDeflationMatrix S top1 vInit k ℓ) - uStar_k‖ +
        ‖uTop (parallelDeflationMatrix S top1 vInit k (ℓ - 1)) - uStar_k‖) :=
  let M := parallelDeflationMatrix S top1 vInit k
  (norm_parallelDeflationVec_sub_uTop_le hS hTop1 vInit k hℓ).trans (mul_le_mul_of_nonneg_left
    (by linarith [norm_sub_le_norm_sub_add_norm_sub (parallelDeflationVec S top1 vInit (ℓ - 1) k)
          (uTop (M (ℓ - 1))) (uTop (M ℓ)), norm_sub_le_norm_sub_add_norm_sub (uTop (M (ℓ - 1)))
          uStar_k (uTop (M ℓ)), norm_sub_rev uStar_k (uTop (M ℓ))])
    ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 _
      (isHermitian_parallelDeflationMatrix hS top1 vInit k ℓ)).2.1.1.le)

/-- Triangle inequality splitting eigenvector recovery error into local solver tracking error and
deflated leading-eigenvector perturbation error. -/
theorem norm_parallelDeflationVec_sub_uStar_le {d K : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (top1 : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (uTop : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d))
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (uStar_k : EuclideanSpace ℝ (Fin d))
    (k : Fin K) (ℓ : ℕ) : ‖parallelDeflationVec S top1 vInit ℓ k - uStar_k‖ ≤
      ‖parallelDeflationVec S top1 vInit ℓ k - uTop (parallelDeflationMatrix S top1 vInit k ℓ)‖ +
        ‖uTop (parallelDeflationMatrix S top1 vInit k ℓ) - uStar_k‖ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

private lemma uTop_eq_uStar_zero_acute {d K : ℕ} (hKd : K ≤ d) (hK : 0 < K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j, 0 ≤ lamStar j)
    (hGap : extEigenvalue lamStar 1 < lamStar ⟨0, Nat.lt_of_lt_of_le hK hKd⟩) {top1 uTop F}
    (hTop1 : IsContractiveTop1Solver top1 uTop F) :
    1 < Real.sqrt 2 * |⟪uStar ⟨0, Nat.lt_of_lt_of_le hK hKd⟩, uTop S⟫_ℝ| ∧
      (0 ≤ ⟪uStar ⟨0, Nat.lt_of_lt_of_le hK hKd⟩, uTop S⟫_ℝ →
        uTop S = uStar ⟨0, Nat.lt_of_lt_of_le hK hKd⟩) := by
  have he : Finset.univ.filter (· < (⟨0, hK⟩ : Fin K)) = ∅ := by ext k'; simp [Fin.lt_def]
  have hs0 : ∑ k' ∈ Finset.univ.filter (· < (⟨0, hK⟩ : Fin K)), lamStar (Fin.castLE hKd k') *
      ‖uStar (Fin.castLE hKd k') - uStar (Fin.castLE hKd k')‖ ≤
      (1 / 4 : ℝ) * (lamStar (Fin.castLE hKd ⟨0, hK⟩) - extEigenvalue lamStar 1) := by
    rw [he, Finset.sum_empty]; exact mul_nonneg (by norm_num) (sub_pos.mpr hGap).le
  obtain ⟨_, hA, hSub⟩ := norm_deflated_eigenvector_sub_le_of_unit hKd uStar lamStar hEigen hAnti
    hNonneg ⟨0, hK⟩ hGap (fun k' ↦ uStar (Fin.castLE hKd k')) (fun k' _ ↦ uStar.orthonormal.1 _)
    (hs0.trans (mul_le_mul_of_nonneg_right (by norm_num) (sub_pos.mpr hGap).le))
    (by rw [he, Finset.sum_empty, sub_zero]
        exact ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 S hS).1)
  exact ⟨hA (Or.inl ⟨Nat.zero_le 1, hs0⟩), fun hp ↦ sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa [he] using hSub hp) (norm_nonneg _)))⟩

/-- Exact hemisphere identification and geometric error decay
$\|\mathbf{v}_{0,\ell} - \mathbf{u}_0^\star\|_2 \le 2 F_0^\ell$ for the leading worker $k = 0$
whenever $\mathcal{F}(\mathbf{S}) \le F_0$. -/
theorem parallelDeflationVec_worker_zero_error {d K : ℕ} (hKd : K ≤ d) (hK : 0 < K)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
    (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
    (hAnti : Antitone lamStar) (hNonneg : ∀ j, 0 ≤ lamStar j)
    (hGap : extEigenvalue lamStar 1 < lamStar ⟨0, Nat.lt_of_lt_of_le hK hKd⟩) {top1 uTop F}
    (hTop1 : IsContractiveTop1Solver top1 uTop F) (hAlign : IsHemisphereAligned uStar uTop)
    {vInit : Fin K → EuclideanSpace ℝ (Fin d)} (hvInit : ∀ k, ‖vInit k‖ = 1) {F₀ : ℝ}
    (hF₀ : F S ≤ F₀) (ℓ : ℕ) : ‖parallelDeflationVec S top1 vInit ℓ ⟨0, hK⟩ -
      uStar ⟨0, Nat.lt_of_lt_of_le hK hKd⟩‖ ≤ 2 * F₀ ^ ℓ := by
  have h := uTop_eq_uStar_zero_acute hKd hK hS uStar lamStar hEigen hAnti hNonneg hGap hTop1
  have huTop0 := h.2 (((isHemisphereAligned_def uStar uTop).mp hAlign) S hS _ h.1)
  have hFS_nn := ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 S hS).2.1.1.le
  induction ℓ with
  | zero =>
    rw [parallelDeflationVec_zero, pow_zero, mul_one]
    exact (norm_sub_le _ _).trans (by rw [hvInit ⟨0, hK⟩, uStar.orthonormal.1 _]; norm_num)
  | succ ℓ ih =>
    have hs := norm_parallelDeflationVec_sub_uTop_le hS hTop1 vInit ⟨0, hK⟩ (ℓ := ℓ + 1)
      (Nat.succ_le_succ (Nat.zero_le _))
    rw [parallelDeflationMatrix_worker_zero S top1 vInit hK (ℓ + 1), huTop0] at hs
    exact (hs.trans (mul_le_mul hF₀ ih (norm_nonneg _) (hFS_nn.trans hF₀))).trans_eq
      (by rw [pow_succ']; ring)

/-! ### Master horizon-parameterized convergence theorem and Theorem 2 -/

private lemma card_filter_lt_fin {K : ℕ} (k : Fin K) :
    (Finset.univ.filter (· < k)).card = k.1 := by
  rw [← Fintype.card_fin k.1]; exact Finset.card_bij
    (fun k' hk' ↦ ⟨k'.1, (Finset.mem_filter.mp hk').2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i _ ↦ ⟨⟨i.1, Nat.lt_trans i.2 k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)

private lemma shifted_rate_poly_le {mkp mk : ℝ} (hmkp : 0 ≤ mkp) (hle : mkp ≤ mk) (a b : ℕ) :
    ((a + b : ℕ) + 1 : ℝ) * mkp ^ (a + b) ≤
      mk ^ a * ((a : ℝ) + 1) * (((b : ℝ) + 1) * mkp ^ b) := by
  have hp : ((a + b : ℕ) + 1 : ℝ) ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  rw [pow_add]; exact (mul_le_mul hp (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmkp hle a)
    (pow_nonneg hmkp b)) (by positivity) (by positivity)).trans_eq (by ring)

private lemma worker_pos_coupled_bound {d K : ℕ} (hKd : K ≤ d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {top1 uTop F} (hTop1 : IsContractiveTop1Solver top1 uTop F)
    {vInit : Fin K → EuclideanSpace ℝ (Fin d)} (hvInit : ∀ k, ‖vInit k‖ = 1) {Fk : Fin K → ℝ}
    (hFk : ∀ k, Fk k ∈ Set.Ioo (0 : ℝ) 1) {L : ℕ} (hF_le : ∀ (k : Fin K) (ℓ : ℕ), k.1 + 1 ≤ ℓ →
      ℓ ≤ L → F (parallelDeflationMatrix S top1 vInit k ℓ) ≤ Fk k) {s : Fin K → ℕ}
    (hs_pos : ∀ k, 1 ≤ s k) (hs_ge : ∀ k : Fin K, k.1 + 1 ≤ s k) {k : Fin K} (hk_pos : 1 ≤ k.1)
    (hB : ∀ i, s k + i ≤ L → ‖uTop (parallelDeflationMatrix S top1 vInit k (s k + i)) -
        uStar (Fin.castLE hKd k)‖ ≤ 2 * (convRate Fk k) ^ i) : ∀ ℓ, s k - 1 ≤ ℓ → ℓ ≤ L →
    ‖parallelDeflationVec S top1 vInit ℓ k - uStar (Fin.castLE hKd k)‖ ≤
      6 * ((ℓ : ℝ) - (s k : ℝ) + 2) * (convRate Fk k) ^ (ℓ + 1 - s k) := by
  have hv_u := norm_parallelDeflationVec_eq_one hS hTop1 hvInit
  have hu_u : ∀ ℓ, ‖uTop (parallelDeflationMatrix S top1 vInit k ℓ)‖ = 1 := fun ℓ ↦
    ((isLeadingUnitEigenvector_def _ _).mp ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 _
      (isHermitian_parallelDeflationMatrix hS top1 vInit k ℓ)).1).1
  have hFk_le : Fk k ≤ convRate Fk k := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk_pos
    rw [show k = ⟨j + 1, hj ▸ k.2⟩ from Fin.ext hj, convRate_succ]; exact le_max_left _ _
  refine coupled_error_bound_of_ge_half_le (hs_pos k) (hFk k).1.le hFk_le
    (half_lt_convRate_of_pos hFk hk_pos).le
    ((norm_sub_le _ _).trans (by rw [hv_u, hu_u]; norm_num))
    ((norm_sub_le _ _).trans (by rw [hu_u, uStar.orthonormal.1 _]; norm_num))
    ((norm_sub_le _ _).trans (by rw [hv_u, uStar.orthonormal.1 _]; norm_num)) hB
    (fun ℓ hℓ hℓL ↦ (norm_parallelDeflationVec_sub_uTop_recurrence hS hTop1 vInit _ k
      ((hs_ge k).trans hℓ)).trans (mul_le_mul_of_nonneg_right (hF_le k ℓ ((hs_ge k).trans hℓ)
      hℓL) (by positivity))) (fun ℓ _ _ ↦ norm_parallelDeflationVec_sub_uStar_le S top1 uTop
      vInit _ k ℓ)

private lemma workerContractionSup_mem_Ioo {d K : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {top1 uTop F} (hTop1 : IsContractiveTop1Solver top1 uTop F)
    (vInit : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    BddAbove ((fun ℓ' ↦ F (parallelDeflationMatrix S top1 vInit k ℓ')) '' Set.Ici (k.1 + 1)) ∧
      ((∀ k', workerContractionSup S top1 vInit F k' < 1) →
        workerContractionSup S top1 vInit F k ∈ Set.Ioo (0 : ℝ) 1) :=
  have hb : BddAbove ((fun ℓ' ↦ F (parallelDeflationMatrix S top1 vInit k ℓ')) ''
      Set.Ici (k.1 + 1)) := ⟨1, by rintro _ ⟨ℓ', -, rfl⟩; exact ((isContractiveTop1Solver_def
    top1 uTop F).mp hTop1 _ (isHermitian_parallelDeflationMatrix hS top1 vInit k ℓ')).2.1.2.le⟩
  ⟨hb, fun hSup ↦ ⟨lt_of_lt_of_le ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 _
    (isHermitian_parallelDeflationMatrix hS top1 vInit k (k.1 + 1))).2.1.1 (by
      rw [workerContractionSup_def]; exact le_csSup hb ⟨k.1 + 1, Set.mem_Ici.mpr le_rfl, rfl⟩),
    hSup k⟩⟩

section ConvergenceContext

variable {d K : ℕ} (hKd : K ≤ d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
  (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lamStar : Fin d → ℝ)
  (hEigen : ∀ j, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j)
  (hAnti : Antitone lamStar) (hNonneg : ∀ j, 0 ≤ lamStar j)
  {top1 uTop F} (hTop1 : IsContractiveTop1Solver top1 uTop F)
  (hAlign : IsHemisphereAligned uStar uTop) {vInit : Fin K → EuclideanSpace ℝ (Fin d)}
  (hvInit : ∀ k, ‖vInit k‖ = 1)
include hKd hS hEigen hAnti hNonneg hTop1 hAlign hvInit

private lemma worker_two_perturbation_decay {Fk : Fin K → ℝ} (hFk : ∀ k, Fk k ∈ Set.Ioo (0 : ℝ) 1)
    {s : Fin K → ℕ} (hs : IsValidStartSchedule lamStar (convRate Fk) s) {L : ℕ} (hn : 1 < K)
    (hGap1 : extEigenvalue lamStar 2 < lamStar (Fin.castLE hKd ⟨1, hn⟩))
    (hw0 : 1 ≤ L → ∀ ℓ, ‖parallelDeflationVec S top1 vInit ℓ ⟨0, by omega⟩
      - uStar (Fin.castLE hKd ⟨0, by omega⟩)‖ ≤ 2 * (convRate Fk ⟨0, by omega⟩) ^ ℓ) :
    ∀ i, s ⟨1, hn⟩ + i ≤ L → ‖uTop (parallelDeflationMatrix S top1 vInit ⟨1, hn⟩ (s ⟨1, hn⟩ + i))
      - uStar (Fin.castLE hKd ⟨1, hn⟩)‖ ≤ 2 * (convRate Fk ⟨1, hn⟩) ^ i := by
  let m := convRate Fk; have hm_Ioo := convRate_mem_Ioo hFk
  let k1 : Fin K := ⟨1, hn⟩; let k0 : Fin K := ⟨0, by omega⟩
  let gap := lamStar (Fin.castLE hKd k1) - extEigenvalue lamStar 2
  have hgap_pos : 0 < gap := sub_pos.mpr hGap1
  have hlam0_pos : 0 < lamStar (Fin.castLE hKd k0) := lt_of_lt_of_le hgap_pos
    ((sub_le_self _ (by rw [extEigenvalue_def]; split_ifs; exacts [hNonneg _, le_rfl])).trans
      (hAnti (show Fin.castLE hKd k0 ≤ Fin.castLE hKd k1 by simp [k0, k1, Fin.le_def])))
  have hs1 := ((isValidStartSchedule_def lamStar m s).mp hs).2 k0 k0 hn le_rfl
  rw [((isValidStartSchedule_def lamStar m s).mp hs).1 k0.2,
    extEigenvalue_of_lt lamStar (Nat.lt_of_lt_of_le hn hKd),
    extEigenvalue_of_lt lamStar (Nat.lt_of_lt_of_le k0.2 hKd)] at hs1
  simp only [k0, Nat.cast_zero, zero_add, one_mul, mul_one, Nat.cast_one] at hs1
  rw [show (lamStar ⟨1, Nat.lt_of_lt_of_le hn hKd⟩ - extEigenvalue lamStar 2) /
      (12 * lamStar ⟨0, Nat.lt_of_lt_of_le k0.2 hKd⟩) * (Real.log (1 / m k0)) ^ 2 =
      (gap / lamStar (Fin.castLE hKd k0)) / 12 * (Real.log (1 / m k0)) ^ 2 by
    dsimp [gap, k0, k1]; ring] at hs1
  obtain ⟨hs1_ge, hdecay2⟩ := worker_two_delay_decay (hm_Ioo k0) (div_pos hgap_pos hlam0_pos) hs1
  intro i hiL
  have hk1_ge : 3 ≤ s k1 := hs1_ge
  have hk1_L : s k1 + i ≤ L := hiL
  have hL1 : 1 ≤ L := by omega
  have hG0 := ((hw0 hL1 (s k1 + i - 1)).trans_eq (by
    rw [show s k1 + i - 1 = (s k1 - 1) + i by omega, pow_add]; ring)).trans
      (mul_le_mul_of_nonneg_right hdecay2 (pow_nonneg (hm_Ioo k0).1.le i))
  have hE_le : ∑ k' ∈ Finset.univ.filter (· < k1), lamStar (Fin.castLE hKd k') * ‖uStar
      (Fin.castLE hKd k') - parallelDeflationVec S top1 vInit (s k1 + i - 1) k'‖ ≤
      (1 / 8 : ℝ) * gap * (m k0) ^ i := by
    rw [show Finset.univ.filter (· < k1) = {k0} by ext x; simp [Fin.lt_def, Fin.ext_iff, k0, k1],
      Finset.sum_singleton, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hG0 hlam0_pos.le).trans_eq
      (by dsimp only [m]; field_simp [hlam0_pos.ne'])
  have hE_q : _ ≤ (1 / 4 : ℝ) * gap := hE_le.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀
    (hm_Ioo k0).1.le (hm_Ioo k0).2.le) (by positivity)).trans (by linarith [hgap_pos.le]))
  have hHerm := isHermitian_parallelDeflationMatrix hS top1 vInit k1 (s k1 + i)
  obtain ⟨_, hAcute, hSub⟩ := norm_deflated_eigenvector_sub_le_of_unit hKd uStar lamStar hEigen
    hAnti hNonneg k1 hGap1 (parallelDeflationVec S top1 vInit (s k1 + i - 1))
    (fun k' _ ↦ norm_parallelDeflationVec_eq_one hS hTop1 hvInit _ k') (hE_q.trans (by nlinarith))
    (by rw [← parallelDeflationMatrix_of_pos S top1 vInit k1 (by omega : 1 ≤ s k1 + i)]
        exact ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 _ hHerm).1)
  have hB_m0 : _ ≤ (1 / 2 : ℝ) * (m k0) ^ i := (hSub (((isHemisphereAligned_def uStar uTop).mp
    hAlign) _ hHerm _ (hAcute (Or.inl ⟨by simp [k1], hE_q⟩)))).trans ((mul_le_mul_of_nonneg_left
      hE_le (by positivity)).trans_eq (by change 4 / gap * _ = _; field_simp; ring))
  nlinarith [pow_nonneg (hm_Ioo k1).1.le i, pow_le_pow_left₀ (hm_Ioo k0).1.le
    (convRate_strictMono hFk (show k0 < k1 from Fin.lt_def.mpr Nat.zero_lt_one)).le i]

omit hS hEigen hTop1 hAlign hvInit in
private lemma higher_worker_pred_bounds {Fk : Fin K → ℝ} (hFk : ∀ k, Fk k ∈ Set.Ioo (0 : ℝ) 1)
    {s : Fin K → ℕ} (hs : IsValidStartSchedule lamStar (convRate Fk) s) {L j : ℕ} (hn : j + 2 < K)
    (hGap : extEigenvalue lamStar (j + 3) < lamStar (Fin.castLE hKd ⟨j + 2, hn⟩))
    (hw0 : 1 ≤ L → ∀ ℓ, ‖parallelDeflationVec S top1 vInit ℓ ⟨0, by omega⟩ -
      uStar (Fin.castLE hKd ⟨0, by omega⟩)‖ ≤ 2 * (convRate Fk ⟨0, by omega⟩) ^ ℓ)
    (hih : ∀ k' : Fin K, k'.1 < j + 2 → ∀ ℓ, s k' - 1 ≤ ℓ → ℓ ≤ L →
      ‖parallelDeflationVec S top1 vInit ℓ k' - uStar (Fin.castLE hKd k')‖ ≤
        6 * ((ℓ : ℝ) - (s k' : ℝ) + 2) * (convRate Fk k') ^ (ℓ + 1 - s k')) :
    let m := convRate Fk; let k : Fin K := ⟨j + 2, hn⟩; let mk := m ⟨j + 1, by omega⟩
    let uk := Real.log (1 / mk)
    let Ak := max (hatW (mk * uk) / uk) ((((j + 2 : ℕ) : ℝ) * mk + 1) / (1 - mk))
    let sHat := s k - Nat.floor Ak
    let gap := lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (j + 3)
    let R : Fin K → ℝ := fun k' ↦ gap / (((j + 2 : ℕ) : ℝ) * lamStar (Fin.castLE hKd k'))
    let gAtSHat : Fin K → ℝ := fun k' ↦ if k'.1 = 0 then 2 * (m k') ^ (sHat - s k')
      else 6 * ((sHat - s k' : ℕ) + 1 : ℝ) * (m k') ^ (sHat - s k')
    (mk ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ (∀ k' < k, 0 < lamStar (Fin.castLE hKd k') ∧ 0 < R k' ∧
      R k' ≤ 1 / ((j + 2 : ℕ) : ℝ)) ∧ Nat.floor Ak < s k) ∧ ∀ k' < k, 0 ≤ gAtSHat k' ∧
      (1 / (Real.exp 1 * mk * uk)) * gAtSHat k' ≤ (1 / 2 : ℝ) * R k' ∧
      ∀ ℓ, sHat ≤ ℓ → ℓ ≤ L → lamStar (Fin.castLE hKd k') * ‖parallelDeflationVec S top1 vInit
          (ℓ - 1) k' - uStar (Fin.castLE hKd k')‖ ≤ (2 / 5 : ℝ) * gap / ((j + 2 : ℕ) : ℝ) ∧
        ‖parallelDeflationVec S top1 vInit (ℓ - 1) k' - uStar (Fin.castLE hKd k')‖ ≤
          mk ^ (ℓ - sHat) * ((ℓ - sHat : ℕ) + 1 : ℝ) * gAtSHat k' := by
  intro m k mk uk Ak sHat gap R gAtSHat
  have hm_Ioo := convRate_mem_Ioo hFk; let kPrev : Fin K := ⟨j + 1, by omega⟩
  let k0 : Fin K := ⟨0, by omega⟩; let kTex := j + 2
  have hmk : mk ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨half_lt_convRate_of_pos hFk (by simp), (hm_Ioo _).2⟩
  have hmk_pos : 0 < mk := by linarith [hmk.1]
  have hgap_pos : 0 < gap := sub_pos.mpr hGap
  have hkTex_pos : (0 : ℝ) < (kTex : ℝ) := by dsimp [kTex]; positivity
  have hext_nn : 0 ≤ extEigenvalue lamStar (j + 3) := by
    rw [extEigenvalue_def]; split_ifs; exacts [hNonneg _, le_rfl]
  have hlam_pos : ∀ k' < k, 0 < lamStar (Fin.castLE hKd k') := fun k' hk' ↦
    lt_of_lt_of_le hgap_pos ((sub_le_self _ hext_nn).trans (hAnti hk'.le))
  have hR_pos_le : ∀ k' < k, 0 < lamStar (Fin.castLE hKd k') ∧ 0 < R k' ∧ R k' ≤ 1 / (kTex : ℝ) :=
    fun k' hk' ↦ ⟨hlam_pos k' hk', div_pos hgap_pos (mul_pos hkTex_pos (hlam_pos k' hk')),
      (div_le_div_of_nonneg_right ((sub_le_self _ hext_nn).trans (hAnti hk'.le))
        (mul_pos hkTex_pos (hlam_pos k' hk')).le).trans_eq
        (by field_simp [(hlam_pos k' hk').ne'])⟩
  have hs_sched : ∀ k' < k, Ak + hatW (R k' / 12 * uk ^ 2) / Real.log (1 / m k') + (s k' : ℝ) ≤
      (s k : ℝ) := fun k' hk' ↦ by
    have h := ((isValidStartSchedule_def lamStar m s).mp hs).2 kPrev k' hn
      (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hk')))
    rw [extEigenvalue_of_lt lamStar (Nat.lt_of_lt_of_le hn hKd),
      extEigenvalue_of_lt lamStar (Nat.lt_of_lt_of_le k'.2 hKd)] at h
    have heq : (lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (j + 3)) /
        (12 * ((kTex : ℕ) : ℝ) * lamStar (Fin.castLE hKd k')) *
        (Real.log (1 / m kPrev)) ^ 2 = R k' / 12 * uk ^ 2 := by
      dsimp [R, gap, uk, mk, kTex, kPrev]; field_simp [(hlam_pos k' hk').ne', hkTex_pos.ne']
    rwa [show (⟨kPrev.1 + 1, Nat.lt_of_lt_of_le hn hKd⟩ : Fin d) = Fin.castLE hKd k from rfl,
      show (⟨k'.1, Nat.lt_of_lt_of_le k'.2 hKd⟩ : Fin d) = Fin.castLE hKd k' from rfl,
      show kPrev.1 + 2 = j + 3 from rfl,
      show (kPrev.1 + 1 : ℝ) = ((kTex : ℕ) : ℝ) by dsimp [kPrev, kTex]; push_cast; ring, heq] at h
  have hdAfter_lt : Nat.floor Ak < s k := by
    have hd_le : (Nat.floor Ak : ℝ) ≤ Ak := Nat.floor_le
      (le_trans (div_nonneg (by positivity) (sub_pos.mpr hmk.2).le) (le_max_right _ _))
    have hs0 : (s k0 : ℝ) = 1 := by
      rw [((isValidStartSchedule_def lamStar m s).mp hs).1 k0.2]; norm_num
    have h_sched0 := hs_sched k0 (Fin.lt_def.mpr (by dsimp [k0, k]; omega))
    have h_pos0 : 0 < hatW (R k0 / 12 * uk ^ 2) / Real.log (1 / m k0) :=
      div_pos (hatW_pos _) (Real.log_pos (one_lt_one_div (hm_Ioo k0).1 (hm_Ioo k0).2))
    exact_mod_cast (by linarith : (Nat.floor Ak : ℝ) < (s k : ℝ))
  refine ⟨⟨hmk, hR_pos_le, hdAfter_lt⟩, fun k' hk' ↦ ?_⟩
  have hmkp_pos : 0 < m k' := (hm_Ioo k').1
  have hmkp_le : m k' ≤ mk :=
    (convRate_strictMono hFk).monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp hk'))
  have hdel' := higher_worker_delay_decay (by omega : 2 ≤ kTex) hmk
    (hR_pos_le k' hk').2.1 (hR_pos_le k' hk').2.2 (sNext := s k)
  have hmul_R : ∀ {x : ℝ}, x ≤ (2 / 5 : ℝ) * R k' →
      lamStar (Fin.castLE hKd k') * x ≤ (2 / 5 : ℝ) * gap / (kTex : ℝ) := fun hx ↦
    (mul_le_mul_of_nonneg_left hx (hNonneg _)).trans_eq
      (by dsimp [R, kTex]; field_simp [(hlam_pos k' hk').ne', hkTex_pos.ne'])
  rcases Nat.eq_zero_or_pos k'.1 with hk'0 | hk'_pos
  · obtain ⟨hs_raw, hdec, hpeak⟩ := hdel'.2.1 ⟨hmkp_pos, hmkp_le⟩ (hs_sched k' hk')
    have hs_raw' : s k' + Nat.floor Ak + 1 ≤ s k := hs_raw
    have hdec' : ∀ d, sHat - s k' ≤ d → 2 * (m k') ^ d ≤ (2 / 5 : ℝ) * R k' := hdec
    have hlt_sHat : s k' + 1 ≤ sHat := by dsimp [sHat]; omega
    have hk0_eq : k' = k0 := Fin.ext hk'0
    have hs0' : s k' = 1 := hk0_eq ▸ ((isValidStartSchedule_def lamStar m s).mp hs).1 _
    dsimp [gAtSHat]; simp only [hk'0, ↓reduceIte]; refine ⟨by positivity, hpeak, fun ℓ hℓ _ ↦ ?_⟩
    have hw0' : ‖parallelDeflationVec S top1 vInit (ℓ - 1) k' - uStar (Fin.castLE hKd k')‖ ≤
        2 * (m k') ^ (ℓ - s k') := by rw [hs0']; simpa only [hk0_eq] using hw0 (by omega) (ℓ - 1)
    refine ⟨hmul_R (hw0'.trans (hdec' _ (by omega))), ?_⟩
    rw [show ℓ - s k' = (ℓ - sHat) + (sHat - s k') by omega, pow_add] at hw0'
    exact (hw0'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hmkp_pos.le hmkp_le _) (pow_nonneg hmkp_pos.le _)) (by norm_num))).trans
      ((le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left
        (Nat.cast_nonneg _))).trans_eq (by ring))
  · obtain ⟨hs_raw, hdec, hpeak⟩ :=
      hdel'.2.2 ⟨half_lt_convRate_of_pos hFk hk'_pos, hmkp_le⟩ (hs_sched k' hk')
    have hs_raw' : s k' + Nat.floor Ak + 1 ≤ s k := hs_raw
    have hdec' : ∀ d, sHat - s k' ≤ d →
        6 * ((d : ℝ) + 1) * (m k') ^ d ≤ (2 / 5 : ℝ) * R k' := hdec
    have hlt_sHat : s k' + 1 ≤ sHat := by dsimp [sHat]; omega
    dsimp [gAtSHat]; simp only [show k'.1 ≠ 0 by omega, ↓reduceIte]
    refine ⟨by positivity, hpeak, fun ℓ hℓ hℓL ↦ ?_⟩
    have hih' := hih k' hk' (ℓ - 1) (by omega) (by omega)
    rw [show ((ℓ - 1 : ℕ) : ℝ) - (s k' : ℝ) + 2 = ((ℓ - s k' : ℕ) + 1 : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
      show ℓ - 1 + 1 - s k' = ℓ - s k' by omega] at hih'
    refine ⟨hmul_R (hih'.trans (hdec' _ (by omega))), ?_⟩
    have hsp := (show ℓ - s k' = (ℓ - sHat) + (sHat - s k') by omega) ▸
      shifted_rate_poly_le hmkp_pos.le hmkp_le (ℓ - sHat) (sHat - s k')
    exact ((hih'.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hsp (by norm_num : (0 : ℝ) ≤ 6))).trans_eq (by ring)

private lemma higher_worker_perturbation_decay {Fk : Fin K → ℝ}
    (hFk : ∀ k, Fk k ∈ Set.Ioo (0 : ℝ) 1) {s : Fin K → ℕ}
    (hs : IsValidStartSchedule lamStar (convRate Fk) s) {L j : ℕ} (hn : j + 2 < K)
    (hGap : extEigenvalue lamStar (j + 3) < lamStar (Fin.castLE hKd ⟨j + 2, hn⟩))
    (hw0 : 1 ≤ L → ∀ ℓ, ‖parallelDeflationVec S top1 vInit ℓ ⟨0, by omega⟩ -
      uStar (Fin.castLE hKd ⟨0, by omega⟩)‖ ≤ 2 * (convRate Fk ⟨0, by omega⟩) ^ ℓ)
    (hih : ∀ k' : Fin K, k'.1 < j + 2 → ∀ ℓ, s k' - 1 ≤ ℓ → ℓ ≤ L →
      ‖parallelDeflationVec S top1 vInit ℓ k' - uStar (Fin.castLE hKd k')‖ ≤
        6 * ((ℓ : ℝ) - (s k' : ℝ) + 2) * (convRate Fk k') ^ (ℓ + 1 - s k')) :
    ∀ i, s ⟨j + 2, hn⟩ + i ≤ L → ‖uTop (parallelDeflationMatrix S top1 vInit ⟨j + 2, hn⟩
      (s ⟨j + 2, hn⟩ + i)) - uStar (Fin.castLE hKd ⟨j + 2, hn⟩)‖ ≤
      2 * (convRate Fk ⟨j + 2, hn⟩) ^ i := by
  let m := convRate Fk; let k : Fin K := ⟨j + 2, hn⟩; let kPrev : Fin K := ⟨j + 1, by omega⟩
  let k0 : Fin K := ⟨0, by omega⟩; let kTex := j + 2; let mk := m kPrev
  let uk := Real.log (1 / mk)
  let Ak := max (hatW (mk * uk) / uk) ((((j + 2 : ℕ) : ℝ) * mk + 1) / (1 - mk))
  let dAfter := Nat.floor Ak; let sHat := s k - dAfter
  let gap := lamStar (Fin.castLE hKd k) - extEigenvalue lamStar (j + 3)
  let R : Fin K → ℝ := fun k' ↦ gap / ((kTex : ℝ) * lamStar (Fin.castLE hKd k'))
  let gAtSHat : Fin K → ℝ := fun k' ↦ if k'.1 = 0 then 2 * (m k') ^ (sHat - s k')
    else 6 * ((sHat - s k' : ℕ) + 1 : ℝ) * (m k') ^ (sHat - s k')
  obtain ⟨⟨hmk, hR_pos_le, hdAfter_lt⟩, hpred⟩ := higher_worker_pred_bounds hKd uStar lamStar
    hAnti hNonneg hFk hs hn hGap hw0 hih
  have hdAfter_lt' : dAfter < s k := hdAfter_lt; have hmk_pos : 0 < mk := by linarith [hmk.1]
  have hgap_pos : 0 < gap := sub_pos.mpr hGap
  have hkTex_pos : (0 : ℝ) < (kTex : ℝ) := by dsimp [kTex]; positivity
  obtain ⟨_, hd_pow⟩ := (higher_worker_delay_decay (by omega : 2 ≤ kTex) hmk
    (hR_pos_le k0 (Fin.lt_def.mpr (by dsimp [k0, k]; omega))).2.1
    (hR_pos_le k0 (Fin.lt_def.mpr (by dsimp [k0, k]; omega))).2.2 (sNext := s k)).1 hdAfter_lt'
  let fk := Finset.univ.filter (· < k); have hfk_card : fk.card = kTex := card_filter_lt_fin k
  let bInit := (4 / gap) * ∑ k' ∈ fk, lamStar (Fin.castLE hKd k') * gAtSHat k'
  have hbInit_nn : 0 ≤ bInit := mul_nonneg (by positivity) <| Finset.sum_nonneg fun k' hk' ↦
    mul_nonneg (hNonneg _) (hpred k' (Finset.mem_filter.mp hk').2).1
  have hbInit_le2 : bInit ≤ 2 := by
    have hrp := rpow_mul_add_one_le_peak ⟨hmk_pos, hmk.2⟩ 0
    rw [Real.rpow_zero, zero_add, mul_one,
      show Real.log mk = -uk by simp only [uk, one_div, Real.log_inv, neg_neg]] at hrp
    have hlam_R : ∀ k' < k, lamStar (Fin.castLE hKd k') * ((1 / 2 : ℝ) * R k') =
        (1 / 2 : ℝ) * gap / (kTex : ℝ) := fun k' hk' ↦ by
      dsimp [R]; field_simp [(hR_pos_le k' hk').1.ne', hkTex_pos.ne']
    have hR_sum : ∑ k' ∈ fk, lamStar (Fin.castLE hKd k') * ((1 / (Real.exp 1 * mk * uk)) *
        gAtSHat k') ≤ (1 / 2 : ℝ) * gap := (Finset.sum_le_sum fun k' hk' ↦
      mul_le_mul_of_nonneg_left (hpred k' (Finset.mem_filter.mp hk').2).2.1 (hNonneg _)).trans_eq
      (by rw [Finset.sum_congr rfl fun k' hk' ↦ hlam_R k' (Finset.mem_filter.mp hk').2,
            Finset.sum_const, hfk_card, nsmul_eq_mul]; field_simp [hkTex_pos.ne'])
    have hmul_b : (1 / (Real.exp 1 * mk * uk)) * bInit = (4 / gap) * ∑ k' ∈ fk, lamStar
        (Fin.castLE hKd k') * ((1 / (Real.exp 1 * mk * uk)) * gAtSHat k') := by
      dsimp [bInit]; rw [mul_left_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (le_mul_of_one_le_left hbInit_nn (hrp.trans_eq (by ring))).trans (hmul_b ▸
      (mul_le_mul_of_nonneg_left hR_sum (by positivity)).trans_eq
        (by field_simp [hgap_pos.ne']; ring))
  intro i hiL; let ℓ := s k + i; have hsHat_le_ℓ : sHat ≤ ℓ := by dsimp [sHat, ℓ]; omega
  let errTerm : Fin K → ℝ := fun k' ↦ lamStar (Fin.castLE hKd k') *
    ‖uStar (Fin.castLE hKd k') - parallelDeflationVec S top1 vInit (ℓ - 1) k'‖
  have hE_comp : ∀ k' < k, errTerm k' ≤ (2 / 5 : ℝ) * gap / (k.1 : ℝ) := fun k' hk' ↦ by
    dsimp [errTerm]; rw [norm_sub_rev]; exact ((hpred k' hk').2.2 ℓ hsHat_le_ℓ hiL).1
  have hE_sum : ∑ k' ∈ fk, errTerm k' ≤ (2 / 5 : ℝ) * gap := (Finset.sum_le_sum fun k' hk' ↦
    hE_comp k' (Finset.mem_filter.mp hk').2).trans_eq (by rw [Finset.sum_const, hfk_card,
      nsmul_eq_mul, show (k.1 : ℝ) = (kTex : ℝ) from rfl]; field_simp [hkTex_pos.ne'])
  have hHerm := isHermitian_parallelDeflationMatrix hS top1 vInit k ℓ
  obtain ⟨_, hAcute, hSub⟩ := norm_deflated_eigenvector_sub_le_of_unit hKd uStar lamStar hEigen
    hAnti hNonneg k hGap (parallelDeflationVec S top1 vInit (ℓ - 1))
    (fun k' _ ↦ norm_parallelDeflationVec_eq_one hS hTop1 hvInit _ k') hE_sum
    (by rw [← parallelDeflationMatrix_of_pos S top1 vInit k (by
            have : 0 < s k := lt_of_le_of_lt (Nat.zero_le _) hdAfter_lt'; dsimp [ℓ]; omega)]
        exact ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 _ hHerm).1)
  have hsum_le : ∑ k' ∈ fk, errTerm k' ≤ (mk ^ (ℓ - sHat) * ((ℓ - sHat : ℕ) + 1 : ℝ)) *
      ∑ k' ∈ fk, lamStar (Fin.castLE hKd k') * gAtSHat k' := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k' hk' ↦ ?_
    dsimp [errTerm]; rw [norm_sub_rev]; exact (mul_le_mul_of_nonneg_left ((hpred k'
      (Finset.mem_filter.mp hk').2).2.2 ℓ hsHat_le_ℓ hiL).2 (hNonneg _)).trans_eq (by ring)
  have hB_poly : _ ≤ (mk ^ (ℓ - sHat) * ((ℓ - sHat : ℕ) + 1 : ℝ)) * bInit :=
    (hSub (((isHemisphereAligned_def uStar uTop).mp hAlign) _ hHerm _ (hAcute (Or.inr
      ⟨by dsimp [k]; omega, hE_comp⟩)))).trans ((mul_le_mul_of_nonneg_left hsum_le
      (by positivity)).trans_eq (by dsimp [bInit, gap]; ring))
  have hB_two : ‖uTop (parallelDeflationMatrix S top1 vInit k ℓ) -
      uStar (Fin.castLE hKd k)‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [((isLeadingUnitEigenvector_def _ _).mp ((isContractiveTop1Solver_def top1 uTop F).mp
      hTop1 _ hHerm).1).1, uStar.orthonormal.1 _]; norm_num)
  have hs_bound : ((kTex + 1 : ℕ) : ℝ) * mk / (1 - mk) + (sHat : ℝ) ≤ (s k : ℝ) := by
    have : (s k : ℝ) = (dAfter : ℝ) + (sHat : ℝ) := by
      dsimp [sHat]; rw [Nat.cast_sub hdAfter_lt'.le]; ring
    push_cast; linarith
  have hm_pow_b : mk ^ (s k - sHat) ≤ 1 / ((s k - sHat : ℕ) + 1 : ℝ) := by
    rw [show s k - sHat = dAfter by dsimp [sHat]; exact Nat.sub_sub_self hdAfter_lt'.le]
    exact (le_div_iff₀ (by positivity)).mpr hd_pow
  have hstep := surrogateB_step_le (k := kTex + 1) (by omega) ⟨hmk_pos, hmk.2⟩ hbInit_nn
    hbInit_le2 (sHat := sHat) (s := s k) (ℓ := ℓ) hs_bound hm_pow_b (Nat.le_add_right (s k) i)
  have hγ_eq : 1 / ((kTex + 1 : ℕ) : ℝ) + ((kTex + 1 - 1 : ℕ) : ℝ) / ((kTex + 1 : ℕ) : ℝ) * mk =
      auxGamma Fk kPrev := by rw [auxGamma_def]; dsimp [kTex, kPrev, mk]; push_cast; ring
  have hγ_le : auxGamma Fk kPrev ≤ m k := by
    dsimp [m]; rw [show k = ⟨kPrev.1 + 1, hn⟩ from rfl, convRate_succ_eq_max_auxGamma]
    exact le_max_right _ _
  have hγ_nn := (auxGamma_mem_Ioo hFk kPrev).1.le
  rw [show ℓ - s k = i by dsimp [ℓ]; omega, hγ_eq] at hstep
  exact (le_min hB_two hB_poly).trans (hstep.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _)
    (pow_nonneg hγ_nn i)).trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ_nn hγ_le i)
      (by norm_num)).trans_eq (by ring))))

/-- Master horizon-parameterized convergence theorem for parallel deflation: given local
contraction bounds `Fk k ∈ (0, 1)` up to round $L$ and a valid starting schedule `s`, every worker
`k` satisfies the recovery error bound for all $s_k - 1 \le \ell \le L$. -/
theorem parallelDeflationVec_convergence_of_rate_bound
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    {Fk : Fin K → ℝ} (hFk : ∀ k, Fk k ∈ Set.Ioo (0 : ℝ) 1) {L : ℕ}
    (hF_le : ∀ (k : Fin K) (ℓ : ℕ), k.1 + 1 ≤ ℓ → ℓ ≤ L →
      F (parallelDeflationMatrix S top1 vInit k ℓ) ≤ Fk k)
    {s : Fin K → ℕ} (hs : IsValidStartSchedule lamStar (convRate Fk) s) :
    ∀ (k : Fin K) (ℓ : ℕ), s k - 1 ≤ ℓ → ℓ ≤ L →
      ‖parallelDeflationVec S top1 vInit ℓ k - uStar (Fin.castLE hKd k)‖ ≤
        6 * ((ℓ : ℝ) - (s k : ℝ) + 2) * (convRate Fk k) ^ (ℓ + 1 - s k) := by
  let m := convRate Fk; have hm_Ioo := convRate_mem_Ioo hFk
  have hs_props := startSchedule_strictMono_and_ge hm_Ioo hs
  have hw0 (hK : 0 < K) (hL : 1 ≤ L) (ℓ : ℕ) : ‖parallelDeflationVec S top1 vInit ℓ ⟨0, hK⟩ -
      uStar (Fin.castLE hKd ⟨0, hK⟩)‖ ≤ 2 * (m ⟨0, hK⟩) ^ ℓ := by
    simpa [m, convRate_zero] using parallelDeflationVec_worker_zero_error hKd hK hS uStar
      lamStar hEigen hAnti hNonneg (by simpa [Fin.castLE] using hGap ⟨0, hK⟩) hTop1 hAlign
      hvInit (by simpa [parallelDeflationMatrix_worker_zero] using hF_le ⟨0, hK⟩ 1 le_rfl hL) ℓ
  suffices ∀ n (hn : n < K) ℓ, s ⟨n, hn⟩ - 1 ≤ ℓ → ℓ ≤ L → ‖parallelDeflationVec S top1 vInit ℓ
      ⟨n, hn⟩ - uStar (Fin.castLE hKd ⟨n, hn⟩)‖ ≤
      6 * ((ℓ : ℝ) - (s ⟨n, hn⟩ : ℝ) + 2) * (m ⟨n, hn⟩) ^ (ℓ + 1 - s ⟨n, hn⟩) from
    fun k ℓ hℓ hℓL ↦ this k.1 k.2 ℓ hℓ hℓL
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro hn; rcases n with _ | _ | j
    · intro ℓ _ hℓL
      have hs0 : s ⟨0, hn⟩ = 1 := ((isValidStartSchedule_def lamStar m s).mp hs).1 hn
      have h0 : ‖parallelDeflationVec S top1 vInit ℓ ⟨0, hn⟩ - uStar (Fin.castLE hKd ⟨0, hn⟩)‖ ≤
          2 * (m ⟨0, hn⟩) ^ ℓ := by
        rcases Nat.eq_zero_or_pos L with rfl | hL
        · obtain rfl : ℓ = 0 := by omega
          rw [parallelDeflationVec_zero]; simpa using
            (norm_sub_le _ _).trans (by rw [hvInit ⟨0, hn⟩, uStar.orthonormal.1 _]; norm_num)
        · exact hw0 hn hL ℓ
      rw [hs0, show ℓ + 1 - 1 = ℓ by omega, Nat.cast_one]
      exact h0.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
        (pow_nonneg (hm_Ioo ⟨0, hn⟩).1.le ℓ))
    · exact worker_pos_coupled_bound hKd hS uStar hTop1 hvInit hFk hF_le hs_props.2.2.1
        hs_props.2.1 (k := ⟨1, hn⟩) le_rfl (worker_two_perturbation_decay hKd hS uStar lamStar
          hEigen hAnti hNonneg hTop1 hAlign hvInit hFk hs hn (hGap ⟨1, hn⟩) (fun hL ↦ hw0 _ hL))
    · exact worker_pos_coupled_bound hKd hS uStar hTop1 hvInit hFk hF_le hs_props.2.2.1
        hs_props.2.1 (k := ⟨j + 2, hn⟩) (by dsimp; omega) (higher_worker_perturbation_decay hKd
          hS uStar lamStar hEigen hAnti hNonneg hTop1 hAlign hvInit hFk hs hn (hGap ⟨j + 2, hn⟩)
          (fun hL ↦ hw0 _ hL) (fun k' hk' ℓ ↦ ih k'.1 hk' k'.2 ℓ))

/-- Infinite-horizon convergence theorem for parallel deflation whenever every worker's
supremum contraction factor `workerContractionSup ... k` is strictly less than $1$. -/
theorem parallelDeflationVec_convergence
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    (hSup : ∀ k : Fin K, workerContractionSup S top1 vInit F k < 1) {s : Fin K → ℕ}
    (hs : IsValidStartSchedule lamStar (convRate (workerContractionSup S top1 vInit F)) s) :
    ∀ (k : Fin K) (ℓ : ℕ), s k - 1 ≤ ℓ →
      ‖parallelDeflationVec S top1 vInit ℓ k - uStar (Fin.castLE hKd k)‖ ≤ 6 * ((ℓ : ℝ) -
        (s k : ℝ) + 2) * (convRate (workerContractionSup S top1 vInit F) k) ^ (ℓ + 1 - s k) :=
  fun k ℓ hℓ ↦ parallelDeflationVec_convergence_of_rate_bound hKd hS uStar lamStar hEigen hAnti
    hNonneg hTop1 hAlign hvInit hGap (fun k' ↦ (workerContractionSup_mem_Ioo hS hTop1 vInit k').2
      hSup) (L := ℓ) (fun k' ℓ' hℓ'_ge _ ↦ (workerContractionSup_def S top1 vInit F k').symm ▸
        le_csSup (workerContractionSup_mem_Ioo hS hTop1 vInit k').1
          ⟨ℓ', Set.mem_Ici.mpr hℓ'_ge, rfl⟩) hs k ℓ hℓ le_rfl

/-- Unconditional finite-horizon convergence theorem for parallel deflation over $L$ rounds using
`workerContractionMax`. -/
theorem parallelDeflationVec_convergence_finite
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    (L : ℕ) {s : Fin K → ℕ}
    (hs : IsValidStartSchedule lamStar (convRate (workerContractionMax S top1 vInit F L)) s) :
    ∀ (k : Fin K) (ℓ : ℕ), s k - 1 ≤ ℓ → ℓ ≤ L →
      ‖parallelDeflationVec S top1 vInit ℓ k - uStar (Fin.castLE hKd k)‖ ≤ 6 * ((ℓ : ℝ) -
        (s k : ℝ) + 2) * (convRate (workerContractionMax S top1 vInit F L) k) ^ (ℓ + 1 - s k) :=
  parallelDeflationVec_convergence_of_rate_bound hKd hS uStar lamStar hEigen hAnti hNonneg hTop1
    hAlign hvInit hGap (L := L) (fun k ↦ by
      rw [workerContractionMax_def]; exact ⟨lt_of_lt_of_le ((isContractiveTop1Solver_def top1 uTop
        F).mp hTop1 _ (isHermitian_parallelDeflationMatrix hS top1 vInit k (k.1 + 1))).2.1.1
        (Finset.le_sup' (fun ℓ ↦ F (parallelDeflationMatrix S top1 vInit k ℓ)) (Finset.mem_Icc.mpr
          ⟨le_rfl, le_max_left (k.1 + 1) L⟩)), (Finset.sup'_lt_iff _).mpr fun ℓ _ ↦
        ((isContractiveTop1Solver_def top1 uTop F).mp hTop1 _
          (isHermitian_parallelDeflationMatrix hS top1 vInit k ℓ)).2.1.2⟩)
    (fun k ℓ hℓ_ge hℓ_le ↦ by rw [workerContractionMax_def]; exact Finset.le_sup' (fun ℓ' ↦
      F (parallelDeflationMatrix S top1 vInit k ℓ')) (Finset.mem_Icc.mpr ⟨hℓ_ge, hℓ_le.trans
        (le_max_right _ _)⟩)) hs

/-- Asymptotic convergence of parallel deflation: whenever every worker's supremum contraction
factor `workerContractionSup ... k` is strictly below $1$, each worker's iterate sequence
converges in norm to $\mathbf{u}_k^\star$ as $\ell \to \infty$. -/
theorem tendsto_parallelDeflationVec_uStar
    (hGap : ∀ k : Fin K, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE hKd k))
    (hSup : ∀ k : Fin K, workerContractionSup S top1 vInit F k < 1) (k : Fin K) :
    Filter.Tendsto (fun ℓ ↦ parallelDeflationVec S top1 vInit ℓ k)
      Filter.atTop (nhds (uStar (Fin.castLE hKd k))) :=
  let hm_Ioo := convRate_mem_Ioo fun k' ↦ (workerContractionSup_mem_Ioo hS hTop1 vInit k').2 hSup
  let ⟨s, hs, _, _⟩ := exists_isValidStartSchedule lamStar hm_Ioo
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    norm_nonneg _) (Filter.eventually_atTop.mpr ⟨s k, fun ℓ hℓ ↦ parallelDeflationVec_convergence
      hKd hS uStar lamStar hEigen hAnti hNonneg hTop1 hAlign hvInit hGap hSup hs k ℓ (by omega)⟩)
    (tendsto_conv_bound_atTop_zero (hm_Ioo k) (s k)))

end ConvergenceContext

/-- Linear-logarithmic upper bound $\hat{W}(a) \le 2 \max\{1, \log(1 / a)\}$ valid for all $a > 0$,
establishing $\hat{W}(a) = O(\max\{1, \log(1 / a)\})$. -/
theorem hatW_le_two_mul_max_one_log_inv {a : ℝ} (ha : 0 < a) :
    hatW a ≤ 2 * max 1 (Real.log (1 / a)) := by
  by_cases ha_ge : Real.exp (-1) ≤ a
  · rw [hatW_of_ge ha_ge]
    linarith [le_max_left (1 : ℝ) (Real.log (1 / a))]
  · push Not at ha_ge
    have ha_mem : a ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)) := ⟨ha, ha_ge⟩
    have hlog_gt : 1 < Real.log (1 / a) := by
      have h1 : Real.exp 1 < 1 / a := by
        have heq : 1 / Real.exp (-1) = Real.exp 1 := by rw [Real.exp_neg, one_div, inv_inv]
        exact heq ▸ one_div_lt_one_div_of_lt ha ha_ge
      exact (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) h1)
    set u := Real.log (1 / a) - 1
    have hsqrt : Real.sqrt (2 * u) ≤ u + 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith [sq_nonneg u]⟩
    have hhat := (hatW_le_log_inv_add_sqrt ha_mem).trans (add_le_add_right hsqrt _)
    have hmax : Real.log (1 / a) ≤ max 1 (Real.log (1 / a)) := le_max_right _ _
    dsimp [u] at hhat hsqrt
    linarith

/-- Explicit logarithmic-exponential upper bound on each starting-schedule delay step obtained via
Chatzigeorgiou's bound on $\hat{W}$. -/
theorem startScheduleStep_le_of_chatzigeorgiou {d K : ℕ} (lamStar : Fin d → ℝ)
    (m : Fin K → ℝ) (hm : ∀ j, m j ∈ Set.Ioo (0 : ℝ) 1) (k k' : Fin K)
    (hlam_k' : 0 < extEigenvalue lamStar k'.1)
    (hgap : 0 < extEigenvalue lamStar (k.1 + 1) - extEigenvalue lamStar (k.1 + 2)) :
    let uk := Real.log (1 / m k)
    let gap := extEigenvalue lamStar (k.1 + 1) - extEigenvalue lamStar (k.1 + 2)
    let a := gap / (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k'.1) * uk ^ 2
    max (hatW (m k * uk) / uk) (((k.1 + 1 : ℝ) * m k + 1) / (1 - m k)) +
        hatW a / Real.log (1 / m k') ≤
      max (2 * max 1 (Real.log (1 / (m k * uk))) / uk)
          (((k.1 + 1 : ℝ) * m k + 1) / (1 - m k)) +
        2 * max 1 (Real.log (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k'.1 / gap) +
          2 * Real.log (1 / uk)) / Real.log (1 / m k') := by
  intro uk gap a
  have huk_pos : 0 < uk := Real.log_pos (one_lt_one_div (hm k).1 (hm k).2)
  have huk'_pos : 0 < Real.log (1 / m k') := Real.log_pos (one_lt_one_div (hm k').1 (hm k').2)
  have ha_pos : 0 < a := by positivity
  have hmuk_pos : 0 < m k * uk := mul_pos (hm k).1 huk_pos
  have h1 : hatW (m k * uk) / uk ≤ 2 * max 1 (Real.log (1 / (m k * uk))) / uk :=
    div_le_div_of_nonneg_right (hatW_le_two_mul_max_one_log_inv hmuk_pos) huk_pos.le
  have hlog_a : Real.log (1 / a) =
      Real.log (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k'.1 / gap) + 2 * Real.log (1 / uk) := by
    have ha_inv : 1 / a =
        (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k'.1 / gap) * (1 / uk) ^ 2 := by
      dsimp [a]; field_simp [hgap.ne', hlam_k'.ne', huk_pos.ne']
    rw [ha_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  have h2 : hatW a / Real.log (1 / m k') ≤
      2 * max 1 (Real.log (12 * (k.1 + 1 : ℝ) * extEigenvalue lamStar k'.1 / gap) +
        2 * Real.log (1 / uk)) / Real.log (1 / m k') :=
    hlog_a ▸ div_le_div_of_nonneg_right (hatW_le_two_mul_max_one_log_inv ha_pos) huk'_pos.le
  exact add_le_add (max_le_max_right _ h1) h2

/-! ### Joint intended-domain non-vacuity on a concrete 3D PCA problem -/

private lemma isLeadingUnitEigenvector_of_top_local {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} {b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    {lam : Fin d → ℝ} (hEigen : ∀ j, Matrix.toEuclideanLin M (b j) = lam j • b j)
    (hAnti : Antitone lam) {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1)
    (hu_eig : Matrix.toEuclideanLin M u = lam ⟨0, hd⟩ • u) : IsLeadingUnitEigenvector M u := by
  rw [isLeadingUnitEigenvector_def]; refine ⟨hu_norm, lam ⟨0, hd⟩, hu_eig, fun x ↦ ?_⟩
  by_cases hx : x = 0; · simp [hx]
  nth_rw 1 [show x = ‖x‖ • normalizeVec x by
    rw [normalizeVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]]
  rw [rayleighForm_smul_right, mul_comm]; exact mul_le_mul_of_nonneg_right
    ((rayleighForm_le_top_and_eq hd b lam hEigen hAnti).2 _ (norm_normalizeVec hx)) (sq_nonneg _)

private lemma unique_acute_basis_index {d : ℕ}
    (uStar : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) {j₁ j₂ : Fin d} (h1 : 1 < Real.sqrt 2 * |⟪uStar j₁, v⟫_ℝ|)
    (h2 : 1 < Real.sqrt 2 * |⟪uStar j₂, v⟫_ℝ|) : j₁ = j₂ := by
  by_contra hne
  have hsq : ∀ {j}, 1 < Real.sqrt 2 * |⟪uStar j, v⟫_ℝ| → (1 / 2 : ℝ) < ⟪uStar j, v⟫_ℝ ^ 2 :=
    fun {j} hj ↦ by
      have h := sq_lt_sq' (by nlinarith [Real.sqrt_nonneg 2, abs_nonneg ⟪uStar j, v⟫_ℝ]) hj
      rw [one_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at h; linarith
  have hsum : ∑ j : Fin d, ⟪uStar j, v⟫_ℝ ^ 2 = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, hv, one_pow] using uStar.sum_sq_norm_inner_right v
  linarith [Finset.add_le_sum (f := fun j ↦ ⟪uStar j, v⟫_ℝ ^ 2) (s := Finset.univ)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne, hsq h1, hsq h2]

private lemma spherical_contraction_unit_and_bound {d : ℕ} {u x : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hx : ‖x - u‖ ≤ 2) : let z := u + (1 / 4 : ℝ) • (x - u)
    ‖normalizeVec z‖ = 1 ∧ ‖normalizeVec z - u‖ ≤ (1 / 2 : ℝ) * ‖x - u‖ := by
  intro z; have huz : ‖u - z‖ = (1 / 4 : ℝ) * ‖x - u‖ := by
    rw [show u - z = (-(1 / 4 : ℝ)) • (x - u) by dsimp [z]; module, norm_smul, Real.norm_eq_abs]
    norm_num
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp
    (by linarith [(abs_le.mp (abs_norm_sub_norm_le u z)).2, hu, huz])
  have hdiff : ‖normalizeVec z - z‖ = |1 - ‖z‖| := by
    rw [normalizeVec_def, show ‖z‖⁻¹ • z - z = (‖z‖⁻¹ - 1) • z by module, norm_smul,
      Real.norm_eq_abs]; nth_rw 2 [← abs_of_nonneg (norm_nonneg z)]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne), one_mul]
  exact ⟨norm_normalizeVec hz_ne, ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq
    (by rw [hdiff, norm_sub_rev z u])).trans
    (by linarith [show |1 - ‖z‖| ≤ ‖u - z‖ by simpa only [hu] using abs_norm_sub_norm_le u z])⟩

/-- Joint intended-domain non-vacuity theorem on a concrete $3 \times 3$ empirical covariance PCA
problem ($\mathbf{S} = \mathrm{diag}(4, 2, 1)$) with distinct positive eigenvalues, non-stationary
unit initialization, a hemisphere-aligned leading-eigenvector map, and a non-constant spherical
contraction local solver `top1` with contraction factor $1 / 2$. -/
theorem joint_nonvacuity_parallelDeflation_d3_K3 :
    let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, Real.sqrt 2, 1]
    let S : Matrix (Fin 3) (Fin 3) ℝ := empiricalCov Y
    let uStar := EuclideanSpace.basisFun (Fin 3) ℝ; let lamStar : Fin 3 → ℝ := ![4, 2, 1]
    let vInit : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![uStar 2, uStar 0, uStar 1]
    let uTop : Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 3) := fun M ↦
      if hM : M.IsHermitian then let v := orderedEigenvectorBasis hM 0
        if ∃ j : Fin 3, 1 < Real.sqrt 2 * |⟪uStar j, v⟫_ℝ| ∧ ⟪uStar j, v⟫_ℝ < 0 then -v else v
      else 0
    let top1 : Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun M x ↦
        if ‖x - uTop M‖ ≤ 2 then normalizeVec (uTop M + (1 / 4 : ℝ) • (x - uTop M)) else uTop M
    let F : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun _ ↦ 1 / 2
    S.IsHermitian ∧ (∀ j : Fin 3, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j) ∧
      StrictAnti lamStar ∧ (∀ j : Fin 3, 0 < lamStar j) ∧ (∀ k : Fin 3, ‖vInit k‖ = 1) ∧
      top1 S (uStar 1) ≠ top1 S (uStar 0) ∧ IsContractiveTop1Solver top1 uTop F ∧
      IsHemisphereAligned uStar uTop ∧ (∀ k : Fin 3, workerContractionSup S top1 vInit F k < 1) ∧
      ∃ s : Fin 3 → ℕ,
        IsValidStartSchedule lamStar (convRate (workerContractionSup S top1 vInit F)) s ∧
        ∀ (k : Fin 3) (ℓ : ℕ), s k - 1 ≤ ℓ →
          ‖parallelDeflationVec S top1 vInit ℓ k - uStar k‖ ≤ 6 * ((ℓ : ℝ) - (s k : ℝ) + 2) *
            (convRate (workerContractionSup S top1 vInit F) k) ^ (ℓ + 1 - s k) := by
  classical
  intro Y S uStar lamStar vInit uTop top1 F
  have hS : S.IsHermitian := isHermitian_empiricalCov Y
  have hPos : ∀ j : Fin 3, 0 < lamStar j := fun j ↦ by fin_cases j <;> norm_num [lamStar]
  have hSA : StrictAnti lamStar := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [lamStar]
  have hEigen : ∀ j : Fin 3, Matrix.toEuclideanLin S (uStar j) = lamStar j • uStar j := fun j ↦ by
    have hS_diag : S = Matrix.diagonal lamStar := by
      rw [show S = empiricalCov Y from rfl, empiricalCov_def, Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal]; congr 1; ext j; fin_cases j <;> norm_num [lamStar]
    ext i; rw [hS_diag]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply, uStar]
  have hvInit : ∀ k : Fin 3, ‖vInit k‖ = 1 :=
    fun k ↦ by fin_cases k <;> exact uStar.orthonormal.1 _
  have hLead : ∀ M, M.IsHermitian → IsLeadingUnitEigenvector M (uTop M) := fun M hM ↦ by
    dsimp [uTop]; simp only [hM, ↓reduceDIte]; split_ifs <;>
      exact isLeadingUnitEigenvector_of_top_local (by decide)
        (toEuclideanLin_orderedEigenvectorBasis hM) (orderedEigenvalue_antitone hM)
        (by simp [(orderedEigenvectorBasis hM).orthonormal.1 0])
        (by simp [map_neg, toEuclideanLin_orderedEigenvectorBasis hM 0, smul_neg])
  have hContr : IsContractiveTop1Solver top1 uTop F := by
    rw [isContractiveTop1Solver_def]; intro M hM
    have hu_n : ‖uTop M‖ = 1 := ((isLeadingUnitEigenvector_def _ _).mp (hLead M hM)).1
    refine ⟨hLead M hM, by simp [F]; norm_num, fun x _ ↦ ?_, fun x₀ ↦ ?_⟩ <;>
      (dsimp [top1, F]; split_ifs with hle)
    exacts [(spherical_contraction_unit_and_bound hu_n hle).1, hu_n,
      (spherical_contraction_unit_and_bound hu_n hle).2, by simp [sub_self, norm_zero]]
  have hAlign : IsHemisphereAligned uStar uTop := by
    rw [isHemisphereAligned_def]; intro M hM j hj
    have hv_ac : 1 < Real.sqrt 2 * |⟪uStar j, orderedEigenvectorBasis hM 0⟫_ℝ| := by
      dsimp [uTop] at hj; simp only [hM, ↓reduceDIte] at hj
      split_ifs at hj <;> simpa [inner_neg_right, abs_neg] using hj
    dsimp [uTop]; simp only [hM, ↓reduceDIte]; split_ifs with hex
    · obtain ⟨j₀, hj₀_ac, _⟩ := hex
      obtain rfl := unique_acute_basis_index uStar
        ((orderedEigenvectorBasis hM).orthonormal.1 0) hj₀_ac hv_ac
      rw [inner_neg_right]; linarith
    · push Not at hex; exact hex j hv_ac
  have hGap : ∀ k : Fin 3, extEigenvalue lamStar (k.1 + 1) < lamStar (Fin.castLE le_rfl k) :=
    fun k ↦ by fin_cases k <;> simp [lamStar]; norm_num
  have hu0 := uTop_eq_uStar_zero_acute le_rfl (by decide) hS uStar lamStar hEigen hSA.antitone
    (fun j ↦ (hPos j).le) (by simpa using hGap 0) hContr
  have huTop_S : uTop S = uStar 0 :=
    hu0.2 (((isHemisphereAligned_def uStar uTop).mp hAlign) S hS _ hu0.1)
  have hNonConst : top1 S (uStar 1) ≠ top1 S (uStar 0) := by
    have hd1 : ‖uStar 1 - uStar 0‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [uStar.orthonormal.1 1, uStar.orthonormal.1 0]; norm_num)
    intro heq; have hz_n := (spherical_contraction_unit_and_bound (uStar.orthonormal.1 0) hd1).1
    have h01 : normalizeVec (uStar 0 + (1 / 4 : ℝ) • (uStar 1 - uStar 0)) = uStar 0 := by
      rw [← show top1 S (uStar 1) = normalizeVec (uStar 0 + (1 / 4 : ℝ) • (uStar 1 - uStar 0))
        by simp [top1, huTop_S, hd1], heq]
      simp [top1, huTop_S, normalizeVec_def, uStar.orthonormal.1 0]
    have hcomp := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) h01
    simp only [normalizeVec_def, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
      show (uStar 0).ofLp 1 = 0 by simp [uStar], show (uStar 1).ofLp 1 = 1 by simp [uStar]]
      at hcomp
    have hnz : ‖uStar 0 + (1 / 4 : ℝ) • (uStar 1 - uStar 0)‖⁻¹ ≠ 0 := fun hinv ↦ by
      rw [normalizeVec_def, hinv, zero_smul, norm_zero] at hz_n; norm_num at hz_n
    exact hnz (by linarith)
  have hSup : ∀ k : Fin 3, workerContractionSup S top1 vInit F k < 1 := fun k ↦ by
    rw [workerContractionSup_def]; exact (csSup_le (a := (1 / 2 : ℝ))
      ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
      (by rintro _ ⟨_, -, rfl⟩; exact le_rfl)).trans_lt (by norm_num)
  obtain ⟨s, hs, _, _⟩ := exists_isValidStartSchedule lamStar
    (convRate_mem_Ioo fun k' ↦ (workerContractionSup_mem_Ioo hS hContr vInit k').2 hSup)
  exact ⟨hS, hEigen, hSA, hPos, hvInit, hNonConst, hContr, hAlign, hSup, s, hs,
    parallelDeflationVec_convergence le_rfl hS uStar lamStar hEigen hSA.antitone
      (fun j ↦ (hPos j).le) hContr hAlign hvInit hGap hSup hs⟩

end Papers.arxiv_2502_17615
