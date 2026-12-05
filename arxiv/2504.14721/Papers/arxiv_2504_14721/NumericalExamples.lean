module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao,
   Anqi Dong, Ren Wang, Can Chen, "Data-driven model order reduction for T-Product-Based
   dynamical systems", arXiv:2504.14721 (v1), https://arxiv.org/abs/2504.14721. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14721.TERA

/-!
# T-ERA Parameter & Complexity Comparisons, Image-Data Table, and Non-Vacuity Witness

This module formalizes the T-ERA parameter-count and computational-complexity comparisons (Remarks 5
and 6), the relative $\mathcal{H}_\infty$ error metric, the image-data parameter counts (Table IV),
and a concrete Schur-stable, controllable, observable, non-mode-3-even TPDS non-vacuity and
exact T-ERA recovery witness from Sections III-C and IV of `arXiv:2504.14721v1` under standard Lean
axioms.

## Main declarations

1. **Parameter counts and complexity comparisons (Remarks 5–6)**: `teraReducedOrder`,
   `eraUnfoldedReducedOrder`, `teraReduce_paramCount`, `linearSystemParamCount_mul_eq`,
   `tpdsParamCount_tera_le_era`, `tpdsParamCount_tera_lt_era`, `teraComplexity`,
   `eraUnfoldedComplexity`, `teraComplexity_le_two_mul_eraUnfoldedComplexity`,
   `teraComplexity_isBigO_eraUnfoldedComplexity`.
2. **Relative $\mathcal{H}_\infty$ error, Table IV counts, and non-vacuity witness (Section IV)**:
   `tpdsTransferDiffHInftyNorm`, `tpdsRelativeHInftyError`,
   `teraReduce_relativeHInftyError_eq_zero`, `teraImageParamCount`, `eraImageParamCount`,
   `eraMatchedOrderParamCount`, `tableIV_image_param_counts`, `witnessTPDS`,
   `witnessTPDS_not_isMode3Even_A`, `witnessTPDS_isSchurStable`, `witnessTPDS_isControllable`,
   `witnessTPDS_isObservable`, `witnessTPDS_hInftyNorm_pos`,
   `witnessTPDS_hankel_tsvd_and_tera_recovery`.

## Source correspondence

- Section III-C, Remarks 5–6 (lines 694–706): `teraReducedOrder`, `eraUnfoldedReducedOrder`,
  `teraReduce_paramCount`, `linearSystemParamCount_mul_eq`, `tpdsParamCount_tera_le_era`,
  `tpdsParamCount_tera_lt_era`, `teraComplexity`, `eraUnfoldedComplexity`,
  `teraComplexity_le_two_mul_eraUnfoldedComplexity`, `teraComplexity_isBigO_eraUnfoldedComplexity`.
- Section IV & Table IV (lines 741–745, 805–832): `tpdsTransferDiffHInftyNorm`,
  `tpdsRelativeHInftyError`, `teraReduce_relativeHInftyError_eq_zero`, `teraImageParamCount`,
  `eraImageParamCount`, `eraMatchedOrderParamCount`, `tableIV_image_param_counts`, `witnessTPDS`,
  `witnessTPDS_not_isMode3Even_A`, `witnessTPDS_isSchurStable`, `witnessTPDS_isControllable`,
  `witnessTPDS_isObservable`, `witnessTPDS_hInftyNorm_pos`,
  `witnessTPDS_hankel_tsvd_and_tera_recovery`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Kronecker Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. Parameter counts and complexity comparisons -/

/-- Reduced state order `r = \min(l(L+1) - k, m(T+1) - k)` obtained by truncating `k` singular
tuples from `\mathscr{H} \in \mathbb{R}^{l(L+1) \times m(T+1) \times s}`. -/
def teraReducedOrder (l m L T k : ℕ) : ℕ :=
  min (l * (L + 1) - k) (m * (T + 1) - k)

theorem teraReducedOrder_def (l m L T k : ℕ) :
    teraReducedOrder l m L T k = min (l * (L + 1) - k) (m * (T + 1) - k) := by rfl

@[simp, grind =] theorem teraReducedOrder_apply (l m L T k : ℕ) :
    teraReducedOrder l m L T k = min (l * (L + 1) - k) (m * (T + 1) - k) := by rfl

/-- Unfolded LTI reduced state order `\hat{r} = \min(l(L+1)s - k, m(T+1)s - k)` obtained by
truncating `k` singular values from the unfolded generalized Hankel matrix. -/
def eraUnfoldedReducedOrder (l m s L T k : ℕ) : ℕ :=
  min (l * (L + 1) * s - k) (m * (T + 1) * s - k)

theorem eraUnfoldedReducedOrder_def (l m s L T k : ℕ) :
    eraUnfoldedReducedOrder l m s L T k =
      min (l * (L + 1) * s - k) (m * (T + 1) * s - k) := by rfl

@[simp, grind =] theorem eraUnfoldedReducedOrder_apply (l m s L T k : ℕ) :
    eraUnfoldedReducedOrder l m s L T k =
      min (l * (L + 1) * s - k) (m * (T + 1) * s - k) := by rfl

/-- Total number of scalar parameters of a T-ERA reduced TPDS of order `r` matches T-BPOD:
`r^2 s + r m s + r l s`. -/
theorem teraReduce_paramCount (r m l s : ℕ) :
    tpdsParamCount r m l s = r ^ 2 * s + r * m * s + r * l * s :=
  tpdsParamCount_def r m l s

/-- Scaling identity connecting `linearSystemParamCount` at unfolded dimensions `(r * s, m * s,
l * s)` with `tpdsParamCount r m l s`. -/
theorem linearSystemParamCount_mul_eq (r m l s : ℕ) :
    linearSystemParamCount (r * s) (m * s) (l * s) = s * tpdsParamCount r m l s := by
  rw [linearSystemParamCount_def, tpdsParamCount_def]; ring

private lemma teraReducedOrder_mul_le_eraUnfoldedReducedOrder {l m s L T k : ℕ} (hs : 1 ≤ s) :
    teraReducedOrder l m L T k * s ≤ eraUnfoldedReducedOrder l m s L T k := by
  rw [teraReducedOrder_def, eraUnfoldedReducedOrder_def]
  refine le_min ?_ ?_
  · calc min (l * (L + 1) - k) (m * (T + 1) - k) * s
        ≤ (l * (L + 1) - k) * s := Nat.mul_le_mul_right s (min_le_left _ _)
      _ = l * (L + 1) * s - k * s := Nat.sub_mul _ _ _
      _ ≤ l * (L + 1) * s - k := Nat.sub_le_sub_left (Nat.le_mul_of_pos_right k hs) _
  · calc min (l * (L + 1) - k) (m * (T + 1) - k) * s
        ≤ (m * (T + 1) - k) * s := Nat.mul_le_mul_right s (min_le_right _ _)
      _ = m * (T + 1) * s - k * s := Nat.sub_mul _ _ _
      _ ≤ m * (T + 1) * s - k := Nat.sub_le_sub_left (Nat.le_mul_of_pos_right k hs) _

/-- Parameter count comparison: truncating `k` singular tuples in T-ERA uses at most as many
scalar parameters as truncating `k` singular values in standard unfolded ERA whenever `1 ≤ s`. -/
theorem tpdsParamCount_tera_le_era {l m s L T k : ℕ} (hs : 1 ≤ s) :
    tpdsParamCount (teraReducedOrder l m L T k) m l s ≤
      linearSystemParamCount (eraUnfoldedReducedOrder l m s L T k) (m * s) (l * s) := by
  set r := teraReducedOrder l m L T k
  set rhat := eraUnfoldedReducedOrder l m s L T k
  have hrs : r * s ≤ rhat := teraReducedOrder_mul_le_eraUnfoldedReducedOrder hs
  have hr_le : r ≤ r * s := Nat.le_mul_of_pos_right r hs
  rw [tpdsParamCount_def, linearSystemParamCount_def, sq, sq]
  have h1 : r * r * s ≤ rhat * rhat := by
    calc r * r * s = r * (r * s) := by ring
      _ ≤ (r * s) * (r * s) := Nat.mul_le_mul_right _ hr_le
      _ ≤ rhat * rhat := Nat.mul_le_mul hrs hrs
  have h2 : r * m * s ≤ rhat * (m * s) := by
    calc r * m * s = (r * s) * m := by ring
      _ ≤ rhat * m := Nat.mul_le_mul_right m hrs
      _ ≤ rhat * (m * s) := Nat.mul_le_mul_left rhat (Nat.le_mul_of_pos_right m hs)
  have h3 : r * l * s ≤ rhat * (l * s) := by
    calc r * l * s = (r * s) * l := by ring
      _ ≤ rhat * l := Nat.mul_le_mul_right l hrs
      _ ≤ rhat * (l * s) := Nat.mul_le_mul_left rhat (Nat.le_mul_of_pos_right l hs)
  omega

/-- Strict parameter reduction for T-ERA over standard unfolded ERA whenever `s ≥ 2` and the
T-ERA reduced order `teraReducedOrder l m L T k` is positive. -/
theorem tpdsParamCount_tera_lt_era {l m s L T k : ℕ} (hs : 2 ≤ s)
    (hkL : k < l * (L + 1)) (hkT : k < m * (T + 1)) :
    tpdsParamCount (teraReducedOrder l m L T k) m l s <
      linearSystemParamCount (eraUnfoldedReducedOrder l m s L T k) (m * s) (l * s) := by
  set r := teraReducedOrder l m L T k
  set rhat := eraUnfoldedReducedOrder l m s L T k
  have hr_pos : 0 < r := lt_min (Nat.sub_pos_of_lt hkL) (Nat.sub_pos_of_lt hkT)
  have hrs : r * s ≤ rhat := teraReducedOrder_mul_le_eraUnfoldedReducedOrder (by omega)
  have hr_lt : r < r * s := by
    have h2r : r < r * 2 := by omega
    exact lt_of_lt_of_le h2r (Nat.mul_le_mul_left r hs)
  rw [tpdsParamCount_def, linearSystemParamCount_def, sq, sq]
  have h1 : r * r * s < rhat * rhat := by
    calc r * r * s = r * (r * s) := by ring
      _ < (r * s) * (r * s) := Nat.mul_lt_mul_of_pos_right hr_lt (by positivity)
      _ ≤ rhat * rhat := Nat.mul_le_mul hrs hrs
  have h2 : r * m * s ≤ rhat * (m * s) := by
    calc r * m * s = (r * s) * m := by ring
      _ ≤ rhat * m := Nat.mul_le_mul_right m hrs
      _ ≤ rhat * (m * s) := Nat.mul_le_mul_left rhat (Nat.le_mul_of_pos_right m (by omega))
  have h3 : r * l * s ≤ rhat * (l * s) := by
    calc r * l * s = (r * s) * l := by ring
      _ ≤ rhat * l := Nat.mul_le_mul_right l hrs
      _ ≤ rhat * (l * s) := Nat.mul_le_mul_left rhat (Nat.le_mul_of_pos_right l (by omega))
  omega

/-- Leading operation count of T-ERA in the regime `m T < l L`:
`m * T * l * L * s * log s + m ^ 2 * T ^ 2 * l * L * s`. -/
noncomputable def teraComplexity (m T l L s : ℕ) : ℝ :=
  ((m * T * l * L : ℕ) : ℝ) * (s : ℝ) * Real.log s +
    ((m ^ 2 * T ^ 2 * l * L * s : ℕ) : ℝ)

theorem teraComplexity_def (m T l L s : ℕ) :
    teraComplexity m T l L s =
      ((m * T * l * L : ℕ) : ℝ) * (s : ℝ) * Real.log s +
        ((m ^ 2 * T ^ 2 * l * L * s : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem teraComplexity_apply (m T l L s : ℕ) :
    teraComplexity m T l L s =
      ((m * T * l * L : ℕ) : ℝ) * (s : ℝ) * Real.log s +
        ((m ^ 2 * T ^ 2 * l * L * s : ℕ) : ℝ) := by rfl

/-- Leading operation count of standard ERA on the unfolded LTI system:
`m ^ 2 * T ^ 2 * l * L * s ^ 3`. -/
noncomputable def eraUnfoldedComplexity (m T l L s : ℕ) : ℝ :=
  ((m ^ 2 * T ^ 2 * l * L * s ^ 3 : ℕ) : ℝ)

theorem eraUnfoldedComplexity_def (m T l L s : ℕ) :
    eraUnfoldedComplexity m T l L s = ((m ^ 2 * T ^ 2 * l * L * s ^ 3 : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem eraUnfoldedComplexity_apply (m T l L s : ℕ) :
    eraUnfoldedComplexity m T l L s = ((m ^ 2 * T ^ 2 * l * L * s ^ 3 : ℕ) : ℝ) := by rfl

/-- Explicit complexity domination: for all `m, T, l, L, s : ℕ`, `teraComplexity` is bounded by
`2 * eraUnfoldedComplexity`. -/
theorem teraComplexity_le_two_mul_eraUnfoldedComplexity (m T l L s : ℕ) :
    teraComplexity m T l L s ≤ 2 * eraUnfoldedComplexity m T l L s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hlog : Real.log s ≤ s := Real.log_le_self (Nat.cast_nonneg s)
    have hs13 : s ≤ s ^ 3 := by
      have hs2 : 1 ≤ s * s := Nat.mul_pos hs hs
      calc s = s * 1 := (mul_one s).symm
        _ ≤ s * (s * s) := Nat.mul_le_mul_left s hs2
        _ = s ^ 3 := by ring
    have hnat1 : m * T * l * L * s * s ≤ m ^ 2 * T ^ 2 * l * L * s ^ 3 := by
      have hmT : m * T ≤ m ^ 2 * T ^ 2 := by
        rw [show m ^ 2 * T ^ 2 = (m * T) ^ 2 by ring]
        exact Nat.le_self_pow (by decide) _
      have hs23 : s * s ≤ s ^ 3 := by nlinarith
      calc m * T * l * L * s * s = (m * T) * (l * L) * (s * s) := by ring
        _ ≤ (m ^ 2 * T ^ 2) * (l * L) * s ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hmT) hs23
        _ = m ^ 2 * T ^ 2 * l * L * s ^ 3 := by ring
    have hnat2 : m ^ 2 * T ^ 2 * l * L * s ≤ m ^ 2 * T ^ 2 * l * L * s ^ 3 :=
      Nat.mul_le_mul_left _ hs13
    have hterm1 :
        ((m * T * l * L : ℕ) : ℝ) * (s : ℝ) * Real.log s ≤ eraUnfoldedComplexity m T l L s := by
      have hmul :
          ((m * T * l * L : ℕ) : ℝ) * (s : ℝ) * Real.log s ≤
            ((m * T * l * L : ℕ) : ℝ) * (s : ℝ) * (s : ℝ) := by gcongr
      have hcast :
          ((m * T * l * L : ℕ) : ℝ) * (s : ℝ) * (s : ℝ) ≤ eraUnfoldedComplexity m T l L s := by
        rw [eraUnfoldedComplexity_def]; exact_mod_cast hnat1
      exact hmul.trans hcast
    have hterm2 :
        ((m ^ 2 * T ^ 2 * l * L * s : ℕ) : ℝ) ≤ eraUnfoldedComplexity m T l L s := by
      rw [eraUnfoldedComplexity_def]; exact_mod_cast hnat2
    rw [teraComplexity_def]; linarith

/-- Asymptotic complexity bound: as `s → ∞`, `teraComplexity` is `O(eraUnfoldedComplexity)`. -/
theorem teraComplexity_isBigO_eraUnfoldedComplexity (m T l L : ℕ) :
    (fun s : ℕ ↦ teraComplexity m T l L s) =O[Filter.atTop]
      (fun s : ℕ ↦ eraUnfoldedComplexity m T l L s) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with s hs
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg (Nat.one_le_cast.mpr hs)
  have ht0 : 0 ≤ teraComplexity m T l L s := by rw [teraComplexity_def]; positivity
  have he0 : 0 ≤ eraUnfoldedComplexity m T l L s := by rw [eraUnfoldedComplexity_def]; positivity
  rw [Real.norm_of_nonneg ht0, Real.norm_of_nonneg he0]
  exact teraComplexity_le_two_mul_eraUnfoldedComplexity m T l L s

private lemma vecMul_inj_of_mul_eq_one {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    {M N : Matrix α α R} (hMN : M * N = 1) : Function.Injective fun v ↦ v ᵥ* M := fun x y h ↦ by
  simpa [Matrix.vecMul_vecMul, hMN] using congrArg (· ᵥ* N) h

/-! ### 2. Relative $\mathcal{H}_\infty$ error, image-data counts, and non-vacuity witness -/

/-- Absolute `\mathcal{H}_\infty` model-reduction error
`\|\mathscr{G}(z) - \mathscr{G}_{\text{red}}(z)\|_\infty`. -/
noncomputable def tpdsTransferDiffHInftyNorm {n r m l s : ℕ}
    (sys : TPDS n m l s ℝ) (sys_red : TPDS r m l s ℝ) : ℝ :=
  transferHInftyNorm fun z ↦ tpdsTransferFun sys z - tpdsTransferFun sys_red z

theorem tpdsTransferDiffHInftyNorm_def {n r m l s : ℕ}
    (sys : TPDS n m l s ℝ) (sys_red : TPDS r m l s ℝ) :
    tpdsTransferDiffHInftyNorm sys sys_red =
      transferHInftyNorm fun z ↦ tpdsTransferFun sys z - tpdsTransferFun sys_red z := by rfl

@[simp, grind =] theorem tpdsTransferDiffHInftyNorm_apply {n r m l s : ℕ}
    (sys : TPDS n m l s ℝ) (sys_red : TPDS r m l s ℝ) :
    tpdsTransferDiffHInftyNorm sys sys_red =
      transferHInftyNorm fun z ↦ tpdsTransferFun sys z - tpdsTransferFun sys_red z := by rfl

theorem tpdsTransferDiffHInftyNorm_nonneg {n r m l s : ℕ}
    (sys : TPDS n m l s ℝ) (sys_red : TPDS r m l s ℝ) :
    0 ≤ tpdsTransferDiffHInftyNorm sys sys_red :=
  transferHInftyNorm_nonneg _

theorem tpdsTransferDiffHInftyNorm_self {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    tpdsTransferDiffHInftyNorm sys sys = 0 := by
  rw [tpdsTransferDiffHInftyNorm_def, transferHInftyNorm_def]
  have hzero :
      (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
          ‖(bcirc (tpdsTransferFun sys (Complex.exp (Complex.I * ω)) -
              tpdsTransferFun sys
                (Complex.exp (Complex.I * ω)))).toEuclideanLin.toContinuousLinearMap‖) =
        {0} := by
    ext x
    simp only [sub_self, bcirc_zero, map_zero, norm_zero, Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm,
      fun h ↦ ⟨⟨0, ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩⟩, h.symm⟩⟩
  rw [hzero, csSup_singleton]

/-- Relative `\mathcal{H}_\infty` model-reduction error
`\|\mathscr{G}(z) - \mathscr{G}_{\text{red}}(z)\|_\infty / \|\mathscr{G}(z)\|_\infty`. -/
noncomputable def tpdsRelativeHInftyError {n r m l s : ℕ}
    (sys : TPDS n m l s ℝ) (sys_red : TPDS r m l s ℝ) : ℝ :=
  tpdsTransferDiffHInftyNorm sys sys_red / tpdsHInftyNorm sys

theorem tpdsRelativeHInftyError_def {n r m l s : ℕ}
    (sys : TPDS n m l s ℝ) (sys_red : TPDS r m l s ℝ) :
    tpdsRelativeHInftyError sys sys_red =
      tpdsTransferDiffHInftyNorm sys sys_red / tpdsHInftyNorm sys := by rfl

@[simp, grind =] theorem tpdsRelativeHInftyError_apply {n r m l s : ℕ}
    (sys : TPDS n m l s ℝ) (sys_red : TPDS r m l s ℝ) :
    tpdsRelativeHInftyError sys sys_red =
      tpdsTransferDiffHInftyNorm sys sys_red / tpdsHInftyNorm sys := by rfl

theorem tpdsRelativeHInftyError_nonneg {n r m l s : ℕ}
    (sys : TPDS n m l s ℝ) (sys_red : TPDS r m l s ℝ) :
    0 ≤ tpdsRelativeHInftyError sys sys_red :=
  div_nonneg (tpdsTransferDiffHInftyNorm_nonneg sys sys_red) (transferHInftyNorm_nonneg _)

theorem tpdsRelativeHInftyError_self {n m l s : ℕ} (sys : TPDS n m l s ℝ) :
    tpdsRelativeHInftyError sys sys = 0 := by
  rw [tpdsRelativeHInftyError_def, tpdsTransferDiffHInftyNorm_self, zero_div]

/-- Exact order-`n` T-ERA achieves zero relative `\mathcal{H}_\infty` error for any Schur-stable
TPDS. -/
theorem teraReduce_relativeHInftyError_eq_zero {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re)
    (hStab : IsTPDSSchurStable sys) :
    tpdsRelativeHInftyError sys (teraReduce (tpdsMarkovParam sys) U S V) = 0 := by
  have hdiff : tpdsTransferDiffHInftyNorm sys (teraReduce (tpdsMarkovParam sys) U S V) = 0 := by
    refine le_antisymm ?_ (tpdsTransferDiffHInftyNorm_nonneg _ _)
    refine transferHInftyNorm_le_of_fourierBlock_le le_rfl fun k z hz ↦ ?_
    have heq := teraReduce_transferFun_eq sys hTSVD hS_re hS_pos
      (hStab.isUnit_smul_one_sub_realFourierBlock hz.ge)
    simp [heq]
  rw [tpdsRelativeHInftyError_def, hdiff, zero_div]

/-- T-ERA parameter count for snapshot dimensions `(l, m, s, L, T)` with `k` truncated singular
tuples. -/
def teraImageParamCount (l m s L T k : ℕ) : ℕ :=
  tpdsParamCount (teraReducedOrder l m L T k) m l s

theorem teraImageParamCount_def (l m s L T k : ℕ) :
    teraImageParamCount l m s L T k =
      tpdsParamCount (teraReducedOrder l m L T k) m l s := by rfl

@[simp, grind =] theorem teraImageParamCount_apply (l m s L T k : ℕ) :
    teraImageParamCount l m s L T k =
      tpdsParamCount (teraReducedOrder l m L T k) m l s := by rfl

/-- Standard unfolded ERA parameter count for snapshot dimensions `(l, m, s, L, T)` with `k`
truncated singular values. -/
def eraImageParamCount (l m s L T k : ℕ) : ℕ :=
  linearSystemParamCount (eraUnfoldedReducedOrder l m s L T k) (m * s) (l * s)

theorem eraImageParamCount_def (l m s L T k : ℕ) :
    eraImageParamCount l m s L T k =
      linearSystemParamCount (eraUnfoldedReducedOrder l m s L T k) (m * s) (l * s) := by rfl

@[simp, grind =] theorem eraImageParamCount_apply (l m s L T k : ℕ) :
    eraImageParamCount l m s L T k =
      linearSystemParamCount (eraUnfoldedReducedOrder l m s L T k) (m * s) (l * s) := by rfl

/-- Standard unfolded ERA parameter count matched to the unfolded state-space dimension
`s * teraReducedOrder l m L T k` (equivalently truncating `s * k` singular values). -/
def eraMatchedOrderParamCount (l m s L T k : ℕ) : ℕ :=
  linearSystemParamCount (s * teraReducedOrder l m L T k) (m * s) (l * s)

theorem eraMatchedOrderParamCount_def (l m s L T k : ℕ) :
    eraMatchedOrderParamCount l m s L T k =
      linearSystemParamCount (s * teraReducedOrder l m L T k) (m * s) (l * s) := by rfl

@[simp, grind =] theorem eraMatchedOrderParamCount_apply (l m s L T k : ℕ) :
    eraMatchedOrderParamCount l m s L T k =
      linearSystemParamCount (s * teraReducedOrder l m L T k) (m * s) (l * s) := by rfl

/-- Verification of the image-data parameter counts for `l = m = 5`, `s = 3`, `L = T = 10` across
all six truncation levels `k ∈ {0, 10, 20, 30, 40, 50}`, covering both the matched unfolded
state-space ERA counts (`3 * T-ERA`) and strict superiority over single-value truncation
`eraImageParamCount`. -/
theorem tableIV_image_param_counts :
    (teraImageParamCount 5 5 3 10 10 0 = 10725 ∧
        eraMatchedOrderParamCount 5 5 3 10 10 0 = 32175) ∧
      (teraImageParamCount 5 5 3 10 10 10 = 7425 ∧
        eraMatchedOrderParamCount 5 5 3 10 10 10 = 22275 ∧
        teraImageParamCount 5 5 3 10 10 10 < eraImageParamCount 5 5 3 10 10 10) ∧
      (teraImageParamCount 5 5 3 10 10 20 = 4725 ∧
        eraMatchedOrderParamCount 5 5 3 10 10 20 = 14175 ∧
        teraImageParamCount 5 5 3 10 10 20 < eraImageParamCount 5 5 3 10 10 20) ∧
      (teraImageParamCount 5 5 3 10 10 30 = 2625 ∧
        eraMatchedOrderParamCount 5 5 3 10 10 30 = 7875 ∧
        teraImageParamCount 5 5 3 10 10 30 < eraImageParamCount 5 5 3 10 10 30) ∧
      (teraImageParamCount 5 5 3 10 10 40 = 1125 ∧
        eraMatchedOrderParamCount 5 5 3 10 10 40 = 3375 ∧
        teraImageParamCount 5 5 3 10 10 40 < eraImageParamCount 5 5 3 10 10 40) ∧
      (teraImageParamCount 5 5 3 10 10 50 = 225 ∧
        eraMatchedOrderParamCount 5 5 3 10 10 50 = 675 ∧
        teraImageParamCount 5 5 3 10 10 50 < eraImageParamCount 5 5 3 10 10 50) := by
  simp only [teraImageParamCount_def, eraImageParamCount_def, eraMatchedOrderParamCount_def,
    teraReducedOrder_def, eraUnfoldedReducedOrder_def, tpdsParamCount_def,
    linearSystemParamCount_def]
  decide

/-- Genuine non-trivial real TPDS witness of order `n = 2, m = 1, l = 1, s = 3` that is
non-mode-3-even, Schur stable, controllable, observable, and has distinct nonzero Hankel singular
values across all Fourier frequency blocks. -/
noncomputable def witnessTPDS : TPDS 2 1 1 3 ℝ where
  A := fun d ↦
    if d = 0 then !![0, 1 / 2; 0, 0]
    else if d = 1 then !![0, 1 / 4; 0, 0]
    else 0
  B := fun d ↦ if d = 0 then !![0; 1] else 0
  C := fun d ↦ if d = 0 then !![1, 1] else 0

theorem witnessTPDS_def :
    witnessTPDS =
      { A := fun d ↦
          if d = 0 then !![0, 1 / 2; 0, 0]
          else if d = 1 then !![0, 1 / 4; 0, 0]
          else 0
        B := fun d ↦ if d = 0 then !![0; 1] else 0
        C := fun d ↦ if d = 0 then !![1, 1] else 0 } := by rfl

/-- `witnessTPDS.A` is genuinely non-mode-3-even (`s = 3`). -/
theorem witnessTPDS_not_isMode3Even_A : ¬ IsMode3Even witnessTPDS.A := by
  intro h
  have h1 := congrFun (congrFun (h 1) 0) 1
  have hneg : -(1 : Fin 3) = 2 := rfl
  rw [hneg] at h1
  have hv2 : witnessTPDS.A 2 0 1 = 0 := by simp [witnessTPDS_def]
  have hv1 : witnessTPDS.A 1 0 1 = 1 / 4 := by simp [witnessTPDS_def]
  rw [hv2, hv1] at h1
  norm_num at h1

private lemma witnessTPDS_tProd_A_A : tProd witnessTPDS.A witnessTPDS.A = 0 := by
  ext d i j
  rw [tProd_frontalSlice]
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [witnessTPDS_def] <;> split_ifs <;> simp

private lemma witnessTPDS_tPow_A_ge_two (j : ℕ) : tPow witnessTPDS.A (j + 2) = 0 := by
  induction j with
  | zero => rw [tPow_succ, tPow_one, witnessTPDS_tProd_A_A]
  | succ j ih => rw [tPow_succ, ih, zero_tProd]

private lemma realFourierBlock_witnessA_sq (k : Fin 3) :
    (realFourierBlock witnessTPDS.A k) ^ 2 = 0 := by
  rw [sq, ← realFourierBlock_tProd, witnessTPDS_tProd_A_A, realFourierBlock_zero]

/-- `witnessTPDS` is Schur stable (its block-circulant state matrix is nilpotent of index `2`). -/
theorem witnessTPDS_isSchurStable : IsTPDSSchurStable witnessTPDS := by
  rw [isTPDSSchurStable_iff]
  refine IsNilpotent.isSchurStable ⟨2, ?_⟩
  rw [← bcirc_tPow, tPow_succ, tPow_one, witnessTPDS_tProd_A_A, bcirc_zero]

private lemma realFourierBlock_witnessA_entry (k : Fin 3) :
    realFourierBlock witnessTPDS.A k 0 0 = 0 ∧
      realFourierBlock witnessTPDS.A k 1 0 = 0 ∧
      realFourierBlock witnessTPDS.A k 1 1 = 0 ∧
      realFourierBlock witnessTPDS.A k 0 1 =
        (1 / 2 : ℂ) + (1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [realFourierBlock_def, fourierBlock_apply, Fin.sum_univ_three]; simp [witnessTPDS_def])
  ring

private lemma witnessA_entry_ne_zero (k : Fin 3) :
    realFourierBlock witnessTPDS.A k 0 1 ≠ 0 := by
  rw [(realFourierBlock_witnessA_entry k).2.2.2]
  intro hzero
  have hexp_norm :
      ‖(1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 3)‖ = 1 / 4 := by
    have harg :
        2 * Real.pi * Complex.I * (k : ℂ) / 3 =
          ((2 * Real.pi * (k : ℝ) / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  have heq : (1 / 2 : ℂ) = -((1 / 4 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 3)) :=
    eq_neg_of_add_eq_zero_left hzero
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [heq, norm_neg, hexp_norm] at hnorm
  norm_num at hnorm

private lemma realFourierBlock_witnessB (k : Fin 3) :
    realFourierBlock witnessTPDS.B k = !![0; 1] := by
  ext i j
  fin_cases i
  · fin_cases j; rw [realFourierBlock_def, fourierBlock_apply, Fin.sum_univ_three]
    simp [witnessTPDS_def]
  · fin_cases j; rw [realFourierBlock_def, fourierBlock_apply, Fin.sum_univ_three]
    simp [witnessTPDS_def]

private lemma realFourierBlock_witnessC (k : Fin 3) :
    realFourierBlock witnessTPDS.C k = !![1, 1] := by
  ext i j
  fin_cases i; fin_cases j
  · rw [realFourierBlock_def, fourierBlock_apply, Fin.sum_univ_three]; simp [witnessTPDS_def]
  · rw [realFourierBlock_def, fourierBlock_apply, Fin.sum_univ_three]; simp [witnessTPDS_def]

private lemma realFourierBlock_witnessA_mul_B (k : Fin 3) :
    realFourierBlock witnessTPDS.A k * realFourierBlock witnessTPDS.B k =
      !![realFourierBlock witnessTPDS.A k 0 1; 0] := by
  obtain ⟨h00, h10, h11, _⟩ := realFourierBlock_witnessA_entry k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, realFourierBlock_witnessB, h00, h10, h11]

private lemma realFourierBlock_witnessC_mul_A (k : Fin 3) :
    realFourierBlock witnessTPDS.C k * realFourierBlock witnessTPDS.A k =
      !![0, realFourierBlock witnessTPDS.A k 0 1] := by
  obtain ⟨h00, h10, h11, _⟩ := realFourierBlock_witnessA_entry k
  ext i j
  fin_cases i; fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, realFourierBlock_witnessC, h00, h10, h11]

/-- `witnessTPDS` is controllable. -/
theorem witnessTPDS_isControllable : IsTPDSControllable witnessTPDS := by
  have hzero : ∀ j : ℕ, 2 ≤ j → ctrlGramianTerm witnessTPDS j = 0 := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [ctrlGramianTerm_def, witnessTPDS_tPow_A_ge_two m, zero_tProd, zero_tProd]
  have hsum : HasSummableCtrlGramian witnessTPDS := fun d i j ↦
    summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
      have hk2 : 2 ≤ k := by simp at hk; omega
      simp [hzero k hk2]
  refine ⟨hsum, (posDef_bcirc_iff_posDef_realFourierBlock _).mpr fun k ↦ ?_⟩
  have hW : ctrlGramian witnessTPDS =
      ctrlGramianTerm witnessTPDS 0 + ctrlGramianTerm witnessTPDS 1 := by
    ext d i j
    rw [Pi.add_apply, Matrix.add_apply, ctrlGramian_apply,
      tsum_eq_sum (s := Finset.range 2) fun m hm ↦ by
        have hm2 : 2 ≤ m := by simp at hm; omega
        simp [hzero m hm2],
      Finset.sum_range_succ, Finset.sum_range_one]
  have hWk : realFourierBlock (ctrlGramian witnessTPDS) k =
      Matrix.diagonal ![(Complex.normSq (realFourierBlock witnessTPDS.A k 0 1) : ℂ), 1] := by
    rw [hW, realFourierBlock_add, ctrlGramianTerm_zero, ctrlGramianTerm_eq_tProd_tTranspose,
      tPow_one, realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose,
      realFourierBlock_tTranspose, realFourierBlock_witnessB, realFourierBlock_tProd,
      realFourierBlock_witnessA_mul_B]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Complex.mul_conj]
  rw [hWk]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> dsimp
  · exact Complex.zero_lt_real.mpr (Complex.normSq_pos.mpr (witnessA_entry_ne_zero k))
  · exact zero_lt_one

/-- `witnessTPDS` is observable. -/
theorem witnessTPDS_isObservable : IsTPDSObservable witnessTPDS := by
  have hzero : ∀ j : ℕ, 2 ≤ j → obsGramianTerm witnessTPDS j = 0 := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [obsGramianTerm_def, witnessTPDS_tPow_A_ge_two m, tProd_zero, tProd_zero]
  have hsum : HasSummableObsGramian witnessTPDS := fun d i j ↦
    summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ by
      have hk2 : 2 ≤ k := by simp at hk; omega
      simp [hzero k hk2]
  refine ⟨hsum, (posDef_bcirc_iff_posDef_realFourierBlock _).mpr fun k ↦ ?_⟩
  have hW : obsGramian witnessTPDS =
      obsGramianTerm witnessTPDS 0 + obsGramianTerm witnessTPDS 1 := by
    ext d i j
    rw [Pi.add_apply, Matrix.add_apply, obsGramian_apply,
      tsum_eq_sum (s := Finset.range 2) fun m hm ↦ by
        have hm2 : 2 ≤ m := by simp at hm; omega
        simp [hzero m hm2],
      Finset.sum_range_succ, Finset.sum_range_one]
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![1, (Complex.normSq (realFourierBlock witnessTPDS.A k 0 1) : ℂ)]
  have hWk : realFourierBlock (obsGramian witnessTPDS) k = L * D * Lᴴ := by
    rw [hW, realFourierBlock_add, obsGramianTerm_zero, obsGramianTerm_eq_tTranspose_tProd,
      tPow_one, realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose,
      realFourierBlock_tTranspose, realFourierBlock_witnessC, realFourierBlock_tProd,
      realFourierBlock_witnessC_mul_A]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, D, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.diagonal_apply,
        Matrix.of_apply, Complex.conj_mul', Complex.normSq_eq_norm_sq]
  have hD : D.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> dsimp
    · exact zero_lt_one
    · exact Complex.zero_lt_real.mpr (Complex.normSq_pos.mpr (witnessA_entry_ne_zero k))
  have hL_inv : L * !![1, 0; -1, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hWk]
  exact hD.mul_mul_conjTranspose_same (vecMul_inj_of_mul_eq_one hL_inv)

/-- `witnessTPDS` has strictly positive `\mathcal{H}_\infty` norm (`tpdsHInftyNorm ≥ 7 / 4`),
confirming well-definedness of `tpdsRelativeHInftyError`. -/
theorem witnessTPDS_hInftyNorm_pos : 0 < tpdsHInftyNorm witnessTPDS := by
  rw [tpdsHInftyNorm_eq_max_fourier witnessTPDS_isSchurStable]
  have hω0 : (0 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hle_sup :
      ‖LinearMap.toContinuousLinearMap
          (fourierBlock (tpdsTransferFun witnessTPDS 1) 0).toEuclideanLin‖ ≤
        Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 ↦
          sSup (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
            ‖LinearMap.toContinuousLinearMap
              (fourierBlock (tpdsTransferFun witnessTPDS
                (Complex.exp (Complex.I * ω))) k).toEuclideanLin‖) := by
    refine le_trans ?_ (Finset.le_sup' (fun k : Fin 3 ↦
      sSup (Set.range fun ω : Set.Ioc (-Real.pi) Real.pi ↦
        ‖LinearMap.toContinuousLinearMap
          (fourierBlock (tpdsTransferFun witnessTPDS
            (Complex.exp (Complex.I * ω))) k).toEuclideanLin‖))
      (Finset.mem_univ 0))
    exact le_csSup (witnessTPDS_isSchurStable.bddAbove_fourierBlock_tpdsTransferFun 0)
      ⟨⟨0, hω0⟩, by simp⟩
  have hz1 : ∀ k : Fin 3,
      IsUnit ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - realFourierBlock witnessTPDS.A k) :=
    witnessTPDS_isSchurStable.isUnit_smul_one_sub_realFourierBlock (by simp)
  have hA0 : realFourierBlock witnessTPDS.A 0 = !![0, 3 / 4; 0, 0] := by
    obtain ⟨h00, h10, h11, h01⟩ := realFourierBlock_witnessA_entry 0
    ext i j; fin_cases i <;> fin_cases j <;> dsimp
    · exact h00
    · rw [h01]; norm_num
    · exact h10
    · exact h11
  have hinv0 :
      ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - realFourierBlock witnessTPDS.A 0)⁻¹ =
        !![1, 3 / 4; 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [one_smul, hA0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hG0 : fourierBlock (tpdsTransferFun witnessTPDS 1) 0 = !![(7 / 4 : ℂ)] := by
    rw [fourierBlock_tpdsTransferFun witnessTPDS hz1 0, realFourierBlock_witnessC,
      realFourierBlock_witnessB, hinv0]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hpos_val :
      (7 / 4 : ℝ) ≤
        ‖LinearMap.toContinuousLinearMap
          (fourierBlock (tpdsTransferFun witnessTPDS 1) 0).toEuclideanLin‖ := by
    let v : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
    have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_eq_of_L2]
    have hGv :
        ‖LinearMap.toContinuousLinearMap
          (fourierBlock (tpdsTransferFun witnessTPDS 1) 0).toEuclideanLin v‖ = 7 / 4 := by
      rw [hG0]
      suffices h :
          ‖LinearMap.toContinuousLinearMap
            (!![(7 / 4 : ℂ)]).toEuclideanLin v‖ = √((7 / 4 : ℝ) ^ 2) by
        rw [h, Real.sqrt_sq (by norm_num)]
      simp [v, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.norm_eq_of_L2]
    calc (7 / 4 : ℝ) =
          ‖LinearMap.toContinuousLinearMap
            (fourierBlock (tpdsTransferFun witnessTPDS 1) 0).toEuclideanLin v‖ := hGv.symm
      _ ≤ ‖LinearMap.toContinuousLinearMap
            (fourierBlock (tpdsTransferFun witnessTPDS 1) 0).toEuclideanLin‖ * ‖v‖ :=
          (LinearMap.toContinuousLinearMap
            (fourierBlock (tpdsTransferFun witnessTPDS 1) 0).toEuclideanLin).le_opNorm v
      _ = ‖LinearMap.toContinuousLinearMap
            (fourierBlock (tpdsTransferFun witnessTPDS 1) 0).toEuclideanLin‖ := by rw [hv, mul_one]
  linarith

private lemma realFourierBlock_witnessHankel (k : Fin 3) :
    realFourierBlock (genHankelTensor (tpdsMarkovParam witnessTPDS) 1 1 0) k =
      !![1, realFourierBlock witnessTPDS.A k 0 1;
        realFourierBlock witnessTPDS.A k 0 1, 0] := by
  have hZ0 : realFourierBlock (tpdsMarkovParam witnessTPDS 0) k = !![1] := by
    rw [realFourierBlock_tpdsMarkovParam, pow_zero, Matrix.mul_one, realFourierBlock_witnessC,
      realFourierBlock_witnessB]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hZ1 : realFourierBlock (tpdsMarkovParam witnessTPDS 1) k =
      !![realFourierBlock witnessTPDS.A k 0 1] := by
    rw [realFourierBlock_tpdsMarkovParam, pow_one, Matrix.mul_assoc, realFourierBlock_witnessC,
      realFourierBlock_witnessA_mul_B]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hZ2 : realFourierBlock (tpdsMarkovParam witnessTPDS 2) k = 0 := by
    rw [realFourierBlock_tpdsMarkovParam, realFourierBlock_witnessA_sq, Matrix.mul_zero,
      Matrix.zero_mul]
  have hblk : ∀ (a b : Fin 2) (d : Fin 3),
      genHankelTensor (tpdsMarkovParam witnessTPDS) 1 1 0 d a b =
        tpdsMarkovParam witnessTPDS (a.val + b.val) d 0 0 := fun a b d ↦ by
    rw [genHankelTensor_apply]; fin_cases a <;> fin_cases b <;> rfl
  ext i j
  simp only [realFourierBlock_def, fourierBlock_apply, mapTensor3_apply, hblk]
  fin_cases i <;> fin_cases j <;> dsimp
  · simpa [realFourierBlock_def, fourierBlock_apply] using congrFun (congrFun hZ0 0) 0
  · simpa [realFourierBlock_def, fourierBlock_apply] using congrFun (congrFun hZ1 0) 0
  · simpa [realFourierBlock_def, fourierBlock_apply] using congrFun (congrFun hZ1 0) 0
  · simpa [realFourierBlock_def, fourierBlock_apply] using congrFun (congrFun hZ2 0) 0

/-- Joint non-vacuity and exact T-ERA realization witness: the generalized Hankel tensor
`\mathscr{H}` (`L = T = 1`) of `witnessTPDS` admits a real T-SVD with strictly positive distinct
singular values `0 < σ k 1 < σ k 0` in every Fourier frequency block, and T-ERA recovers every
Markov parameter, Schur stability, controllability, observability, and zero relative
`\mathcal{H}_\infty` error. -/
theorem witnessTPDS_hankel_tsvd_and_tera_recovery :
    ∃ (U : Tensor3 (1 * (1 + 1)) 2 3 ℝ) (S : Tensor3 2 2 3 ℝ)
      (V : Tensor3 (1 * (1 + 1)) 2 3 ℝ) (σ : Fin 3 → Fin 2 → ℝ),
      IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam witnessTPDS) 1 1 0) U S V ∧
        (∀ (k : Fin 3) (i : Fin 2), (realFourierBlock S k i i).im = 0 ∧
          0 < (realFourierBlock S k i i).re) ∧
        (∀ k : Fin 3, 0 < σ k 1 ∧ σ k 1 < σ k 0) ∧
        (∀ j : ℕ,
          tpdsMarkovParam (teraReduce (L := 1) (T := 1) (tpdsMarkovParam witnessTPDS) U S V) j =
            tpdsMarkovParam witnessTPDS j) ∧
        IsTPDSSchurStable (teraReduce (L := 1) (T := 1) (tpdsMarkovParam witnessTPDS) U S V) ∧
        IsTPDSControllable (teraReduce (L := 1) (T := 1) (tpdsMarkovParam witnessTPDS) U S V) ∧
        IsTPDSObservable (teraReduce (L := 1) (T := 1) (tpdsMarkovParam witnessTPDS) U S V) ∧
        tpdsRelativeHInftyError witnessTPDS
          (teraReduce (L := 1) (T := 1) (tpdsMarkovParam witnessTPDS) U S V) = 0 := by
  let H : Tensor3 2 2 3 ℝ := genHankelTensor (tpdsMarkovParam witnessTPDS) 1 1 0
  obtain ⟨U, S, V, σ₀, ⟨hU, hV, hFDiag, hH⟩, hσ_nonneg, hσ_anti, _, hS_blk, _⟩ :=
    exists_real_tsvd H
  let σ : Fin 3 → Fin 2 → ℝ := fun k i ↦ σ₀ k (Fin.cast (Nat.min_self 2).symm i)
  have hTSVD : IsTruncatedTSVD H U S V :=
    ⟨hU.hasTOrthogonalCols, hV.hasTOrthogonalCols, isFDiag_iff_isFRectDiag.mpr hFDiag, hH⟩
  have hσ_pos : ∀ k : Fin 3, 0 < σ k 1 ∧ σ k 1 < σ k 0 := by
    intro k
    have hUk : (realFourierBlock U k)ᴴ * realFourierBlock U k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hU.2, realFourierBlock_tId]
    have hVk : (realFourierBlock V k)ᴴ * realFourierBlock V k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hV.2, realFourierBlock_tId]
    have hVk' : realFourierBlock V k * (realFourierBlock V k)ᴴ = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hV.1, realFourierBlock_tId]
    have hHk :
        realFourierBlock H k =
          realFourierBlock U k * Matrix.diagonal (fun i : Fin 2 ↦ (σ k i : ℂ)) *
            (realFourierBlock V k)ᴴ := by
      rw [hH, realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose,
        hS_blk k]
      congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Matrix.rectDiagMatrix_apply]
    have hpos1 : 0 < σ k 1 := by
      refine lt_of_le_of_ne (hσ_nonneg k (Fin.cast (Nat.min_self 2).symm 1)) (Ne.symm fun h0 ↦ ?_)
      have h0' : σ k 1 = 0 := h0
      have ha : realFourierBlock witnessTPDS.A k 0 1 ≠ 0 := witnessA_entry_ne_zero k
      let Hinv : Matrix (Fin 2) (Fin 2) ℂ :=
        !![0, (realFourierBlock witnessTPDS.A k 0 1)⁻¹;
          (realFourierBlock witnessTPDS.A k 0 1)⁻¹,
          -((realFourierBlock witnessTPDS.A k 0 1)⁻¹ * (realFourierBlock witnessTPDS.A k 0 1)⁻¹)]
      have hHinv : Hinv * realFourierBlock H k = 1 := by
        change Hinv * realFourierBlock (genHankelTensor (tpdsMarkovParam witnessTPDS) 1 1 0) k = 1
        rw [realFourierBlock_witnessHankel]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Hinv, Matrix.mul_apply, Fin.sum_univ_two, ha]
      have hVcol : ∀ i : Fin 2, realFourierBlock V k i 1 = 0 := fun i ↦ by
        have hHV : realFourierBlock H k * realFourierBlock V k =
            realFourierBlock U k * Matrix.diagonal (fun j : Fin 2 ↦ (σ k j : ℂ)) := by
          rw [hHk, Matrix.mul_assoc, hVk, Matrix.mul_one]
        have hVeq : realFourierBlock V k =
            Hinv * (realFourierBlock U k * Matrix.diagonal (fun j : Fin 2 ↦ (σ k j : ℂ))) := by
          rw [← hHV, ← Matrix.mul_assoc, hHinv, Matrix.one_mul]
        have he := congrFun (congrFun hVeq i) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two, h0'] using he
      have h11 := congrFun (congrFun hVk 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.sum_univ_two, hVcol, mul_zero, add_zero] at h11
      exact one_ne_zero h11.symm
    have hanti : σ k 1 ≤ σ k 0 :=
      hσ_anti k (show Fin.cast (Nat.min_self 2).symm 0 ≤
        Fin.cast (Nat.min_self 2).symm 1 from Nat.zero_le 1)
    refine ⟨hpos1, lt_of_le_of_ne hanti fun hEq ↦ ?_⟩
    have hdiag_eq :
        Matrix.diagonal (fun i : Fin 2 ↦ (σ k i : ℂ)) =
          (σ k 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hEq]
    have hGram : (realFourierBlock H k)ᴴ * realFourierBlock H k =
        ((σ k 0 : ℂ) * (σ k 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hHk, hdiag_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      have hstar : star (σ k 0 : ℂ) = (σ k 0 : ℂ) := by simp [RCLike.star_def]
      rw [hstar]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (realFourierBlock U k)ᴴ, hUk, Matrix.one_mul,
        Algebra.smul_mul_assoc, Matrix.one_mul, Algebra.smul_mul_assoc, Matrix.one_mul,
        Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul, hVk']
    have h01 := congrFun (congrFun hGram 0) 1
    change ((realFourierBlock (genHankelTensor (tpdsMarkovParam witnessTPDS) 1 1 0) k)ᴴ *
      realFourierBlock (genHankelTensor (tpdsMarkovParam witnessTPDS) 1 1 0) k) 0 1 = _ at h01
    rw [realFourierBlock_witnessHankel] at h01
    simp only [Nat.reduceAdd, Nat.reduceMul, Fin.isValue, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, RCLike.star_def, Matrix.cons_val_one, Fin.sum_univ_two, map_one,
      one_mul, mul_zero, add_zero, Matrix.smul_apply, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, smul_eq_mul] at h01
    exact witnessA_entry_ne_zero k h01
  have hS_re : ∀ (k : Fin 3) (i : Fin 2), (realFourierBlock S k i i).im = 0 := fun k i ↦ by
    rw [hS_blk k]; fin_cases i <;> simp [Matrix.rectDiagMatrix_apply]
  have hS_pos : ∀ (k : Fin 3) (i : Fin 2), 0 < (realFourierBlock S k i i).re := fun k i ↦ by
    rw [hS_blk k]
    fin_cases i <;> simp only [Matrix.rectDiagMatrix_apply, ↓reduceDIte, Complex.ofReal_re]
    · exact (hσ_pos k).1.trans (hσ_pos k).2
    · exact (hσ_pos k).1
  exact ⟨U, S, V, σ, hTSVD, fun k i ↦ ⟨hS_re k i, hS_pos k i⟩, hσ_pos,
    teraReduce_markov_eq (L := 1) (T := 1) witnessTPDS hTSVD hS_re hS_pos,
    (teraReduce_isTPDSSchurStable_iff (L := 1) (T := 1) witnessTPDS hTSVD hS_re hS_pos).mpr
      witnessTPDS_isSchurStable,
    (teraReduce_isTPDSControllable_iff (L := 1) (T := 1) witnessTPDS hTSVD hS_re hS_pos
      witnessTPDS_isSchurStable).mpr witnessTPDS_isControllable,
    (teraReduce_isTPDSObservable_iff (L := 1) (T := 1) witnessTPDS hTSVD hS_re hS_pos
      witnessTPDS_isSchurStable).mpr witnessTPDS_isObservable,
    teraReduce_relativeHInftyError_eq_zero (L := 1) (T := 1) witnessTPDS hTSVD hS_re hS_pos
      witnessTPDS_isSchurStable⟩

end Papers.arxiv_2504_14721
