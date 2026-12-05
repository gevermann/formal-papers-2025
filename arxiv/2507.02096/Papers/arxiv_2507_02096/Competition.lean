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

public import Papers.arxiv_2507_02096.SpectralRadius
public import Papers.arxiv_2507_02096.StandardBlocksAlignment

/-!
# Positive-$\gamma$ Discrepancy Witness and Disorder-Induced Insulation

Formalization of the positive-$\gamma$ discrepancy witness for `\label{thm:saxonhutner}`
(`main.tex:491`), periodic edge localisation (`main.tex:606`), and disorder-induced bulk
insulation for $\gamma \in (0, \gamma_c)$ (`main.tex:605-624`) from Ammari, Barandun, Thalhammer,
and Uhlmann (`arXiv:2507.02096v2`), building on `SpectralRadius` and proved under standard Lean
axioms.

## Main declarations

- `exists_pos_gamma_inBlockBandgap_abs_trace_blockPropMat_le_two`: $\gamma = 2$ discrepancy
  witness for `\label{thm:saxonhutner}`.
- `periodic_isEdgeLocalised_of_inBlockPassBand`, `word9`, `word9Repeat`,
  `totalBlockSymmPropMat_standardBlocks_zero_word9`, `continuousAt_zeta_zero`,
  `exists_critical_gamma_insulation`: periodic edge vs. disordered bulk localisation.

## Formalization notes

- In `\label{thm:saxonhutner}` (`main.tex:491`), the bandgap condition prints
  $|\mathrm{tr}\,P_{B_d}(\lambda)| > 2$ without the tilde;
  `exists_pos_gamma_inBlockBandgap_abs_trace_blockPropMat_le_two` exhibits $\gamma = 2$ with
  $\mathrm{tr}\,\tilde{P}_B(\lambda) = 3 > 2$ and $|\mathrm{tr}\,P_B(\lambda)| \le 2$.
-/

public section

noncomputable section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2507_02096

/-! ### Positive-$\gamma$ Unsymmetrised Trace Discrepancy Witness -/

/-- For `standardMonomerBlock 2` ($\gamma = 2 > 0$), there exists a bandgap frequency
$\lambda \in \mathbb{R}$ with $\mathrm{tr}\,\tilde{P}_B(\lambda) = 3 > 2$ while the
unsymmetrised trace satisfies $|\mathrm{tr}\,P_B(\lambda)| = 3e^{-2} \le 2$. -/
theorem exists_pos_gamma_inBlockBandgap_abs_trace_blockPropMat_le_two :
    ∃ (gamma lam : ℝ), 0 < gamma ∧
      InBlockBandgap (standardMonomerBlock gamma) lam ∧
      |(blockPropMat (standardMonomerBlock gamma) lam).trace| ≤ 2 := by
  let lam : ℝ := (Real.exp 2 + Real.exp (-2) - 3) * zeta 4 / (4 * Real.exp 2)
  have htr : (blockSymmPropMat (standardMonomerBlock 2) lam).trace = 3 := by
    rw [blockSymmPropMat_standardMonomerBlock, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change Real.exp 2 * (1 - 4 * lam / zeta (2 * 2)) + Real.exp (-2) = 3
    norm_num [lam]; field_simp [zeta_ne_zero 4, Real.exp_ne_zero 2]; ring
  refine ⟨2, lam, by norm_num, by rw [inBlockBandgap_iff, htr]; norm_num, ?_⟩
  have hprop : blockPropMat (standardMonomerBlock 2) lam =
      Real.exp (-2) • blockSymmPropMat (standardMonomerBlock 2) lam := by
    rw [blockPropMat_def, ResonatorChain.totalPropMat_eq_exp_smul_totalSymmPropMat,
      ← blockSymmPropMat_def]
    congr 2; simp only [standardMonomerBlock_gamma, standardMonomerBlock_ell]; norm_num
  have hexp_gt : (3 : ℝ) < Real.exp 2 := by
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hprop, Matrix.trace_smul, htr, smul_eq_mul,
    abs_of_pos (mul_pos (Real.exp_pos _) (by norm_num)), Real.exp_neg, inv_mul_eq_div]
  linarith [(div_lt_one (Real.exp_pos 2)).mpr hexp_gt]

/-! ### Periodic Edge Localisation and Disorder-Induced Bulk Insulation -/

/-- Any frequency in the pass band of a block $B$ with positive nonreciprocal phase
$\mathrm{blockPhase}(B) > 0$ becomes edge-localised for all sufficiently long periodic
repetitions of $B$. -/
theorem periodic_isEdgeLocalised_of_inBlockPassBand (B : ResonatorBlock)
    (hphase : 0 < blockPhase B) {lam : ℝ} (hpass : InBlockPassBand B lam) :
    ∀ᶠ M : ℕ in Filter.atTop,
      IsEdgeLocalised (unrollFiniteBlocks (fun _ : Fin 1 ↦ B) (fun _ : Fin M ↦ 0)) lam := by
  have htend := tendsto_lyapunovExponent_periodic B lam
  rw [blockSymmSpectralRadius_eq_one_of_inBlockPassBand hpass, Real.log_one, mul_zero,
    zero_sub] at htend
  have hlen : (0 : ℝ) < (B.len : ℝ) := Nat.cast_pos.mpr B.len_pos
  exact htend.eventually_lt_const (neg_neg_of_pos (div_pos hphase (by positivity)))

/-- The length-9 monomer--dimer word $(0, 1, 0, 1, 0, 1, 0, 1, 1)$ over the standard alphabet. -/
def word9 : FiniteBlockSeq 2 9 := ![0, 1, 0, 1, 0, 1, 0, 1, 1]

/-- $R$-fold periodic repetition of `word9` as a block sequence of length $9R$. -/
def word9Repeat (R : ℕ) : FiniteBlockSeq 2 (9 * R) :=
  fun j ↦ word9 ⟨j.1 % 9, Nat.mod_lt _ (by norm_num)⟩

@[simp] lemma word9Repeat_apply (R : ℕ) (j : Fin (9 * R)) :
    word9Repeat R j = word9 ⟨j.1 % 9, Nat.mod_lt _ (by norm_num)⟩ := by rfl

/-- Exact evaluation of the symmetrised propagation product of `word9` at $\gamma = 0$ and
$\lambda = 1/2$, with trace $-5/2 < -2$. -/
theorem totalBlockSymmPropMat_standardBlocks_zero_word9 :
    totalBlockSymmPropMat (standardBlocks 0) word9 (1 / 2) =
      Matrix.of ![![(-3 : ℝ), 2], ![-(5 / 4), 1 / 2]] := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![-1, 1]]
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![-(3 / 4), 1 / 2]]
  have hP0 : blockSymmPropMat (standardBlocks 0 0) (1 / 2) = P₀ := by
    rw [standardBlocks_zero, blockSymmPropMat_standardMonomerBlock]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀]; norm_num
  have hP1 : blockSymmPropMat (standardBlocks 0 1) (1 / 2) = P₁ := by
    rw [standardBlocks_one, blockSymmPropMat_standardDimerBlock]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁] <;> norm_num
  have hmat : ∀ d : Fin 2,
      blockSymmPropMat (standardBlocks 0 d) (1 / 2) = if d = 0 then P₀ else P₁ := fun d ↦ by
    fin_cases d <;> [simpa using hP0; simpa using hP1]
  have hstep (m : ℕ) (hm : m < 9) :
      blockSymmPropPrefix (standardBlocks 0) word9 (1 / 2) (m + 1) =
        blockSymmPropMat (standardBlocks 0 (word9 ⟨m, hm⟩)) (1 / 2) *
          blockSymmPropPrefix (standardBlocks 0) word9 (1 / 2) m := by
    rw [blockSymmPropPrefix_succ]; simp only [hm, ↓reduceDIte]
  rw [totalBlockSymmPropMat_def]
  change blockSymmPropPrefix (standardBlocks 0) word9 (1 / 2) 9 = _
  rw [hstep 8 (by norm_num), hstep 7 (by norm_num), hstep 6 (by norm_num), hstep 5 (by norm_num),
    hstep 4 (by norm_num), hstep 3 (by norm_num), hstep 2 (by norm_num), hstep 1 (by norm_num),
    hstep 0 (by norm_num), blockSymmPropPrefix_zero, Matrix.mul_one]
  simp only [hmat, word9]; norm_num only [Fin.isValue]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [P₀, P₁, Matrix.mul_apply, Fin.sum_univ_two]

/-- Continuity of the gauge capacitance factor $\zeta(z) = z / (1 - e^{-z})$ at $z = 0$. -/
theorem continuousAt_zeta_zero : ContinuousAt zeta 0 := by
  let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hg : HasDerivAt g 1 0 := by
    simpa [g] using (hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1
  have htend_inv : Filter.Tendsto (fun z : ℝ ↦ (slope g 0 z)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa using ((hasDerivAt_iff_tendsto_slope.mp hg).inv₀ one_ne_zero)
  refine continuousAt_iff_punctured_nhds.mpr ?_
  rw [zeta_zero]
  refine htend_inv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [zeta_of_ne_zero hz, slope_def_field]
  simp only [g, neg_zero, Real.exp_zero, sub_self, sub_zero, inv_div]

private lemma continuousAt_monomer_entry (i j : Fin 2) :
    ContinuousAt (fun gamma : ℝ ↦
      blockSymmPropMat (standardMonomerBlock gamma) (1 / 2) i j) 0 := by
  have hz0 : zeta (2 * (0 : ℝ)) ≠ 0 := zeta_ne_zero _
  have hzeta2 : ContinuousAt (fun gamma : ℝ ↦ zeta (2 * gamma)) 0 :=
    continuousAt_zeta_zero.comp_of_eq (continuousAt_const.mul continuousAt_id) (by norm_num)
  have hexp1 : ContinuousAt (fun gamma : ℝ ↦ Real.exp gamma) 0 := Real.continuous_exp.continuousAt
  have hexp2 : ContinuousAt (fun gamma : ℝ ↦ Real.exp (-gamma)) 0 :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  simp_rw [blockSymmPropMat_standardMonomerBlock]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · exact hexp1.mul (continuousAt_const.sub (continuousAt_const.div hzeta2 hz0))
  · exact continuousAt_const.mul hexp2
  · exact ((continuousAt_const.mul hexp1).mul continuousAt_const).div hzeta2 hz0
  · exact hexp2

private lemma continuousAt_dimer_entry (i j : Fin 2) :
    ContinuousAt (fun gamma : ℝ ↦
      blockSymmPropMat (standardDimerBlock gamma) (1 / 2) i j) 0 := by
  have hz0 : zeta (0 : ℝ) ≠ 0 := zeta_ne_zero 0
  have hq : ContinuousAt (fun gamma : ℝ ↦ (1 / 2 : ℝ) / zeta gamma) 0 :=
    continuousAt_const.div continuousAt_zeta_zero hz0
  have h2q : ContinuousAt (fun gamma : ℝ ↦ 2 * (1 / 2 : ℝ) / zeta gamma) 0 :=
    continuousAt_const.div continuousAt_zeta_zero hz0
  have hexp1 : ContinuousAt (fun gamma : ℝ ↦ Real.exp gamma) 0 := Real.continuous_exp.continuousAt
  have hexp2 : ContinuousAt (fun gamma : ℝ ↦ Real.exp (-gamma)) 0 :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  simp_rw [blockSymmPropMat_standardDimerBlock]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · exact ((hexp1.mul (continuousAt_const.sub h2q)).mul (continuousAt_const.sub hq)).sub h2q
  · exact (continuousAt_const.sub h2q).add (continuousAt_const.mul hexp2)
  · exact ((hexp1.neg.mul hq).mul (continuousAt_const.sub hq)).sub hq
  · exact hq.neg.add hexp2

private lemma continuousAt_word9_trace :
    ContinuousAt
      (fun g : ℝ ↦ (totalBlockSymmPropMat (standardBlocks g) word9 (1 / 2)).trace) 0 := by
  have hprefix_cont : ∀ m : ℕ, m ≤ 9 → ∀ i j : Fin 2, ContinuousAt
      (fun g : ℝ ↦ blockSymmPropPrefix (standardBlocks g) word9 (1 / 2) m i j) 0 := by
    intro m hm
    induction m with
    | zero => intro i j; simp only [blockSymmPropPrefix_zero]; exact continuousAt_const
    | succ m ih =>
      have hm9 : m < 9 := Nat.lt_of_succ_le hm
      simp_rw [blockSymmPropPrefix_succ]; simp only [hm9, ↓reduceDIte]
      intro i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have hmat : ∀ a b : Fin 2, ContinuousAt (fun g : ℝ ↦
          blockSymmPropMat (standardBlocks g (word9 ⟨m, hm9⟩)) (1 / 2) a b) 0 := fun a b ↦ by
        by_cases h0 : word9 ⟨m, hm9⟩ = 0
        · have hblk (g : ℝ) : standardBlocks g (word9 ⟨m, hm9⟩) = standardMonomerBlock g := by
            rw [h0, standardBlocks_zero]
          simp_rw [hblk]; exact continuousAt_monomer_entry a b
        · have h1 : word9 ⟨m, hm9⟩ = 1 := Fin.ext (by
            have := (word9 ⟨m, hm9⟩).2
            have : (word9 ⟨m, hm9⟩).1 ≠ 0 := fun hz ↦ h0 (Fin.ext hz); omega)
          have hblk (g : ℝ) : standardBlocks g (word9 ⟨m, hm9⟩) = standardDimerBlock g := by
            rw [h1, standardBlocks_one]
          simp_rw [hblk]; exact continuousAt_dimer_entry a b
      exact ((hmat i 0).mul (ih hm9.le 0 j)).add ((hmat i 1).mul (ih hm9.le 1 j))
  simp_rw [totalBlockSymmPropMat_def, Matrix.trace_fin_two]
  exact (hprefix_cont 9 le_rfl 0 0).add (hprefix_cont 9 le_rfl 1 1)

private lemma exists_mulVec_of_det_eq_one_charpoly {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) {xi : ℝ} (habs : |xi| ≠ 1) (hchar : xi ^ 2 - M.trace * xi + 1 = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M.mulVec v = xi • v := by
  classical
  let v : Fin 2 → ℝ :=
    if M 1 0 ≠ 0 ∨ M 1 1 - xi ≠ 0 then ![xi - M 1 1, M 1 0] else ![M 0 1, xi - M 0 0]
  refine ⟨v, ?_, ?_⟩
  · dsimp [v]; split_ifs with h
    · intro h0; rcases h with hc | hd
      · exact hc (by simpa using congrFun h0 1)
      · have h00 : xi - M 1 1 = 0 := by simpa using congrFun h0 0
        exact hd (by linarith)
    · push Not at h; intro h0
      have h01 : M 0 1 = 0 := by simpa using congrFun h0 0
      have hx : xi - M 0 0 = 0 := by simpa using congrFun h0 1
      have h00 : M 0 0 = xi := by linarith
      have h11 : M 1 1 = xi := by linarith [h.2]
      rw [Matrix.det_fin_two, h00, h11, h.1, h01] at hdet
      have hsq : |xi| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith
      exact habs ((sq_eq_sq₀ (abs_nonneg xi) zero_le_one).mp hsq)
  · rw [Matrix.det_fin_two] at hdet; rw [Matrix.trace_fin_two] at hchar
    dsimp [v]; split_ifs with h <;> rw [funext_iff, Fin.forall_fin_two] <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
    · exact ⟨by linear_combination -hchar - hdet, by ring⟩
    · exact ⟨by ring, by linear_combination -hchar - hdet⟩

private lemma totalSymmPropMat_word9Repeat (gamma lam : ℝ) (R : ℕ) :
    (unrollFiniteBlocks (standardBlocks gamma) (word9Repeat R)).totalSymmPropMat lam =
      totalBlockSymmPropMat (standardBlocks gamma) word9 lam ^ R := by
  rw [totalSymmPropMat_unrollFiniteBlocks, totalBlockSymmPropMat_def]
  set W := totalBlockSymmPropMat (standardBlocks gamma) word9 lam
  have hinner : ∀ (r k : ℕ), k ≤ 9 → 9 * r + k ≤ 9 * R →
      blockSymmPropPrefix (standardBlocks gamma) (word9Repeat R) lam (9 * r + k) =
        blockSymmPropPrefix (standardBlocks gamma) word9 lam k *
          blockSymmPropPrefix (standardBlocks gamma) (word9Repeat R) lam (9 * r) := by
    intro r k hk hle
    induction k with
    | zero => simp
    | succ k ih =>
      have hk9 : k < 9 := Nat.lt_of_succ_le hk
      have hlt : 9 * r + k < 9 * R := by omega
      rw [Nat.add_succ, blockSymmPropPrefix_succ, blockSymmPropPrefix_succ]
      simp only [hlt, hk9, ↓reduceDIte, word9Repeat_apply]
      have hidx : (⟨(9 * r + k) % 9, Nat.mod_lt _ (by norm_num)⟩ : Fin 9) = ⟨k, hk9⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk9])
      rw [hidx, ih hk9.le hlt.le, Matrix.mul_assoc]
  have houter : ∀ r : ℕ, r ≤ R →
      blockSymmPropPrefix (standardBlocks gamma) (word9Repeat R) lam (9 * r) = W ^ r :=
    fun r hr ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.mul_succ, hinner r 9 le_rfl (by omega), ← totalBlockSymmPropMat_def,
          ih (by omega), pow_succ']
  exact houter R le_rfl

private lemma totalResonators_word9Repeat (gamma : ℝ) (R : ℕ) :
    totalResonators (standardBlocks gamma) (word9Repeat R) = 14 * R := by
  rw [totalResonators_def]; simp_rw [word9Repeat_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun r ↦ (standardBlocks gamma (word9 ⟨r % 9, Nat.mod_lt _ (by norm_num)⟩)).len) (9 * R)]
  induction R with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have htail : ∑ x ∈ Finset.range 9,
        (standardBlocks gamma (word9 ⟨(9 * q + x) % 9, Nat.mod_lt _ (by norm_num)⟩)).len =
        14 := by
      simp_rw [Nat.mul_add_mod]; simp [Finset.sum_range_succ, word9]
    rw [htail]; ring

/-- Disorder-induced insulation in the lower shared pass band: there exists a critical gauge
strength $\gamma_c > 0$ such that for all $\gamma \in (0, \gamma_c)$, frequency $\lambda = 1/2$
lies in the shared pass band (so both periodic monomer and periodic dimer chains are
edge-localised for all large $M$), whereas the repeated disordered word `word9Repeat R` is
strictly bulk-localised ($L(1/2) > 0$) for every $R \ge 1$. -/
theorem exists_critical_gamma_insulation :
    ∃ gamma_c > 0, ∀ gamma ∈ Set.Ioo 0 gamma_c,
      SharedPassBand (standardBlocks gamma) (1 / 2) ∧
        (∃ M₀ : ℕ, ∀ M ≥ M₀,
          IsEdgeLocalised
            (unrollFiniteBlocks (fun _ : Fin 1 ↦ standardMonomerBlock gamma)
              (fun _ : Fin M ↦ 0)) (1 / 2) ∧
          IsEdgeLocalised
            (unrollFiniteBlocks (fun _ : Fin 1 ↦ standardDimerBlock gamma)
              (fun _ : Fin M ↦ 0)) (1 / 2)) ∧
        (∀ R : ℕ, 1 ≤ R →
          IsBulkLocalised
            (unrollFiniteBlocks (standardBlocks gamma) (word9Repeat R)) (1 / 2)) := by
  have htr_mon_cont : ContinuousAt
      (fun g : ℝ ↦ (blockSymmPropMat (standardMonomerBlock g) (1 / 2)).trace) 0 := by
    simp_rw [Matrix.trace_fin_two]
    exact (continuousAt_monomer_entry 0 0).add (continuousAt_monomer_entry 1 1)
  have htr_dim_cont : ContinuousAt
      (fun g : ℝ ↦ (blockSymmPropMat (standardDimerBlock g) (1 / 2)).trace) 0 := by
    simp_rw [Matrix.trace_fin_two]
    exact (continuousAt_dimer_entry 0 0).add (continuousAt_dimer_entry 1 1)
  have htr_mon_0 : (blockSymmPropMat (standardMonomerBlock 0) (1 / 2)).trace = 0 := by
    rw [blockSymmPropMat_standardMonomerBlock, Matrix.trace_fin_two]; simp [mul_zero]; norm_num
  have htr_dim_0 : (blockSymmPropMat (standardDimerBlock 0) (1 / 2)).trace = -(1 / 2) := by
    rw [blockSymmPropMat_standardDimerBlock, Matrix.trace_fin_two]; simp
  have htr_w9_0 : (totalBlockSymmPropMat (standardBlocks 0) word9 (1 / 2)).trace = -(5 / 2) := by
    rw [totalBlockSymmPropMat_standardBlocks_zero_word9, Matrix.trace_fin_two]; simp; norm_num
  obtain ⟨δ₁, _, hmon_ball⟩ := Metric.continuousAt_iff.mp htr_mon_cont 1 zero_lt_one
  obtain ⟨δ₂, _, hdim_ball⟩ := Metric.continuousAt_iff.mp htr_dim_cont 1 zero_lt_one
  obtain ⟨δ₃, _, hw9_ball⟩ :=
    Metric.continuousAt_iff.mp continuousAt_word9_trace (1 / 8) (by norm_num)
  have hlog_pos : 0 < Real.log (3 / 2 : ℝ) / 9 :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨min (min δ₁ δ₂) (min δ₃ (Real.log (3 / 2 : ℝ) / 9)), by positivity, fun gamma hg ↦ ?_⟩
  have hgam : ∀ {d : ℝ},
      min (min δ₁ δ₂) (min δ₃ (Real.log (3 / 2 : ℝ) / 9)) ≤ d → |gamma| < d := fun hd ↦
    (abs_of_pos hg.1).symm ▸ lt_of_lt_of_le hg.2 hd
  have hg_log : gamma < Real.log (3 / 2 : ℝ) / 9 :=
    lt_of_lt_of_le hg.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hpass_mon : InBlockPassBand (standardMonomerBlock gamma) (1 / 2) := by
    have hd := hmon_ball (by
      rw [Real.dist_eq, sub_zero]; exact hgam ((min_le_left _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, htr_mon_0, sub_zero] at hd; rw [inBlockPassBand_iff]; linarith
  have hpass_dim : InBlockPassBand (standardDimerBlock gamma) (1 / 2) := by
    have hd := hdim_ball (by
      rw [Real.dist_eq, sub_zero]; exact hgam ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, htr_dim_0] at hd; rw [inBlockPassBand_iff, abs_le]
    constructor <;> linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2]
  have hphase_mon : 0 < blockPhase (standardMonomerBlock gamma) := by
    rw [blockPhase_def, ← standardBlocks_zero gamma, standardBlocks_phase_eq]; linarith [hg.1]
  have hphase_dim : 0 < blockPhase (standardDimerBlock gamma) := by
    rw [blockPhase_def, ← standardBlocks_one gamma, standardBlocks_phase_eq]; linarith [hg.1]
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (periodic_isEdgeLocalised_of_inBlockPassBand
    (standardMonomerBlock gamma) hphase_mon hpass_mon)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (periodic_isEdgeLocalised_of_inBlockPassBand
    (standardDimerBlock gamma) hphase_dim hpass_dim)
  refine ⟨fun d ↦ by fin_cases d <;> assumption,
    ⟨max M₁ M₂, fun M hM ↦
      ⟨hM₁ M ((le_max_left _ _).trans hM), hM₂ M ((le_max_right _ _).trans hM)⟩⟩,
    fun R hR ↦ ?_⟩
  set W := totalBlockSymmPropMat (standardBlocks gamma) word9 (1 / 2)
  have hW_det : W.det = 1 := by
    dsimp [W]; rw [← totalSymmPropMat_unrollFiniteBlocks]
    exact ResonatorChain.det_totalSymmPropMat
      (unrollFiniteBlocks (standardBlocks gamma) word9) (1 / 2)
  have hW_tr : W.trace < -(9 / 4 : ℝ) := by
    have hd := hw9_ball (by
      rw [Real.dist_eq, sub_zero]; exact hgam ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, htr_w9_0] at hd; linarith [(abs_lt.mp hd).2]
  have hsqrt_gt : 1 < Real.sqrt (W.trace ^ 2 - 4) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  let xi : ℝ := (W.trace - Real.sqrt (W.trace ^ 2 - 4)) / 2
  have hxi_abs : (3 / 2 : ℝ) < |xi| := by
    rw [abs_of_neg (by dsimp [xi]; linarith)]; dsimp [xi]; linarith
  have hxi_char : xi ^ 2 - W.trace * xi + 1 = 0 := by
    dsimp [xi]
    have hsq : Real.sqrt (W.trace ^ 2 - 4) ^ 2 = W.trace ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    linear_combination hsq / 4
  obtain ⟨v, hv_ne, hv_eig⟩ :=
    exists_mulVec_of_det_eq_one_charpoly hW_det (by linarith : |xi| ≠ 1) hxi_char
  have hW_pow_eig : (W ^ R).mulVec v = (xi ^ R) • v := by
    clear hW_tr hsqrt_gt hxi_abs hxi_char hM₁ hM₂ hmon_ball hdim_ball hw9_ball hR
    induction R with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul,
        ← pow_succ]
  have hnorm_ge : (3 / 2 : ℝ) ^ R ≤ matNorm2 (W ^ R) :=
    (pow_le_pow_left₀ (by norm_num) hxi_abs.le R).trans
      (abs_pow xi R ▸ le_matNorm2_of_mulVec_smul (W ^ R) hv_ne hW_pow_eig)
  have hN_eq : totalResonators (standardBlocks gamma) (word9Repeat R) = 14 * R :=
    totalResonators_word9Repeat gamma R
  have hN_pos : 0 < totalResonators (standardBlocks gamma) (word9Repeat R) := by rw [hN_eq]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hsymm_ge : (1 / 14 : ℝ) * Real.log (3 / 2 : ℝ) ≤
      symmLyapunovExponent
        (unrollFiniteBlocks (standardBlocks gamma) (word9Repeat R)) (1 / 2) := by
    rw [symmLyapunovExponent_def, totalSymmPropMat_word9Repeat, hN_eq]
    have hlog_ge : (R : ℝ) * Real.log (3 / 2 : ℝ) ≤ Real.log (matNorm2 (W ^ R)) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hnorm_ge
    calc (1 / 14 : ℝ) * Real.log (3 / 2 : ℝ)
        = (1 / ((14 * R : ℕ) : ℝ)) * ((R : ℝ) * Real.log (3 / 2 : ℝ)) := by
          push_cast; field_simp [hR_pos.ne']
      _ ≤ (1 / ((14 * R : ℕ) : ℝ)) * Real.log (matNorm2 (W ^ R)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have hdec_eq : nonreciprocalDecayAvg
      (unrollFiniteBlocks (standardBlocks gamma) (word9Repeat R)) = (9 / 14 : ℝ) * gamma := by
    rw [nonreciprocalDecayAvg_unrollFiniteBlocks, hN_eq]
    simp_rw [blockPhase_def, standardBlocks_phase_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hR_pos.ne']
  rw [isBulkLocalised_iff, lyapunovExponent_eq_symm_sub_nonreciprocalDecayAvg hN_pos, hdec_eq]
  linarith

end Papers.arxiv_2507_02096
