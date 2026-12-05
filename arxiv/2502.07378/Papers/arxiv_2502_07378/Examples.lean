module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolas Hauschka, Peter Balazs, Lukas
   Köhldorfer, "Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$",
   arXiv:2502.07378, https://arxiv.org/abs/2502.07378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07378.CoOrbitInfty

/-!
# Concrete Witnesses, Remark 3.6, and Section 3 Erratum Counterexample

Formalizes the concrete examples and separation witnesses for Hauschka, Balazs, and Köhldorfer,
*Details on the distribution co-orbit space $\mathcal{H}^{\infty}_w$* (`arXiv:2502.07378`):

1. **Remark 3.6 (`SAMPTA.tex`, lines 341–344) & infinite-dimensional non-vacuity**:
   On $\mathcal{H} = \ell^2(\mathbb{N})$ with $X = \mathbb{N}$, unit weight $w(k) = 1$, and the
   canonical orthonormal basis $\psi_n = \tilde{\psi}_n = e_n$, we verify that $(\psi, \tilde{\psi},
   w)$ satisfies all standing assumptions (`IsDualFrame` and `HasBoundedCrossGram`), and that the
   sequence $(e_n)_{n \in \mathbb{N}} \subseteq \mathcal{H}_w^\infty$ converges to $0$ in the
   $\sigma(\mathcal{H}_w^\infty, \mathcal{H}^{00})$-topology while satisfying
   $\|e_n\|_{\mathcal{H}_w^\infty} = 1$ for every $n \in \mathbb{N}$ (so norm convergence fails).
2. **Section 3 line 258 erratum counterexample (`SAMPTA.tex`, line 258)**:
   On $\mathcal{H} = \mathbb{C}$ with $X = \mathrm{Fin}\, 2$, unit weight $w(k) = 1$, and the
   tight redundant frame $\psi_0 = \psi_1 = \tilde{\psi}_0 = \tilde{\psi}_1 = 1/\sqrt{2}$, we
   verify `IsDualFrame` and `HasBoundedCrossGram` while proving
   `¬ LinearIndependent ℂ redundantFrame`, refuting the incidental remark in line 258 that the
   dual frame itself is a Hamel basis of $\mathcal{H}^{00}$.

## Main declarations

- `unitWeight`, `stdBasis`, `isDualFrame_stdBasis`, `hasBoundedCrossGram_stdBasis`,
  `remark_3_6_weakStar_not_norm`
- `redundantFrame`, `isDualFrame_redundantFrame`, `hasBoundedCrossGram_redundantFrame`,
  `not_linearIndependent_redundantFrame`

## Source correspondence

- `SAMPTA.tex` (Section 3.1, Remark 3.6, lines 341–344):
  `stdBasis`, `isDualFrame_stdBasis`, `hasBoundedCrossGram_stdBasis`,
  `remark_3_6_weakStar_not_norm`.
- `SAMPTA.tex` (Section 3, line 258; see
  `README.md#formalization-notes`):
  `redundantFrame`, `isDualFrame_redundantFrame`, `hasBoundedCrossGram_redundantFrame`,
  `not_linearIndependent_redundantFrame`.
-/

@[expose] public section

open Filter Set Topology InnerProductSpace
open scoped ENNReal NNReal InnerProduct ComplexConjugate

noncomputable section

namespace Papers.arxiv_2502_07378

/-! ### Unit weight -/

section UnitWeight

/-- The constant unit weight $w(k) = 1$ (`SAMPTA.tex`, line 342). -/
def unitWeight (X : Type*) : X → ℝ := fun _ ↦ 1

instance instPosWeightUnitWeight (X : Type*) : IsPosWeight (unitWeight X) where
  pos _ := zero_lt_one

end UnitWeight

/-! ### Remark 3.6: Orthonormal basis on $\ell^2(\mathbb{N})$ -/

section Remark36

/-- The canonical orthonormal basis $(e_n)_{n \in \mathbb{N}}$ of $\ell^2(\mathbb{N})$
(`SAMPTA.tex`, line 342). -/
def stdBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1

theorem inner_stdBasis_left (k : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪stdBasis k, f⟫_ℂ = f.1 k := by
  rw [stdBasis, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

theorem inner_stdBasis (k n : ℕ) :
    ⟪stdBasis k, stdBasis n⟫_ℂ = if k = n then 1 else 0 := by
  rw [inner_stdBasis_left, stdBasis, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn
    simp
  · simp [hkn]

/-- `(stdBasis n)_{n ∈ ℕ}` is a Parseval frame for `ℓ^2(ℕ)` with frame bounds `A = 1`, `B = 1`. -/
theorem isFrame_stdBasis : IsFrame stdBasis := by
  refine ⟨1, 1, zero_lt_one, le_rfl, fun f ↦ ?_⟩
  have hnorm_sq : ∑' k : ℕ, ‖f.1 k‖ ^ 2 = ‖f‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h.symm
  have hsum : Summable (fun k : ℕ ↦ ‖⟪stdBasis k, f⟫_ℂ‖ ^ 2) := by
    simp_rw [inner_stdBasis_left]
    have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h
  refine ⟨hsum, ?_, ?_⟩
  · simp_rw [inner_stdBasis_left]
    rw [hnorm_sq, one_mul]
  · simp_rw [inner_stdBasis_left]
    rw [hnorm_sq, one_mul]

/-- `(stdBasis, stdBasis)` is a self-dual frame pair in `ℓ^2(ℕ)` (`SAMPTA.tex`, line 342). -/
theorem isDualFrame_stdBasis : IsDualFrame stdBasis stdBasis := by
  refine ⟨isFrame_stdBasis, isFrame_stdBasis, fun f ↦ ?_⟩
  have hrecon : ∑' k : ℕ, ⟪stdBasis k, f⟫_ℂ • stdBasis k = f := by
    rw [← frameOp_apply isFrame_stdBasis f]
    refine ext_inner_right ℂ fun g ↦ ?_
    rw [frameOp_inner, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp [analysisOp_apply, inner_stdBasis_left]
  exact ⟨hrecon, hrecon⟩

/-- For `(stdBasis, stdBasis)` and unit weight `w = 1`, the cross Gram operator on `ℓ_w^∞(ℕ)`
is the identity operator (`SAMPTA.tex`, lines 254, 342). -/
def hasBoundedCrossGram_stdBasis :
    HasBoundedCrossGram stdBasis stdBasis (unitWeight ℕ) where
  op := ContinuousLinearMap.id ℂ (WeightedLInfty (unitWeight ℕ))
  summable_mul α k := by
    have hterm : (fun l : ℕ ↦ crossGramEntry stdBasis stdBasis k l * α.val l) =
        fun l : ℕ ↦ if l = k then α.val k else 0 := by
      ext l
      rw [crossGramEntry_apply, inner_stdBasis]
      by_cases hlk : l = k
      · subst hlk
        simp
      · have hkl : k ≠ l := Ne.symm hlk
        simp [hlk, hkl]
    rw [hterm]
    refine summable_of_ne_finset_zero (s := {k}) fun l hl ↦ ?_
    simp [Finset.mem_singleton.not.mp hl]
  op_apply α k := by
    have hterm : (fun l : ℕ ↦ crossGramEntry stdBasis stdBasis k l * α.val l) =
        fun l : ℕ ↦ if l = k then α.val k else 0 := by
      ext l
      rw [crossGramEntry_apply, inner_stdBasis]
      by_cases hlk : l = k
      · subst hlk
        simp
      · have hkl : k ≠ l := Ne.symm hlk
        simp [hlk, hkl]
    rw [hterm, tsum_ite_eq]
    rfl

/-- **Remark 3.6** (`SAMPTA.tex`, lines 341–344): the converse of Theorem 3.5 fails. For the
orthonormal basis $(e_n)_{n \in \mathbb{N}}$ of $\ell^2(\mathbb{N})$ with unit weight $w = 1$,
the sequence $(e_n)_{n \in \mathbb{N}} \subseteq \mathcal{H}_w^\infty$ converges to $0$ in
$\sigma(\mathcal{H}_w^\infty, \mathcal{H}^{00})$, yet $\|e_n\|_{\mathcal{H}_w^\infty} = 1$
for every $n \in \mathbb{N}$, so $(e_n)_{n \in \mathbb{N}}$ does not converge to $0$ in norm. -/
theorem remark_3_6_weakStar_not_norm :
    let eSeq : ℕ → CoOrbitInfty stdBasis (unitWeight ℕ) :=
      fun n ↦ frameToCoOrbitInfty hasBoundedCrossGram_stdBasis n
    Tendsto (fun n ↦ WeakSigma.equiv (coOrbitSesqForm stdBasis (unitWeight ℕ)) (eSeq n)) atTop
        (𝓝 0) ∧
      (∀ n : ℕ, ‖eSeq n‖ = 1) ∧
      ¬ Tendsto eSeq atTop (𝓝 0) := by
  dsimp only
  let eSeq : ℕ → CoOrbitInfty stdBasis (unitWeight ℕ) :=
    fun n ↦ frameToCoOrbitInfty hasBoundedCrossGram_stdBasis n
  have hweak :
      Tendsto (fun n ↦ WeakSigma.equiv (coOrbitSesqForm stdBasis (unitWeight ℕ)) (eSeq n)) atTop
        (𝓝 0) := by
    rw [WeakSigma.tendsto_iff_forall_pairing_tendsto]
    intro v
    rcases v with ⟨v0, hv0⟩
    induction hv0 using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k, rfl⟩ := hu
      have hev : ∀ n ≥ k + 1,
          coOrbitSesqForm stdBasis (unitWeight ℕ)
            (WeakSigma.equiv (coOrbitSesqForm stdBasis (unitWeight ℕ)) (eSeq n))
            (dualBasisVec stdBasis k) =
          coOrbitSesqForm stdBasis (unitWeight ℕ) 0 (dualBasisVec stdBasis k) := by
        intro n hn
        have hkn : k ≠ n := by omega
        rw [map_zero]
        change (coeffOp stdBasis (unitWeight ℕ) (eSeq n)).val k = 0
        rw [coeffOp_frameToCoOrbitInfty, crossGramEntry_apply, inner_stdBasis, ite_eq_right_iff]
        exact fun h ↦ absurd h hkn
      exact tendsto_atTop_of_eventually_const (i₀ := k + 1) hev
    | zero =>
      have h0 : (⟨0, Submodule.zero_mem _⟩ : H00 stdBasis) = 0 := rfl
      simp_rw [h0, map_zero]
      exact tendsto_const_nhds
    | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
      have hsum : (⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂⟩ : H00 stdBasis) =
          ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
      simp_rw [hsum, map_add]
      have hadd := ih₁.add ih₂
      simpa using hadd
    | smul c u hu ih =>
      have hsmul : (⟨c • u, Submodule.smul_mem _ c hu⟩ : H00 stdBasis) = c • ⟨u, hu⟩ := rfl
      simp_rw [hsmul, map_smulₛₗ]
      have hmul := tendsto_const_nhds (x := starRingEnd ℂ c).mul ih
      simpa using hmul
  have hnorm_one : ∀ n : ℕ, ‖eSeq n‖ = 1 := by
    intro n
    rw [norm_coOrbitInfty_eq, norm_weightedLInfty_eq_ciSup]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      rw [coeffOp_frameToCoOrbitInfty, crossGramEntry_apply, inner_stdBasis, unitWeight, mul_one]
      split_ifs <;> simp
    · have hle : ‖(coeffOp stdBasis (unitWeight ℕ) (eSeq n)).val n‖ * unitWeight ℕ n ≤
          ⨆ k : ℕ, ‖(coeffOp stdBasis (unitWeight ℕ) (eSeq n)).val k‖ * unitWeight ℕ k :=
        le_ciSup (f := fun k : ℕ ↦
          ‖(coeffOp stdBasis (unitWeight ℕ) (eSeq n)).val k‖ * unitWeight ℕ k)
          ⟨1, by
            rintro _ ⟨k, rfl⟩
            dsimp only
            rw [coeffOp_frameToCoOrbitInfty, crossGramEntry_apply, inner_stdBasis, unitWeight,
              mul_one]
            split_ifs <;> simp⟩ n
      rw [coeffOp_frameToCoOrbitInfty, crossGramEntry_apply, inner_stdBasis, unitWeight] at hle
      simp only [↓reduceIte, norm_one, mul_one] at hle
      exact hle
  refine ⟨hweak, hnorm_one, fun hlim ↦ ?_⟩
  have hnorm_lim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have h := hlim.norm
    have hfn : (fun n : ℕ ↦ ‖eSeq n‖) = fun _ ↦ (1 : ℝ) := funext hnorm_one
    rw [hfn, norm_zero] at h
    exact h
  exact one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)) hnorm_lim)

end Remark36

/-! ### Source erratum counterexample (`SAMPTA.tex`, Section 3, line 258) -/

section ErratumCounterexample

/-- Tight redundant Parseval frame $\psi = \tilde{\psi} = (1/\sqrt{2}, 1/\sqrt{2})$ in
$\mathcal{H} = \mathbb{C}$ indexed by $X = \mathrm{Fin}\, 2$. -/
def redundantFrame : Fin 2 → ℂ :=
  fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)

private lemma sqrt_two_inv_sq : ((1 / Real.sqrt 2 : ℝ) ^ 2) = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `redundantFrame` is a tight frame for `ℂ` with frame bounds `A = 1`, `B = 1`. -/
theorem isFrame_redundantFrame : IsFrame redundantFrame := by
  refine ⟨1, 1, zero_lt_one, le_rfl, fun z ↦ ?_⟩
  have hsum : Summable (fun k : Fin 2 ↦ ‖⟪redundantFrame k, z⟫_ℂ‖ ^ 2) :=
    Summable.of_finite
  have hval : ∑' k : Fin 2, ‖⟪redundantFrame k, z⟫_ℂ‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    simp only [redundantFrame, RCLike.inner_apply, Complex.conj_ofReal, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]
    calc
      (‖z‖ * (1 / Real.sqrt 2)) ^ 2 + (‖z‖ * (1 / Real.sqrt 2)) ^ 2
          = 2 * ((1 / Real.sqrt 2) ^ 2 * ‖z‖ ^ 2) := by ring
      _ = 2 * ((1 / 2) * ‖z‖ ^ 2) := by rw [sqrt_two_inv_sq]
      _ = ‖z‖ ^ 2 := by ring
  exact ⟨hsum, by rw [hval, one_mul], by rw [hval, one_mul]⟩

/-- `(redundantFrame, redundantFrame)` satisfies standing assumption (1) (`IsDualFrame`). -/
theorem isDualFrame_redundantFrame : IsDualFrame redundantFrame redundantFrame := by
  refine ⟨isFrame_redundantFrame, isFrame_redundantFrame, fun z ↦ ?_⟩
  have hrecon : ∑' k : Fin 2, ⟪redundantFrame k, z⟫_ℂ • redundantFrame k = z := by
    rw [tsum_fintype, Fin.sum_univ_two]
    simp only [redundantFrame, RCLike.inner_apply, Complex.conj_ofReal, smul_eq_mul]
    have hhalf : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, sqrt_two_inv_sq]
    calc
      z * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
          z * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
          = 2 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * z := by ring
      _ = 2 * ((1 / 2 : ℝ) : ℂ) * z := by rw [hhalf]
      _ = z := by norm_num
  exact ⟨hrecon, hrecon⟩

/-- Coordinatewise `ℓ_w^∞` norm bound for the cross Gram operator of `redundantFrame`. -/
theorem redundantFrame_gram_bound (α : WeightedLInfty (unitWeight (Fin 2))) (k : Fin 2) :
    ‖∑ l : Fin 2, crossGramEntry redundantFrame redundantFrame k l * α.val l‖ *
      unitWeight (Fin 2) k ≤ ‖α‖ := by
  rw [unitWeight, mul_one, Fin.sum_univ_two]
  have hentry : ∀ i j : Fin 2,
      crossGramEntry redundantFrame redundantFrame i j = ((1 / 2 : ℝ) : ℂ) := by
    intro i j
    simp only [crossGramEntry_apply, redundantFrame, RCLike.inner_apply, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← sq, sqrt_two_inv_sq]
  rw [hentry k 0, hentry k 1]
  have h0 : ‖α.val 0‖ ≤ ‖α‖ := by
    simpa [unitWeight] using norm_mul_weight_le_norm α 0
  have h1 : ‖α.val 1‖ ≤ ‖α‖ := by
    simpa [unitWeight] using norm_mul_weight_le_norm α 1
  calc
    ‖((1 / 2 : ℝ) : ℂ) * α.val 0 + ((1 / 2 : ℝ) : ℂ) * α.val 1‖
        ≤ ‖((1 / 2 : ℝ) : ℂ) * α.val 0‖ + ‖((1 / 2 : ℝ) : ℂ) * α.val 1‖ :=
        norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖α.val 0‖ + (1 / 2 : ℝ) * ‖α.val 1‖ := by
        simp
    _ ≤ (1 / 2 : ℝ) * ‖α‖ + (1 / 2 : ℝ) * ‖α‖ := by linarith
    _ = ‖α‖ := by ring

/-- `(redundantFrame, redundantFrame)` with unit weight `w = 1` satisfies standing assumption (2)
(`HasBoundedCrossGram`). -/
def hasBoundedCrossGram_redundantFrame :
    HasBoundedCrossGram redundantFrame redundantFrame (unitWeight (Fin 2)) where
  op :=
    LinearMap.mkContinuous
      { toFun := fun α ↦
          weightedLInftyOfBound
            (fun k : Fin 2 ↦
              ∑ l : Fin 2, crossGramEntry redundantFrame redundantFrame k l * α.val l)
            (redundantFrame_gram_bound α)
        map_add' := fun α β ↦ by
          ext k
          simp [weightedLInftyOfBound_apply, Finset.sum_add_distrib, mul_add]
        map_smul' := fun c α ↦ by
          ext k
          simp only [WeightedLInfty.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            weightedLInftyOfBound_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring }
      1
      fun α ↦ by
        rw [one_mul]
        exact norm_weightedLInftyOfBound_le _ (norm_nonneg α) (redundantFrame_gram_bound α)
  summable_mul _ _ := Summable.of_finite
  op_apply α k := by
    change ∑ l : Fin 2, crossGramEntry redundantFrame redundantFrame k l * α.val l = _
    rw [tsum_fintype]

/-- **Counterexample to `SAMPTA.tex` Section 3, line 258**: even under all standing assumptions
`(1)–(2)` of Section 3 (`isDualFrame_redundantFrame` and `hasBoundedCrossGram_redundantFrame`),
the dual frame $(\tilde{\psi}_k)_{k \in X}$ need not be linearly independent, and therefore
need not be a Hamel basis of $\mathcal{H}^{00}$. -/
theorem not_linearIndependent_redundantFrame :
    ¬ LinearIndependent ℂ redundantFrame := by
  intro hlin
  have h01 : redundantFrame 0 = redundantFrame 1 := rfl
  exact absurd (hlin.injective h01) (by decide)

end ErratumCounterexample

end Papers.arxiv_2502_07378

end
