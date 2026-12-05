module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Dufresne-Piché, Siva Nadarajah,
   "Linearly Stable Generalizations of ESFR Schemes", arXiv:2510.15043,
   https://arxiv.org/abs/2510.15043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15043.Generalizations
public import Papers.arxiv_2510_15043.LegendreOperators
public import Papers.arxiv_2510_15043.ReferenceElement
public import Papers.arxiv_2510_15043.StabilityAndConservation
public import Papers.arxiv_2510_15043.VonNeumann

/-!
# Equivalence Between Filtered DG and Flux Reconstruction Schemes

Formalizes Section 3.4 and Appendix A (Lemma 1 `lem:equivalence` and Theorem 4) of
Dufresne-Piché and Nadarajah (`arXiv:2510.15043v1`):

* Semi-discrete and Bloch-wave equivalence between Filtered Discontinuous Galerkin (FDG) and
  Flux Reconstruction (FR) schemes (`fdg_eq_fr_semiDiscrete_of_conds`, `fdg_eq_fr_blochOp_iff`,
  `fdg_expressible_as_fr_iff`, `fr_expressible_as_fdg_iff`).
* Degenerate pure-upwind ($\alpha = 0$) equivalence (`fdg_eq_fr_blochOp_upwind_iff`,
  `exists_fdg_of_fr_upwind`), where only the left boundary constraint remains.
* Characterization of $\mathbf{K}\mathbf{D} = 0$ in the Legendre basis
  (`legendre_mul_diffMatrix_eq_zero_iff`) and Theorem 4 Part 1 (`theorem4_symm_fdg_eq_esfr`):
  every symmetric FDG scheme expressible in FR form is an ESFR scheme.
* Parity refinement under $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$
  (`theorem4_parity_comm_refinement`, vanishing of all modes of opposite parity to $p$) and
  explicit $p = 2$ counterexample (`theorem4_parity_comm_counterexample_p2`) showing that
  $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$ alone does not force same-parity modes to
  vanish.
* Section 3.4 intersection theorem (`ssdg_eq_esfr_of_mul_diffMatrix_eq_zero`,
  `eesfr_inter_ssdg_eq_esfr`): the intersection of EESFR and SSDG schemes consists precisely of
  classical ESFR schemes.

## Main declarations

* `fdg_eq_fr_semiDiscrete_of_conds`, `fdg_eq_fr_blochOp_of_conds`, `fdg_eq_fr_blochOp_iff`,
  `fdg_expressible_as_fr_iff`, `fr_expressible_as_fdg_iff`.
* `fdg_eq_fr_blochOp_upwind_iff`, `exists_fdg_of_fr_upwind`.
* `legendre_mul_diffMatrix_eq_zero_iff`, `theorem4_symm_fdg_eq_esfr`,
  `theorem4_parity_comm_refinement`, `theorem4_parity_comm_counterexample_p2`.
* `ssdg_eq_esfr_of_mul_diffMatrix_eq_zero`, `eesfr_inter_ssdg_eq_esfr`.

## Source correspondence

* `paper.tex` (Subsection 3.4, Appendix A `app1`, `lem:equivalence`,
  Theorem 4, Eqs. (48)–(55)).
* Note on Appendix A (`paper.tex` lines 898–955): the second claim of Theorem 4 states that
  $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$ forces $\mathbf{K}$ to be an ESFR matrix.
  Because $\mathbf{l} = +\mathbf{J}\mathbf{r}$ (rather than $-\mathbf{J}\mathbf{r}$ as written at
  line 921), $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$ forces $\mathbf{K}_{ip} = 0$ for all
  $i$ of opposite parity to $p$, but leaves same-parity modes $i \equiv p \pmod 2$ unconstrained;
  `theorem4_parity_comm_counterexample_p2` gives an explicit counterexample for $p = 2$.
-/

public section

noncomputable section

open scoped BigOperators Matrix Nat Polynomial

namespace Papers.arxiv_2510_15043

/-! ## Private Linear Algebra Helpers -/

private lemma exists_polyBasis_eval_ne_zero {p : ℕ} (B : PolyBasis p) (x₀ : ℝ) :
    ∃ i : Fin (p + 1), (B.poly i).eval x₀ ≠ 0 := by
  by_contra! hall
  rcases p with _ | m
  · have hdeg := B.degree_le 0
    have hC := Polynomial.eq_C_of_natDegree_le_zero hdeg
    have hev := hall 0
    rw [hC, Polynomial.eval_C] at hev
    rw [hev, map_zero] at hC
    exact B.linearIndependent.ne_zero 0 hC
  · let lin : ℝ[X] := Polynomial.X - Polynomial.C x₀
    have hmon : lin.Monic := Polynomial.monic_X_sub_C x₀
    let g : Fin (m + 2) → ℝ[X] := fun i => B.poly i /ₘ lin
    have hfac : ∀ i, B.poly i = lin * g i := fun i =>
      (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hall i)).symm
    have hg_li : LinearIndependent ℝ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ i : Fin (m + 2), c i • B.poly i = 0 := by
        have hsum : (∑ i : Fin (m + 2), c i • B.poly i) = lin * ∑ i : Fin (m + 2), c i • g i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hfac i, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
          ring
        rw [hsum, hc, mul_zero]
      exact Fintype.linearIndependent_iff.mp B.linearIndependent c hc'
    have hg_deg : ∀ i : Fin (m + 2), g i ∈ Polynomial.degreeLT ℝ (m + 1) := by
      intro i
      rw [Polynomial.mem_degreeLT]
      have hne_f : B.poly i ≠ 0 := B.linearIndependent.ne_zero i
      have hne_g : g i ≠ 0 := fun h0 => hne_f (by rw [hfac i, h0, mul_zero])
      have hdeg_f := B.degree_le i
      rw [hfac i, Polynomial.natDegree_mul hmon.ne_zero hne_g, Polynomial.natDegree_X_sub_C]
        at hdeg_f
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
    let coeffVec : ℝ[X] →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
      { toFun := fun q j => q.coeff j.1
        map_add' := fun p q => by ext j; simp
        map_smul' := fun r p => by ext j; simp }
    have hgv_li : LinearIndependent ℝ (fun i => coeffVec (g i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hg_li c
      have hdeg_sum : (∑ i : Fin (m + 2), c i • g i).natDegree ≤ m := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ => ?_)
        refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
        have hgi := B.degree_le i
        have hne_g : g i ≠ 0 := fun h0 =>
          B.linearIndependent.ne_zero i (by rw [hfac i, h0, mul_zero])
        rw [hfac i, Polynomial.natDegree_mul hmon.ne_zero hne_g, Polynomial.natDegree_X_sub_C]
          at hgi
        omega
      ext n
      by_cases hn : n < m + 1
      · have hcn := congr_fun hc ⟨n, hn⟩
        simpa [coeffVec] using hcn
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hcard := hgv_li.fintype_card_le_finrank
    simp at hcard

private lemma polyBasis_rightVec_ne_zero {p : ℕ} (B : PolyBasis p) : B.rightVec ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_polyBasis_eval_ne_zero B 1
  exact fun h0 => hi (congr_fun h0 i)

private lemma polyBasis_leftVec_ne_zero {p : ℕ} (B : PolyBasis p) : B.leftVec ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_polyBasis_eval_ne_zero B (-1)
  exact fun h0 => hi (congr_fun h0 i)

private lemma realVecToComplex_ne_zero {n : Type*} {v : n → ℝ} (hv : v ≠ 0) :
    realVecToComplex v ≠ 0 := by
  intro h0
  apply hv
  ext i
  exact Complex.ofReal_eq_zero.mp (congr_fun h0 i)

private lemma vecMulVec_eq_zero_iff {n : Type*} (u v : n → ℂ) :
    Matrix.vecMulVec u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h0
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      ext j
      have hij : u i * v j = 0 := congr_fun (congr_fun h0 i) j
      exact (mul_eq_zero.mp hij).resolve_left hi
  · rintro (rfl | rfl)
    · ext i j; simp [Matrix.vecMulVec_apply]
    · ext i j; simp [Matrix.vecMulVec_apply]

private lemma realMatToComplex_injective {n : Type*} :
    Function.Injective (realMatToComplex : Matrix n n ℝ → Matrix n n ℂ) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)

private lemma realVecToComplex_injective {n : Type*} :
    Function.Injective (realVecToComplex : (n → ℝ) → (n → ℂ)) := by
  intro u v h
  ext i
  exact Complex.ofReal_injective (congr_fun h i)

private lemma realMatToComplex_mul_helper {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    realMatToComplex (A * B) = realMatToComplex A * realMatToComplex B := by
  ext i j; simp [Matrix.mul_apply]

private lemma realMatToComplex_inv_helper {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (realMatToComplex A)⁻¹ = realMatToComplex A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← realMatToComplex_mul_helper, Matrix.mul_nonsing_inv _ hA]
  ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

private lemma realMatToComplex_mulVec_helper {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (v : n → ℝ) :
    (realMatToComplex A).mulVec (realVecToComplex v) = realVecToComplex (A.mulVec v) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma realVecToComplex_vecMulVec_helper {n : Type*} (u v : n → ℝ) :
    Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v) =
      realMatToComplex (Matrix.vecMulVec u v) := by
  ext i j; simp [Matrix.vecMulVec_apply]

private lemma mat_mul_vecMulVec {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (u v : n → ℂ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A.mulVec u) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private lemma trig_fourier_three_point_zero {n : Type*} (A₀ Apos Aneg : Matrix n n ℂ)
    (h0 : A₀ + Apos + Aneg = 0)
    (hpos : A₀ + Complex.I • Apos - Complex.I • Aneg = 0)
    (hneg : A₀ - Complex.I • Apos + Complex.I • Aneg = 0) :
    A₀ = 0 ∧ Apos = 0 ∧ Aneg = 0 := by
  have hall : ∀ i j, A₀ i j = 0 ∧ Apos i j = 0 ∧ Aneg i j = 0 := by
    intro i j
    have e0 : A₀ i j + Apos i j + Aneg i j = 0 := congr_fun (congr_fun h0 i) j
    have ep : A₀ i j + Complex.I * Apos i j - Complex.I * Aneg i j = 0 :=
      congr_fun (congr_fun hpos i) j
    have en : A₀ i j - Complex.I * Apos i j + Complex.I * Aneg i j = 0 :=
      congr_fun (congr_fun hneg i) j
    have hA0 : A₀ i j = 0 := by
      have h2 : 2 * A₀ i j = 0 := by linear_combination ep + en
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hsum : Apos i j + Aneg i j = 0 := by linear_combination e0 - hA0
    have hdiff : Complex.I * (Apos i j - Aneg i j) = 0 := by linear_combination ep - hA0
    have hsub : Apos i j - Aneg i j = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left Complex.I_ne_zero
    have hAp : Apos i j = 0 := by
      have h2 : 2 * Apos i j = 0 := by linear_combination hsum + hsub
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hAn : Aneg i j = 0 := by linear_combination hsum - hAp
    exact ⟨hA0, hAp, hAn⟩
  exact ⟨Matrix.ext fun i j => (hall i j).1, Matrix.ext fun i j => (hall i j).2.1,
    Matrix.ext fun i j => (hall i j).2.2⟩

/-! ## Lemma 1: Equivalence Between FDG and FR Schemes (Equations (48)–(52)) -/

/-- Sufficiency of Lemma 1 conditions for semi-discrete equivalence: when $\mathbf{M}+\mathbf{K}$
and $\mathbf{M}+\mathbf{Q}$ are invertible, $\mathbf{K}\mathbf{D} = 0$,
$(\mathbf{M}+\mathbf{K})^{-1}\mathbf{r} = (\mathbf{M}+\mathbf{Q})^{-1}\mathbf{r}$, and
$(\mathbf{M}+\mathbf{K})^{-1}\mathbf{l} = (\mathbf{M}+\mathbf{Q})^{-1}\mathbf{l}$, applying
$(\mathbf{M}+\mathbf{K})^{-1}$ to the FDG right-hand side yields the FR right-hand side for
every flux vector and boundary flux pair. -/
theorem fdg_eq_fr_semiDiscrete_of_conds {p : ℕ} (B : PolyBasis p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    (_hMQ : IsUnit (B.massMatrix + Q).det)
    (hKD : K * B.derivMatrix = 0)
    (hr : (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec)
    (hl : (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec)
    (fHat : Fin (p + 1) → ℝ) (fStarR fStarL : ℝ) :
    (B.massMatrix + K)⁻¹.mulVec (fdgGeneralRhs B fHat fStarR fStarL) =
      frRhs B Q fHat fStarR fStarL := by
  have hMD : (B.massMatrix + K)⁻¹ * (B.massMatrix * B.derivMatrix) = B.derivMatrix := by
    have hsum : (B.massMatrix + K) * B.derivMatrix = B.massMatrix * B.derivMatrix := by
      rw [Matrix.add_mul, hKD, add_zero]
    rw [← hsum, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mul]
  rw [fdgGeneralRhs_def, frRhs_def]
  dsimp only
  rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMD,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hr, hl,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]

/-- Sufficiency of Lemma 1 conditions for Bloch-wave equivalence:
$\mathbf{H}_{FDG}(B, \mathbf{K}, \alpha, \theta) = \mathbf{H}_{FR}(B, \mathbf{Q}, \alpha, \theta)$
for all $\alpha, \theta \in \mathbb{R}$. -/
theorem fdg_eq_fr_blochOp_of_conds {p : ℕ} (B : PolyBasis p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    (hMQ : IsUnit (B.massMatrix + Q).det)
    (hKD : K * B.derivMatrix = 0)
    (hr : (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec)
    (hl : (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec)
    (α θ : ℝ) :
    fdgBlochOp B K α θ = frBlochOp B Q α θ := by
  have hMD : (B.massMatrix + K)⁻¹ * (B.massMatrix * B.derivMatrix) = B.derivMatrix := by
    have hsum : (B.massMatrix + K) * B.derivMatrix = B.massMatrix * B.derivMatrix := by
      rw [Matrix.add_mul, hKD, add_zero]
    rw [← hsum, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mul]
  have hMD_C :
      (realMatToComplex (B.massMatrix + K))⁻¹ *
        realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix =
      realMatToComplex B.derivMatrix := by
    rw [realMatToComplex_inv_helper hMK, Matrix.mul_assoc, ← realMatToComplex_mul_helper,
      ← realMatToComplex_mul_helper, hMD]
  have hr_C :
      (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.rightVec) =
        (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.rightVec) := by
    rw [realMatToComplex_inv_helper hMK, realMatToComplex_mulVec_helper, hr,
      ← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMQ]
  have hl_C :
      (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.leftVec) =
        (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.leftVec) := by
    rw [realMatToComplex_inv_helper hMK, realMatToComplex_mulVec_helper, hl,
      ← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMQ]
  have houter : ∀ u v : Fin (p + 1) → ℝ,
      (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex u) =
        (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex u) →
      (realMatToComplex (B.massMatrix + K))⁻¹ *
          Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v) =
        (realMatToComplex (B.massMatrix + Q))⁻¹ *
          Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v) := by
    intro u v huv
    rw [mat_mul_vecMulVec, huv, ← mat_mul_vecMulVec]
  rw [fdgBlochOp_def, frBlochOp_def]
  dsimp only
  rw [hMD_C, houter _ _ hr_C, houter _ _ hl_C, houter _ _ hr_C, houter _ _ hl_C]

private lemma fdg_sub_fr_blochOp_decomp {p : ℕ} (B : PolyBasis p)
    (K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (α θ : ℝ) :
    fdgBlochOp B K α θ - frBlochOp B Q α θ =
      ((realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix -
        realMatToComplex B.derivMatrix -
        ((α / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.rightVec)) +
        (((2 - α) / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec))) +
      Complex.exp (Complex.I * (θ : ℂ)) •
        (((α / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.leftVec))) +
      Complex.exp (-Complex.I * (θ : ℂ)) •
        (-(((2 - α) / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec))) := by
  rw [fdgBlochOp_def, frBlochOp_def]
  dsimp only
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_mul, smul_eq_mul]
  ring

/-- **Lemma 1 (`lem:equivalence`)**: For any non-upwind, non-downwind numerical flux
($\alpha \neq 0$ and $\alpha \neq 2$) and invertible $\mathbf{M} + \mathbf{K}$,
$\mathbf{M} + \mathbf{Q}$, the FDG and FR Bloch-wave operators coincide for all wavenumbers
$\theta \in \mathbb{R}$ if and only if
1. $\mathbf{K}\mathbf{D} = 0$,
2. $(\mathbf{M} + \mathbf{K})^{-1}\mathbf{r} = (\mathbf{M} + \mathbf{Q})^{-1}\mathbf{r}$, and
3. $(\mathbf{M} + \mathbf{K})^{-1}\mathbf{l} = (\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l}$. -/
theorem fdg_eq_fr_blochOp_iff {p : ℕ} (B : PolyBasis p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    (hMQ : IsUnit (B.massMatrix + Q).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    (∀ θ : ℝ, fdgBlochOp B K α θ = frBlochOp B Q α θ) ↔
      K * B.derivMatrix = 0 ∧
        (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec ∧
        (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
  constructor
  · intro hθ
    let A₀ :=
      (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix -
        realMatToComplex B.derivMatrix -
        ((α / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.rightVec)) +
        (((2 - α) / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec))
    let Apos :=
      ((α / 2 : ℝ) : ℂ) •
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.leftVec))
    let Aneg :=
      -(((2 - α) / 2 : ℝ) : ℂ) •
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec))
    have h0 : A₀ + Apos + Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ 0)
      have hneg0 : (-Complex.I * 0 : ℂ) = 0 := by ring
      rw [fdg_sub_fr_blochOp_decomp, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_smul, hneg0, Complex.exp_zero, one_smul] at h
      exact h
    have hpos : A₀ + Complex.I • Apos - Complex.I • Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ (Real.pi / 2))
      rw [fdg_sub_fr_blochOp_decomp] at h
      have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      have hexp2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
        have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp1, hexp2, neg_smul, ← sub_eq_add_neg] at h
      exact h
    have hneg : A₀ - Complex.I • Apos + Complex.I • Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ (-(Real.pi / 2)))
      rw [fdg_sub_fr_blochOp_decomp] at h
      have hexp1 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
        have harg : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      have hexp2 : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
        have harg : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp1, hexp2, neg_smul, ← sub_eq_add_neg] at h
      exact h
    obtain ⟨hA0, hApos, hAneg⟩ := trig_fourier_three_point_zero A₀ Apos Aneg h0 hpos hneg
    have hα_half_ne : (((α / 2 : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero hα0 two_ne_zero)
    have h2α_half_ne : ((((2 - α) / 2 : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hα2.symm) two_ne_zero)
    have hr_C :
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.rightVec) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.rightVec) := by
      have h1 :
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.rightVec) (realVecToComplex B.leftVec)) = 0 :=
        (smul_eq_zero.mp hApos).resolve_left hα_half_ne
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, vecMulVec_eq_zero_iff] at h1
      have hdiff := h1.resolve_right (realVecToComplex_ne_zero (polyBasis_leftVec_ne_zero B))
      exact sub_eq_zero.mp hdiff
    have hl_C :
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.leftVec) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.leftVec) := by
      have hAneg' := hAneg
      dsimp only [Aneg] at hAneg'
      rw [neg_smul] at hAneg'
      have hneg' :
          (((2 - α) / 2 : ℝ) : ℂ) •
            (((realMatToComplex (B.massMatrix + K))⁻¹ -
                (realMatToComplex (B.massMatrix + Q))⁻¹) *
              Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec)) = 0 :=
        neg_eq_zero.mp hAneg'
      have h1 :
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec)) = 0 :=
        (smul_eq_zero.mp hneg').resolve_left h2α_half_ne
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, vecMulVec_eq_zero_iff] at h1
      have hdiff := h1.resolve_right (realVecToComplex_ne_zero (polyBasis_rightVec_ne_zero B))
      exact sub_eq_zero.mp hdiff
    have hr : (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec := by
      apply realVecToComplex_injective
      rw [← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMK, hr_C,
        realMatToComplex_inv_helper hMQ, realMatToComplex_mulVec_helper]
    have hl : (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
      apply realVecToComplex_injective
      rw [← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMK, hl_C,
        realMatToComplex_inv_helper hMQ, realMatToComplex_mulVec_helper]
    have houter_zero : ∀ u v : Fin (p + 1) → ℝ,
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex u) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex u) →
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex u) (realVecToComplex v)) = 0 := by
      intro u v huv
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, sub_eq_zero.mpr huv]
      ext i j; simp [Matrix.vecMulVec_apply]
    have hMD_C :
        (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix =
        realMatToComplex B.derivMatrix := by
      have h0' := hA0
      dsimp only [A₀] at h0'
      rw [houter_zero _ _ hr_C, houter_zero _ _ hl_C, smul_zero, smul_zero, sub_zero,
        add_zero] at h0'
      exact sub_eq_zero.mp h0'
    have hMD : (B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix = B.derivMatrix := by
      apply realMatToComplex_injective
      rw [realMatToComplex_mul_helper, realMatToComplex_mul_helper,
        ← realMatToComplex_inv_helper hMK, hMD_C]
    have hKD : K * B.derivMatrix = 0 := by
      have hmul : (B.massMatrix + K) * ((B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix) =
          (B.massMatrix + K) * B.derivMatrix := congr_arg ((B.massMatrix + K) * ·) hMD
      have hleft : (B.massMatrix + K) * ((B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix) =
          B.massMatrix * B.derivMatrix := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mul]
      rw [hleft, Matrix.add_mul] at hmul
      ext i j
      have hij := congr_fun (congr_fun hmul i) j
      simp only [Matrix.add_apply] at hij
      exact left_eq_add.mp hij
    exact ⟨hKD, hr, hl⟩
  · rintro ⟨hKD, hr, hl⟩ θ
    exact fdg_eq_fr_blochOp_of_conds B hMK hMQ hKD hr hl α θ

/-- **Lemma 1 Part 1**: An FDG scheme with $\mathbf{M} + \mathbf{K}$ invertible can be expressed
in FR form (for non-upwind/non-downwind fluxes $\alpha \notin \{0, 2\}$) if and only if
$\mathbf{K}\mathbf{D} = 0$. -/
theorem fdg_expressible_as_fr_iff {p : ℕ} (B : PolyBasis p)
    {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    (∃ Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (B.massMatrix + Q).det ∧
      ∀ θ : ℝ, fdgBlochOp B K α θ = frBlochOp B Q α θ) ↔
    K * B.derivMatrix = 0 := by
  constructor
  · rintro ⟨Q, hMQ, hθ⟩
    exact ((fdg_eq_fr_blochOp_iff B hMK hMQ hα0 hα2).mp hθ).1
  · intro hKD
    refine ⟨K, hMK, fun θ => ?_⟩
    exact fdg_eq_fr_blochOp_of_conds B hMK hMK hKD rfl rfl α θ

/-- **Lemma 1 Part 2**: An FR scheme with $\mathbf{M} + \mathbf{Q}$ invertible can be expressed
in FDG form (for non-upwind/non-downwind fluxes $\alpha \notin \{0, 2\}$) if and only if there
exists $\mathbf{K}$ with $\mathbf{M} + \mathbf{K}$ invertible satisfying
$\mathbf{K}\mathbf{D} = 0$, $(\mathbf{M} + \mathbf{K})^{-1}\mathbf{r} =
(\mathbf{M} + \mathbf{Q})^{-1}\mathbf{r}$, and
$(\mathbf{M} + \mathbf{K})^{-1}\mathbf{l} = (\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l}$. -/
theorem fr_expressible_as_fdg_iff {p : ℕ} (B : PolyBasis p)
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMQ : IsUnit (B.massMatrix + Q).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2) :
    (∃ K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (B.massMatrix + K).det ∧
      ∀ θ : ℝ, fdgBlochOp B K α θ = frBlochOp B Q α θ) ↔
    ∃ K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (B.massMatrix + K).det ∧
      K * B.derivMatrix = 0 ∧
      (B.massMatrix + K)⁻¹.mulVec B.rightVec = (B.massMatrix + Q)⁻¹.mulVec B.rightVec ∧
      (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
  constructor
  · rintro ⟨K, hMK, hθ⟩
    obtain ⟨hKD, hr, hl⟩ := (fdg_eq_fr_blochOp_iff B hMK hMQ hα0 hα2).mp hθ
    exact ⟨K, hMK, hKD, hr, hl⟩
  · rintro ⟨K, hMK, hKD, hr, hl⟩
    refine ⟨K, hMK, fun θ => ?_⟩
    exact fdg_eq_fr_blochOp_of_conds B hMK hMQ hKD hr hl α θ

/-! ## Degenerate Pure-Upwind ($\alpha = 0$) Case (`paper.tex` line 957) -/

/-- For a pure-upwind numerical flux ($\alpha = 0$), the $e^{I\theta}$ terms vanish identically,
so FDG and FR Bloch operators coincide if and only if $\mathbf{K}\mathbf{D} = 0$ and
$(\mathbf{M} + \mathbf{K})^{-1}\mathbf{l} = (\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l}$. -/
theorem fdg_eq_fr_blochOp_upwind_iff {p : ℕ} (B : PolyBasis p)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (B.massMatrix + K).det)
    (hMQ : IsUnit (B.massMatrix + Q).det) :
    (∀ θ : ℝ, fdgBlochOp B K 0 θ = frBlochOp B Q 0 θ) ↔
      K * B.derivMatrix = 0 ∧
        (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
  constructor
  · intro hθ
    let A₀ :=
      (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix -
        realMatToComplex B.derivMatrix +
        (((2 - 0) / 2 : ℝ) : ℂ) •
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec))
    let Aneg :=
      -(((2 - 0) / 2 : ℝ) : ℂ) •
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec))
    have h0 : A₀ + 0 + Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ 0)
      rw [fdg_sub_fr_blochOp_decomp] at h
      simpa [A₀, Aneg] using h
    have hpos : A₀ + Complex.I • (0 : Matrix _ _ ℂ) - Complex.I • Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ (Real.pi / 2))
      rw [fdg_sub_fr_blochOp_decomp] at h
      have hexp2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
        have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp2] at h
      simpa [A₀, Aneg, sub_eq_add_neg] using h
    have hneg : A₀ - Complex.I • (0 : Matrix _ _ ℂ) + Complex.I • Aneg = 0 := by
      have h := sub_eq_zero.mpr (hθ (-(Real.pi / 2)))
      rw [fdg_sub_fr_blochOp_decomp] at h
      have hexp2 : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
        have harg : -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hexp2] at h
      simpa [A₀, Aneg, sub_eq_add_neg] using h
    obtain ⟨hA0, _, hAneg⟩ := trig_fourier_three_point_zero A₀ 0 Aneg h0 hpos hneg
    have hl_C :
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.leftVec) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.leftVec) := by
      have h1 :
          (((realMatToComplex (B.massMatrix + K))⁻¹ -
              (realMatToComplex (B.massMatrix + Q))⁻¹) *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.rightVec)) = 0 := by
        simpa [Aneg] using hAneg
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, vecMulVec_eq_zero_iff] at h1
      have hdiff := h1.resolve_right (realVecToComplex_ne_zero (polyBasis_rightVec_ne_zero B))
      exact sub_eq_zero.mp hdiff
    have hl : (B.massMatrix + K)⁻¹.mulVec B.leftVec = (B.massMatrix + Q)⁻¹.mulVec B.leftVec := by
      apply realVecToComplex_injective
      rw [← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMK, hl_C,
        realMatToComplex_inv_helper hMQ, realMatToComplex_mulVec_helper]
    have houter_zero :
        (((realMatToComplex (B.massMatrix + K))⁻¹ -
            (realMatToComplex (B.massMatrix + Q))⁻¹) *
          Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex B.leftVec)) = 0 := by
      rw [mat_mul_vecMulVec, Matrix.sub_mulVec, sub_eq_zero.mpr hl_C]
      ext i j; simp [Matrix.vecMulVec_apply]
    have hMD_C :
        (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix =
        realMatToComplex B.derivMatrix := by
      have h0' := hA0
      dsimp only [A₀] at h0'
      rw [houter_zero, smul_zero, add_zero] at h0'
      exact sub_eq_zero.mp h0'
    have hMD : (B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix = B.derivMatrix := by
      apply realMatToComplex_injective
      rw [realMatToComplex_mul_helper, realMatToComplex_mul_helper,
        ← realMatToComplex_inv_helper hMK, hMD_C]
    have hKD : K * B.derivMatrix = 0 := by
      have hmul : (B.massMatrix + K) * ((B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix) =
          (B.massMatrix + K) * B.derivMatrix := congr_arg ((B.massMatrix + K) * ·) hMD
      have hleft : (B.massMatrix + K) * ((B.massMatrix + K)⁻¹ * B.massMatrix * B.derivMatrix) =
          B.massMatrix * B.derivMatrix := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mul]
      rw [hleft, Matrix.add_mul] at hmul
      ext i j
      have hij := congr_fun (congr_fun hmul i) j
      simp only [Matrix.add_apply] at hij
      exact left_eq_add.mp hij
    exact ⟨hKD, hl⟩
  · rintro ⟨hKD, hl⟩ θ
    have hMD : (B.massMatrix + K)⁻¹ * (B.massMatrix * B.derivMatrix) = B.derivMatrix := by
      have hsum : (B.massMatrix + K) * B.derivMatrix = B.massMatrix * B.derivMatrix := by
        rw [Matrix.add_mul, hKD, add_zero]
      rw [← hsum, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mul]
    have hMD_C :
        (realMatToComplex (B.massMatrix + K))⁻¹ *
          realMatToComplex B.massMatrix * realMatToComplex B.derivMatrix =
        realMatToComplex B.derivMatrix := by
      rw [realMatToComplex_inv_helper hMK, Matrix.mul_assoc, ← realMatToComplex_mul_helper,
        ← realMatToComplex_mul_helper, hMD]
    have hl_C :
        (realMatToComplex (B.massMatrix + K))⁻¹.mulVec (realVecToComplex B.leftVec) =
          (realMatToComplex (B.massMatrix + Q))⁻¹.mulVec (realVecToComplex B.leftVec) := by
      rw [realMatToComplex_inv_helper hMK, realMatToComplex_mulVec_helper, hl,
        ← realMatToComplex_mulVec_helper, ← realMatToComplex_inv_helper hMQ]
    have houter : ∀ v : Fin (p + 1) → ℝ,
        (realMatToComplex (B.massMatrix + K))⁻¹ *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex v) =
          (realMatToComplex (B.massMatrix + Q))⁻¹ *
            Matrix.vecMulVec (realVecToComplex B.leftVec) (realVecToComplex v) := by
      intro v
      rw [mat_mul_vecMulVec, hl_C, ← mat_mul_vecMulVec]
    rw [fdgBlochOp_def, frBlochOp_def]
    dsimp only
    rw [hMD_C, houter _, houter _]
    simp

/-! ## Characterization of $\mathbf{K}\mathbf{D} = 0$ and Theorem 4 (Appendix A) -/

/-- In the Legendre basis, $\mathbf{K}\mathbf{D} = 0$ if and only if columns $0, \dots, p - 1$
of $\mathbf{K}$ vanish identically (`paper.tex` Eq. (53)). -/
theorem legendre_mul_diffMatrix_eq_zero_iff (p : ℕ)
    (K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    K * legendreDiffMatrix p = 0 ↔
      ∀ (i j : Fin (p + 1)), j.1 < p → K i j = 0 := by
  constructor
  · intro hKD i j hj
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j.1 = m := ⟨j.1, rfl⟩
    revert j
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj hm
      subst hm
      let r : Fin (p + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
      have h0 : (K * legendreDiffMatrix p) i r = 0 := congr_fun (congr_fun hKD i) r
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at h0
      · have hd : legendreDiffMatrix p j r = 2 * (j.1 : ℝ) + 1 := by
          simp only [legendreDiffMatrix_apply, r]
          have hlt : j.1 < j.1 + 1 := Nat.lt_succ_self j.1
          simp [hlt]
        rw [hd] at h0
        have hpos : (2 * (j.1 : ℝ) + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.mp h0).resolve_right hpos
      · intro s _ hsj
        by_cases hslt : s.1 < j.1
        · rw [ih s.1 hslt s (by omega) rfl, zero_mul]
        · have hsge : j.1 + 1 ≤ s.1 := by
            have hne : s.1 ≠ j.1 := fun h => hsj (Fin.ext h)
            omega
          have hd0 : legendreDiffMatrix p s r = 0 := by
            rw [legendreDiffMatrix_apply]
            refine ite_eq_right_iff.mpr fun h => ?_
            dsimp [r] at h
            omega
          rw [hd0, mul_zero]
      · intro hj_mem
        exact absurd (Finset.mem_univ j) hj_mem
  · intro hK
    ext i r
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hslt : s.1 < p
    · rw [hK i s hslt, zero_mul]
    · have hsp : s.1 = p := by have := s.2; omega
      have hd0 : legendreDiffMatrix p s r = 0 := by
        rw [legendreDiffMatrix_apply]
        refine ite_eq_right_iff.mpr fun h => ?_
        have := r.2
        omega
      rw [hd0, mul_zero]

/-- **Degenerate Upwind ($\alpha = 0$) FR-to-FDG Expressibility (`paper.tex` line 957)**:
In the Legendre basis, for a pure-upwind flux ($\alpha = 0$) and any FR matrix $\mathbf{Q}$ with
$\mathbf{M} + \mathbf{Q}$ invertible and $((\mathbf{M} + \mathbf{Q})^{-1}\mathbf{l})_p \neq 0$,
there exists a filtering matrix $\mathbf{K}$ with $\mathbf{M} + \mathbf{K}$ invertible such that
$\mathbf{H}_{FDG}(\mathbf{K}, 0, \theta) = \mathbf{H}_{FR}(\mathbf{Q}, 0, \theta)$ for all
$\theta \in \mathbb{R}$. -/
theorem exists_fdg_of_fr_upwind (p : ℕ)
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMQ : IsUnit (legendreMassMatrix p + Q).det)
    (hwp : ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p))
      ⟨p, Nat.lt_succ_self p⟩ ≠ 0) :
    ∃ K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ,
      IsUnit (legendreMassMatrix p + K).det ∧
      ∀ θ : ℝ,
        fdgBlochOp (legendrePolyBasis p) K 0 θ = frBlochOp (legendrePolyBasis p) Q 0 θ := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let w : Fin (p + 1) → ℝ := (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p)
  let κ : Fin (p + 1) → ℝ := fun i =>
    (legendreLeftVec p i - (2 / (2 * (i.1 : ℝ) + 1)) * w i) / w ip
  let K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    Matrix.of fun i j => if j = ip then κ i else 0
  have hKD : K * legendreDiffMatrix p = 0 := by
    rw [legendre_mul_diffMatrix_eq_zero_iff]
    intro i j hj
    have hjne : j ≠ ip := fun h => by
      have := congr_arg Fin.val h; dsimp [ip] at this; omega
    simp [K, hjne]
  have hMK_upper : (legendreMassMatrix p + K).BlockTriangular id := by
    intro i j hij
    have hjne : j ≠ ip := fun h => by
      have := congr_arg Fin.val h; dsimp [ip] at this; dsimp [id] at hij; have := i.2; omega
    have hine : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [K, legendreMassMatrix_apply, hine, hjne]
  have hMK_det_ne : (legendreMassMatrix p + K).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hMK_upper, Finset.prod_ne_zero_iff]
    intro i _
    by_cases hip : i = ip
    · subst hip
      have hwp' : w ip ≠ 0 := hwp
      have hdiag : (legendreMassMatrix p + K) ip ip = legendreLeftVec p ip / w ip := by
        simp only [Matrix.add_apply, legendreMassMatrix_apply, K, Matrix.of_apply, ite_true, κ]
        field_simp [hwp']
        ring
      rw [hdiag]
      have hlp : legendreLeftVec p ip = (-1 : ℝ) ^ p := by
        simp [legendreLeftVec_apply, ip]
      rw [hlp]
      exact div_ne_zero (pow_ne_zero p (by norm_num)) hwp
    · simp only [Matrix.add_apply, legendreMassMatrix_apply, K, Matrix.of_apply, ite_true, hip,
        ite_false, add_zero]
      have hpos : (2 * (i.1 : ℝ) + 1) ≠ 0 := by positivity
      exact div_ne_zero two_ne_zero hpos
  have hMK : IsUnit (legendreMassMatrix p + K).det := hMK_det_ne.isUnit
  have hMK_mul_w : (legendreMassMatrix p + K).mulVec w = legendreLeftVec p := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, legendreMassMatrix_apply, K,
      Matrix.of_apply]
    by_cases hip : i = ip
    · subst hip
      have hwp' : w ip ≠ 0 := hwp
      rw [Finset.sum_eq_single ip]
      · simp only [ite_true, κ]
        rw [add_mul, div_mul_cancel₀ _ hwp']
        ring
      · intro k _ hkip
        have hipk : ip ≠ k := fun h => hkip h.symm
        simp [hkip, hipk]
      · intro hip_mem
        exact absurd (Finset.mem_univ ip) hip_mem
    · have hipi : ip ≠ i := fun h => hip h.symm
      rw [Finset.sum_eq_add i ip hip]
      · simp only [ite_true, hip, ite_false, add_zero, zero_add, κ]
        rw [div_mul_cancel₀ _ hwp]
        ring
      · intro k _ hk_ne
        have hki : k ≠ i := hk_ne.1
        have hkip : k ≠ ip := hk_ne.2
        have hik : i ≠ k := fun h => hki h.symm
        simp [hik, hkip]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
      · intro hip_mem; exact absurd (Finset.mem_univ ip) hip_mem
  have hl :
      (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) =
        (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) := by
    change (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) = w
    rw [← hMK_mul_w, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMK, Matrix.one_mulVec]
  refine ⟨K, hMK, fun θ => ?_⟩
  exact (fdg_eq_fr_blochOp_upwind_iff (legendrePolyBasis p) hMK hMQ).mpr ⟨hKD, hl⟩ θ

/-- **Theorem 4 Part 1**: Every symmetric FDG filtering matrix $\mathbf{K} = \mathbf{K}^T$
satisfying $\mathbf{K}\mathbf{D} = 0$ in the Legendre basis is an ESFR filtering matrix
$\mathbf{K} = \frac{c_p}{2} (\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$. -/
theorem theorem4_symm_fdg_eq_esfr (p : ℕ)
    {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hKD : K * legendreDiffMatrix p = 0)
    (hSymm : K.IsSymm) :
    ∃ c_p : ℝ,
      K = (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let c_p : ℝ := K ip ip / (legendreLeadDerivConst p) ^ 2
  refine ⟨c_p, ?_⟩
  have hcol := (legendre_mul_diffMatrix_eq_zero_iff p K).mp hKD
  rw [transpose_diffPow_p_mul_mass_mul_diffPow_p p]
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    by_cases hip : i.1 = p
    · have hi_eq : i = ip := Fin.ext hip
      subst hi_eq
      simp only [hip, ite_true, c_p]
      have hkc : legendreLeadDerivConst p ≠ 0 := (legendreLeadDerivConst_pos p).ne'
      have hk_ne : (legendreLeadDerivConst p) ^ 2 ≠ 0 := pow_ne_zero 2 hkc
      have hdiv : K ip ip / (legendreLeadDerivConst p) ^ 2 / 2 *
          (2 * (legendreLeadDerivConst p) ^ 2) = K ip ip := by
        field_simp [hk_ne]
      exact hdiv.symm
    · have hilt : i.1 < p := by have := i.2; omega
      rw [hcol i i hilt]
      simp [hip]
  · simp only [hij, ite_false]
    by_cases hjlt : j.1 < p
    · rw [hcol i j hjlt, mul_zero]
    · have hjp : j.1 = p := by have := j.2; omega
      have hilt : i.1 < p := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        have := i.2; omega
      rw [← hSymm.apply i j, hcol j i hilt, mul_zero]

/-- **Theorem 4 Part 2 (Sharp Parity Refinement)**: Under the Lemma 1 equivalence conditions
and parity commutation $\mathbf{J}\mathbf{Q} = \mathbf{Q}\mathbf{J}$ in the Legendre basis,
every entry $\mathbf{K}_{ip}$ with $i$ of opposite parity to $p$ ($i \not\equiv p \pmod 2$)
vanishes. -/
theorem theorem4_parity_comm_refinement (p : ℕ)
    {K Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : IsUnit (legendreMassMatrix p + K).det)
    (hMQ : IsUnit (legendreMassMatrix p + Q).det)
    (hKD : K * legendreDiffMatrix p = 0)
    (hr : (legendreMassMatrix p + K)⁻¹.mulVec (legendreRightVec p) =
      (legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p))
    (hl : (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) =
      (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p))
    (hJQ : legendreParityMat p * Q = Q * legendreParityMat p) :
    ∀ i : Fin (p + 1), i.1 < p → (i.1 % 2 ≠ p % 2) →
      K i ⟨p, Nat.lt_succ_self p⟩ = 0 := by
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have hcol := (legendre_mul_diffMatrix_eq_zero_iff p K).mp hKD
  have hInvComm := legendreParityMat_mul_massAdd_inv hJQ hMQ
  let w : Fin (p + 1) → ℝ := (legendreMassMatrix p + K)⁻¹.mulVec (legendreRightVec p)
  have hMKw_r : (legendreMassMatrix p + K).mulVec w = legendreRightVec p := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mulVec]
  have hJw_eq : (legendreParityMat p).mulVec w =
      (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) := by
    calc (legendreParityMat p).mulVec w
        = (legendreParityMat p).mulVec
            ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p)) := by rw [← hr]
      _ = (legendreMassMatrix p + Q)⁻¹.mulVec
            ((legendreParityMat p).mulVec (legendreRightVec p)) := by
            rw [Matrix.mulVec_mulVec, hInvComm, ← Matrix.mulVec_mulVec]
      _ = (legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) := by
            rw [← legendreLeftVec_eq_parity_mulVec_right]
      _ = (legendreMassMatrix p + K)⁻¹.mulVec (legendreLeftVec p) := hl.symm
  have hMKJw_l : (legendreMassMatrix p + K).mulVec ((legendreParityMat p).mulVec w) =
      legendreLeftVec p := by
    rw [hJw_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mulVec]
  have hrow_eq : ∀ r : Fin (p + 1),
      (legendreMassMatrix p + K).mulVec w r =
        (2 / (2 * (r.1 : ℝ) + 1)) * w r + K r ip * w ip := by
    intro r
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, legendreMassMatrix_apply]
    by_cases hrp : r = ip
    · subst hrp
      rw [Finset.sum_eq_single ip]
      · simp only [ite_true]; ring
      · intro s _ hsip
        have hip_s : ip ≠ s := fun h => hsip h.symm
        have hslt : s.1 < p := by
          have hne : s.1 ≠ p := fun h => hsip (Fin.ext h)
          have := s.2; omega
        simp [hip_s, hcol ip s hslt]
      · intro hip_mem; exact absurd (Finset.mem_univ ip) hip_mem
    · have hrlt : r.1 < p := by
        have hne : r.1 ≠ p := fun h => hrp (Fin.ext h)
        have := r.2; omega
      rw [Finset.sum_eq_add r ip hrp]
      · simp only [ite_true, hrp, ite_false, zero_add, hcol r r hrlt, add_zero]
      · intro s _ hs_ne
        have hsr : s ≠ r := hs_ne.1
        have hsip : s ≠ ip := hs_ne.2
        have hrs : r ≠ s := fun h => hsr h.symm
        have hslt : s.1 < p := by
          have hne : s.1 ≠ p := fun h => hsip (Fin.ext h)
          have := s.2; omega
        simp [hrs, hcol r s hslt]
      · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem
      · intro hip_mem; exact absurd (Finset.mem_univ ip) hip_mem
  have hwp_ne : w ip ≠ 0 := by
    have hp_eq := congr_fun hMKw_r ip
    rw [hrow_eq ip] at hp_eq
    have hrp : legendreRightVec p ip = 1 := legendreRightVec_apply p ip
    rw [hrp] at hp_eq
    intro h0
    rw [h0, mul_zero, mul_zero, add_zero] at hp_eq
    norm_num at hp_eq
  intro i hilt hpar_ne
  have hri : (2 / (2 * (i.1 : ℝ) + 1)) * w i + K i ip * w ip = 1 := by
    have hi := congr_fun hMKw_r i
    rw [hrow_eq i, legendreRightVec_apply] at hi
    exact hi
  have hli : (2 / (2 * (i.1 : ℝ) + 1)) * ((-1 : ℝ) ^ i.1 * w i) +
      K i ip * ((-1 : ℝ) ^ p * w ip) = (-1 : ℝ) ^ i.1 := by
    have hi := congr_fun hMKJw_l i
    have hip_ne : i ≠ ip := fun h => by
      have := congr_arg Fin.val h; dsimp [ip] at this; omega
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, legendreMassMatrix_apply] at hi
    rw [Finset.sum_eq_add i ip hip_ne] at hi
    · simp only [ite_true, hip_ne, ite_false, zero_add, hcol i i hilt, add_zero,
        legendreLeftVec_apply, legendreParityMat_apply, ip] at hi
      have hsi : (∑ x : Fin (p + 1), (if i = x then (-1 : ℝ) ^ i.1 else 0) * w x) =
          (-1 : ℝ) ^ i.1 * w i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; have hix : i ≠ x := fun h => hxi h.symm; simp [hix]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      have hsp : (∑ x : Fin (p + 1),
          (if (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) = x then (-1 : ℝ) ^ p else 0) * w x) =
          (-1 : ℝ) ^ p * w ip := by
        rw [Finset.sum_eq_single ip]
        · simp [ip]
        · intro x _ hxip
          have hipx : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ≠ x :=
            fun h => hxip (Fin.ext (congr_arg Fin.val h).symm)
          simp [hipx]
        · intro hmem; exact absurd (Finset.mem_univ ip) hmem
      rw [hsi, hsp] at hi
      exact hi
    · intro s _ hs_ne
      have hsi : s ≠ i := hs_ne.1
      have hsip : s ≠ ip := hs_ne.2
      have his : i ≠ s := fun h => hsi h.symm
      have hslt : s.1 < p := by
        have hne : s.1 ≠ p := fun h => hsip (Fin.ext h)
        have := s.2; omega
      simp [his, hcol i s hslt]
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    · intro hip_mem; exact absurd (Finset.mem_univ ip) hip_mem
  have hprod : ((-1 : ℝ) ^ p - (-1 : ℝ) ^ i.1) * (K i ip * w ip) = 0 := by
    have hc := congr_arg₂ (· - (-1 : ℝ) ^ i.1 * ·) hli hri
    linear_combination hc
  have hsign_ne : (-1 : ℝ) ^ p - (-1 : ℝ) ^ i.1 ≠ 0 := by
    rcases Nat.even_or_odd p with hp_ev | hp_od <;>
      rcases Nat.even_or_odd i.1 with hi_ev | hi_od
    · rw [Nat.even_iff] at hp_ev hi_ev; omega
    · rw [hp_ev.neg_one_pow, hi_od.neg_one_pow]; norm_num
    · rw [hp_od.neg_one_pow, hi_ev.neg_one_pow]; norm_num
    · rw [Nat.odd_iff] at hp_od hi_od; omega
  have hkw : K i ip * w ip = 0 := (mul_eq_zero.mp hprod).resolve_left hsign_ne
  exact (mul_eq_zero.mp hkw).resolve_right hwp_ne

/-- **Explicit $p = 2$ Counterexample to Theorem 4 Part 2 (`README.md#formalization-notes`)**:
For $p = 2$, taking $\mathbf{K} = \mathbf{Q} = E_{0, 2}$ (with entry $1$ at $(0, 2)$ and $0$
elsewhere) satisfies all Lemma 1 equivalence conditions and $\mathbf{J}\mathbf{Q} =
\mathbf{Q}\mathbf{J}$ (since $0 \equiv 2 \pmod 2$), yet $\mathbf{K}$ is not an ESFR matrix
because $E_{0, 2} \neq \frac{c_2}{2}(\mathbf{D}^2)^T \mathbf{M} \mathbf{D}^2$ for all
$c_2 \in \mathbb{R}$. -/
theorem theorem4_parity_comm_counterexample_p2 :
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => if i.1 = 0 ∧ j.1 = 2 then 1 else 0
    IsUnit (legendreMassMatrix 2 + K).det ∧
      K * legendreDiffMatrix 2 = 0 ∧
      legendreParityMat 2 * K = K * legendreParityMat 2 ∧
      ∀ c_2 : ℝ,
        K ≠ (c_2 / 2) •
          ((legendreDiffMatrix 2 ^ 2)ᵀ * legendreMassMatrix 2 * legendreDiffMatrix 2 ^ 2) := by
  let K : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => if i.1 = 0 ∧ j.1 = 2 then 1 else 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htri : (legendreMassMatrix 2 + K).BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [K, legendreMassMatrix_apply]
    have hdet : (legendreMassMatrix 2 + K).det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_three]
      simp [K, legendreMassMatrix_apply]
      norm_num
    exact hdet.isUnit
  · rw [legendre_mul_diffMatrix_eq_zero_iff]
    intro i j hj
    fin_cases j <;> simp at hj ⊢
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, legendreParityMat_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  · intro c_2 heq
    rw [transpose_diffPow_p_mul_mass_mul_diffPow_p 2] at heq
    have h02 := congr_fun (congr_fun heq ⟨0, by omega⟩) ⟨2, by omega⟩
    simp at h02

/-! ## Section 3.4 Intersection Theorem: EESFR $\cap$ SSDG = ESFR -/

/-- Any general SSDG scheme expressible in FR form ($\mathbf{K}_{SSDG}\mathbf{D} = 0$) is a
classical ESFR scheme. -/
theorem ssdg_eq_esfr_of_mul_diffMatrix_eq_zero (p : ℕ) (c : Fin p → ℝ)
    (hKD : ssdgFilterMatrix p c * legendreDiffMatrix p = 0) :
    ∃ c_p : ℝ,
      ssdgFilterMatrix p c = (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) :=
  theorem4_symm_fdg_eq_esfr p hKD (ssdgFilterMatrix_isSymm p c)

/-- **Section 3.4 Intersection Theorem (`paper.tex` lines 465–481)**:
For $p \ge 2$ and any non-upwind, non-downwind numerical flux ($\alpha \notin \{0, 2\}$), if a
two-parameter EESFR scheme $\mathbf{Q}_{EESFR}(q_0, q_1)$ and a general SSDG scheme
$\mathbf{K}_{SSDG}(c)$ produce the same Bloch operator (with $\mathbf{M} + \mathbf{K}_{SSDG}$
and $\mathbf{M} + \mathbf{Q}_{EESFR}$ invertible), then both collapse to the exact same
classical ESFR scheme: $q_1 = 0$ and $q_0 = k_p^2 c_p$ for a common ESFR parameter $c_p$. -/
theorem eesfr_inter_ssdg_eq_esfr {p : ℕ} (hp : 2 ≤ p)
    {q₀ q₁ : ℝ} {c : Fin p → ℝ}
    (hMK : IsUnit (legendreMassMatrix p + ssdgFilterMatrix p c).det)
    (hMQ : IsUnit (legendreMassMatrix p + eesfrMatrix p q₀ q₁).det)
    {α : ℝ} (hα0 : α ≠ 0) (hα2 : α ≠ 2)
    (hEq : ∀ θ : ℝ,
      fdgBlochOp (legendrePolyBasis p) (ssdgFilterMatrix p c) α θ =
        frBlochOp (legendrePolyBasis p) (eesfrMatrix p q₀ q₁) α θ) :
    q₁ = 0 ∧
      ∃ c_p : ℝ,
        q₀ = (legendreLeadDerivConst p) ^ 2 * c_p ∧
        ssdgFilterMatrix p c = (c_p / 2) •
          ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) ∧
        eesfrMatrix p q₀ q₁ = (c_p / 2) •
          ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  obtain ⟨hKD, hr, _⟩ :=
    (fdg_eq_fr_blochOp_iff (legendrePolyBasis p) hMK hMQ hα0 hα2).mp hEq
  obtain ⟨c_p, hK_esfr⟩ := ssdg_eq_esfr_of_mul_diffMatrix_eq_zero p c hKD
  let K := ssdgFilterMatrix p c
  let Q := eesfrMatrix p q₀ q₁
  let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let ip1 : Fin (p + 1) := ⟨p - 1, by omega⟩
  let ip2 : Fin (p + 1) := ⟨p - 2, by omega⟩
  let w : Fin (p + 1) → ℝ := (legendreMassMatrix p + K)⁻¹.mulVec (legendreRightVec p)
  have hMKw : (legendreMassMatrix p + K).mulVec w = legendreRightVec p := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMK, Matrix.one_mulVec]
  have hMQw : (legendreMassMatrix p + Q).mulVec w = legendreRightVec p := by
    have hwQ : w = (legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p) := hr
    rw [hwQ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMQ, Matrix.one_mulVec]
  have hKw_diff : (K - Q).mulVec w = 0 := by
    have hdiff : (legendreMassMatrix p + K).mulVec w - (legendreMassMatrix p + Q).mulVec w = 0 := by
      rw [hMKw, hMQw, sub_self]
    rw [Matrix.add_mulVec, Matrix.add_mulVec] at hdiff
    have hsub : K.mulVec w - Q.mulVec w = 0 := by
      ext i
      have hi := congr_fun hdiff i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    rw [Matrix.sub_mulVec]
    exact hsub
  have hK_diag : K = Matrix.diagonal fun i : Fin (p + 1) =>
      if i.1 = p then (legendreLeadDerivConst p) ^ 2 * c_p else 0 := by
    rw [show K = ssdgFilterMatrix p c from rfl, hK_esfr,
      transpose_diffPow_p_mul_mass_mul_diffPow_p p]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hwp1 : w ip1 = (2 * (p : ℝ) - 1) / 2 := by
    have h1 := congr_fun hMKw ip1
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, legendreMassMatrix_apply, hK_diag,
      Matrix.diagonal_apply, legendreRightVec_apply] at h1
    rw [Finset.sum_eq_single ip1] at h1
    · have hne1p : ip1.1 ≠ p := by dsimp [ip1]; omega
      have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      simp only [ite_true, ip1, hne1p, ite_false, add_zero, hcast1] at h1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hpos1 : 2 * ((p : ℝ) - 1) + 1 ≠ 0 := by linarith
      have hw_mul : (2 / (2 * ((p : ℝ) - 1) + 1)) * w ⟨p - 1, by omega⟩ = 1 := h1
      have hw_val : w ⟨p - 1, by omega⟩ = (2 * ((p : ℝ) - 1) + 1) / 2 := by
        field_simp [hpos1] at hw_mul ⊢
        linarith
      dsimp [ip1]
      linarith
    · intro s _ hs1
      have hip1_s : ip1 ≠ s := fun h => hs1 h.symm
      simp [hip1_s]
    · intro hmem; exact absurd (Finset.mem_univ ip1) hmem
  have hwp_ne : w ip ≠ 0 := by
    have hp_eq := congr_fun hMKw ip
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, legendreMassMatrix_apply, hK_diag,
      Matrix.diagonal_apply, legendreRightVec_apply] at hp_eq
    rw [Finset.sum_eq_single ip] at hp_eq
    · simp only [ite_true, ip] at hp_eq
      intro h0
      rw [h0, mul_zero] at hp_eq
      norm_num at hp_eq
    · intro s _ hs0
      have hip_s : ip ≠ s := fun h => hs0 h.symm
      simp [hip_s]
    · intro hmem; exact absurd (Finset.mem_univ ip) hmem
  have hq1 : q₁ = 0 := by
    have hp2 : 2 ≤ p := hp
    have h1 := congr_fun hKw_diff ip1
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hK_diag, Matrix.diagonal_apply,
      Pi.zero_apply] at h1
    rw [Finset.sum_eq_single ip1] at h1
    · have hne1p : ip1.1 ≠ p := by dsimp [ip1]; omega
      have hQ11 : Q ip1 ip1 = q₁ := by
        dsimp [Q, ip1]
        rw [eesfrMatrix_apply]
        split_ifs with ha1 ha2 ha3
        · rcases ha1 with ⟨h1', _⟩ | ⟨h1', _⟩ <;> omega
        · rfl
        · exact absurd ⟨rfl, rfl⟩ ha2
        · exact absurd ⟨rfl, rfl⟩ ha2
      simp only [ite_true, hne1p, ite_false, hQ11] at h1
      have hwp1_ne : w ip1 ≠ 0 := by
        rw [hwp1]
        have hp2' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      have hmul0 : q₁ * w ip1 = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_right hwp1_ne
    · intro s _ hs1
      have hip1_s : ip1 ≠ s := fun h => hs1 h.symm
      have hsne : s.1 ≠ p - 1 := fun h => hs1 (Fin.ext (by dsimp [ip1]; exact h))
      have hQ1s : Q ip1 s = 0 := by
        dsimp [Q, ip1]
        rw [eesfrMatrix_apply]
        split_ifs with ha1 ha2 ha3
        · rcases ha1 with ⟨h1', _⟩ | ⟨h1', _⟩ <;> (dsimp at h1'; omega)
        · exact absurd ha2.2 hsne
        · have h1p : p - 1 = p := ha3.1
          omega
        · rfl
      simp only [hip1_s, ite_false, zero_sub, hQ1s, neg_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ ip1) hmem
  have hq0 : q₀ = (legendreLeadDerivConst p) ^ 2 * c_p := by
    have hp2 : 2 ≤ p := hp
    have hp_eq := congr_fun hKw_diff ip
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hK_diag, Matrix.diagonal_apply,
      Pi.zero_apply] at hp_eq
    rw [Finset.sum_eq_single ip] at hp_eq
    · have hQpp : Q ip ip = q₀ := by
        dsimp [Q, ip]
        rw [eesfrMatrix_apply]
        split_ifs with ha1 ha2 ha3
        · rcases ha1 with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> omega
        · have : p = p - 1 := ha2.1
          omega
        · rfl
        · exact absurd ⟨rfl, rfl⟩ ha3
      simp only [ite_true, ip, hQpp] at hp_eq
      have hsub0 := (mul_eq_zero.mp hp_eq).resolve_right hwp_ne
      linarith
    · intro s _ hs0
      have hip_s : ip ≠ s := fun h => hs0 h.symm
      have hsne : s.1 ≠ p := fun h => hs0 (Fin.ext (by dsimp [ip]; exact h))
      have hQps : Q ip s = 0 := by
        dsimp [Q, ip]
        rw [eesfrMatrix_apply]
        split_ifs with ha1 ha2 ha3
        · simp [hq1]
        · omega
        · exact absurd ha3.2 hsne
        · rfl
      simp only [hip_s, ite_false, zero_sub, hQps, neg_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ ip) hmem
  refine ⟨hq1, c_p, hq0, hK_esfr, ?_⟩
  rw [hq0, hq1, eesfrMatrix_q1_zero hp]

end Papers.arxiv_2510_15043
