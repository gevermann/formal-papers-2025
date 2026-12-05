module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaokai Chang, Junfeng Yang, Jianchao Bai,
   Jianxiong Cao, "A primal-dual splitting algorithm with convex combination and larger step
   sizes for composite monotone inclusion problems", arXiv:2510.00437,
   https://arxiv.org/abs/2510.00437. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00437.ErgodicKM

/-!
# Section 3.2 Remarks 3.2(i) and 3.3: Tightness and Special Cases of $P$

Formalizes Remark 3.2(i) (`rem-tight`) and Remark 3.3 (`rem-P`) of Chang–Yang–Bai–Cao
(`arXiv:2510.00437`):
- **Remark 3.2(i)**: necessity and sufficiency of $P \prec \Phi_K$ for $Q \succ 0$ when $P \succ 0$,
  together with $Q \succeq \kappa M$ ($\kappa > 0$),
- **Remark 3.3(i)**: parameter-set bounds on $\Theta$ and explicit $2 \times 2$ block formula for
  $Q = M^*(\Phi_K - P)M$ when
  $P = \mathrm{Diag}(\theta I_{\mathcal{H}}, \eta\gamma I_{\mathcal{G}})$,
- **Remark 3.3(ii)**: $Q \succeq M$ and $M$-firm nonexpansiveness of $T_P$ when
  $0 \prec P \preceq \frac{1}{2}\Phi_K$,
- **Remark 3.3(iii)**: $P$-averagedness of $T_P$ (Definition 2.1) when $\Phi_K \succeq I$,
  equivalently $\gamma^2 \|K\|^2 \le 2\gamma - 1$, satisfiable iff $\|K\| \le 1$.
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

/-! ### Remark 3.2(i): Tightness Equivalence ($Q \succ 0 \iff P \prec \Phi_K$) -/

section RemarkTightness

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Remark 3.2(i) (necessity): given $P \succ 0$, if $Q = M^*(\Phi_K - P)M \succ 0$ (where
$M = P^{-1}$), then $\Phi_K - P = P^* Q P \succ 0$. -/
theorem exists_isMetricOperator_phiK_sub_of_qOp (K : H →L[ℝ] G) (γ : ℝ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP lQ uQ : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP)
    (hQ : MonotoneOperator.IsMetricOperator (qOp K γ P (MonotoneOperator.metricInv hP)) lQ uQ) :
    ∃ lD uD : ℝ, MonotoneOperator.IsMetricOperator (phiK K γ - P) lD uD := by
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMadj : (MonotoneOperator.metricInv hP).adjoint = MonotoneOperator.metricInv hP :=
    adjoint_eq_self_of_isSymmetric hM.isSymmetric
  have hPadj : P.adjoint = P := adjoint_eq_self_of_isSymmetric hP.isSymmetric
  have hconj : P.adjoint.comp ((qOp K γ P (MonotoneOperator.metricInv hP)).comp P) =
      phiK K γ - P := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, qOp_apply, hPadj, hMadj,
      MonotoneOperator.metricInv_apply_metric, MonotoneOperator.apply_metricInv]
  rw [← hconj]
  exact exists_isMetricOperator_conj hP hQ

/-- Remark 3.2(i) (`rem-tight`): given $P \succ 0$, $P \prec \Phi_K$ is both sufficient and
necessary for $Q = M^*(\Phi_K - P)M \succ 0$. -/
theorem exists_isMetricOperator_qOp_iff (K : H →L[ℝ] G) (γ : ℝ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP) :
    (∃ lQ uQ : ℝ,
      MonotoneOperator.IsMetricOperator (qOp K γ P (MonotoneOperator.metricInv hP)) lQ uQ) ↔
      (∃ lD uD : ℝ, MonotoneOperator.IsMetricOperator (phiK K γ - P) lD uD) := by
  constructor
  · rintro ⟨lQ, uQ, hQ⟩
    exact exists_isMetricOperator_phiK_sub_of_qOp K γ hP hQ
  · rintro ⟨lD, uD, hD⟩
    obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
    rw [qOp_def]
    exact exists_isMetricOperator_conj hM hD

/-- Positive scalar comparison $Q \succeq \kappa M$ ($\kappa > 0$) whenever
$0 \prec P \prec \Phi_K$. -/
theorem exists_kappa_quadForm_metricInv_le_qOp (K : H →L[ℝ] G) (γ : ℝ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP lD uD : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP)
    (hDiff : MonotoneOperator.IsMetricOperator (phiK K γ - P) lD uD) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ w : WithLp 2 (H × G),
        κ * quadForm (MonotoneOperator.metricInv hP) w ≤
          quadForm (qOp K γ P (MonotoneOperator.metricInv hP)) w := by
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  obtain ⟨lQ, uQ, hQ⟩ :=
    (exists_isMetricOperator_qOp_iff K γ hP).mpr ⟨lD, uD, hDiff⟩
  by_cases hnt : Nontrivial (WithLp 2 (H × G))
  · have : Nontrivial (WithLp 2 (H × G)) := hnt
    have huM : 0 < uM := hM.pos_upper
    refine ⟨lQ / uM, div_pos hQ.pos_lower huM, fun w ↦ ?_⟩
    have h1 := hQ.lower_le w
    have h2 := hM.le_upper w
    rw [← quadForm_apply] at h1 h2
    calc (lQ / uM) * quadForm (MonotoneOperator.metricInv hP) w
        ≤ (lQ / uM) * (uM * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (div_pos hQ.pos_lower huM).le
      _ = lQ * ‖w‖ ^ 2 := by field_simp [huM.ne']
      _ ≤ quadForm (qOp K γ P (MonotoneOperator.metricInv hP)) w := h1
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton (WithLp 2 (H × G)) := hnt
    refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
    rw [Subsingleton.eq_zero w, quadForm_zero, quadForm_zero, mul_zero]

end RemarkTightness

/-! ### Remark 3.3 (`rem-P`): Special Cases of $P$ -/

section RemarkP

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Remark 3.3(i): for $(\theta, \eta, \tau\sigma) \in \Theta$, $P = \mathrm{Diag}(\theta I,
\eta\gamma I)$ satisfies $0 \prec P \prec \Phi_K$ and $Q \succ 0$. -/
theorem diagP_bounds_of_mem_paramSet (K : H →L[ℝ] G) {θ η τ σ : ℝ}
    (hparam : (θ, η, τ * σ) ∈ paramSet K) :
    ∃ (lP uP lD uD : ℝ),
      MonotoneOperator.IsMetricOperator (diagP (H := H) (G := G) θ η (τ * σ)) lP uP ∧
      MonotoneOperator.IsMetricOperator (phiK K (τ * σ) - diagP θ η (τ * σ)) lD uD := by
  obtain ⟨⟨hθ0, _⟩, ⟨hη0, _⟩, hγ, _⟩ := mem_paramSet_iff.mp hparam
  obtain ⟨lD, uD, hD⟩ := exists_isMetricOperator_phiK_sub_diagP hparam
  exact ⟨_, _, lD, uD, isMetricOperator_diagP hθ0 hη0 hγ, hD⟩

/-- Remark 3.3(i): explicit $2 \times 2$ block matrix representation of $Q = M^*(\Phi_K - P)M$ for
$P = \mathrm{Diag}(\theta I_{\mathcal{H}}, \eta\gamma I_{\mathcal{G}})$:
$Q = \begin{pmatrix} \frac{2-\theta}{\theta^2} I & \frac{1}{\theta\eta} K^* \\
\frac{1}{\theta\eta} K & \frac{2-\eta}{\eta^2 \gamma} I \end{pmatrix}$. -/
theorem qOp_diagP_eq (K : H →L[ℝ] G) {θ η γ lP uP : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hγ : 0 < γ)
    (hP : MonotoneOperator.IsMetricOperator (diagP (H := H) (G := G) θ η γ) lP uP) :
    qOp K γ (diagP θ η γ) (MonotoneOperator.metricInv hP) =
      ContinuousLinearMap.blockOp
        (((2 - θ) / θ ^ 2) • ContinuousLinearMap.id ℝ H)
        ((θ * η)⁻¹ • K.adjoint)
        ((θ * η)⁻¹ • K)
        (((2 - η) / (η ^ 2 * γ)) • ContinuousLinearMap.id ℝ G) := by
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMadj : (MonotoneOperator.metricInv hP).adjoint = MonotoneOperator.metricInv hP :=
    adjoint_eq_self_of_isSymmetric hM.isSymmetric
  have hMinv : ∀ w : WithLp 2 (H × G),
      MonotoneOperator.metricInv hP w =
        WithLp.toLp 2 (θ⁻¹ • w.ofLp.1, (η * γ)⁻¹ • w.ofLp.2) := by
    intro w
    set u : WithLp 2 (H × G) := WithLp.toLp 2 (θ⁻¹ • w.ofLp.1, (η * γ)⁻¹ • w.ofLp.2)
    have hPu : diagP θ η γ u = w := by
      apply WithLp.ofLp_injective
      rw [diagP_apply]
      ext
      · exact smul_inv_smul₀ hθ.ne' w.ofLp.1
      · exact smul_inv_smul₀ (mul_pos hη hγ).ne' w.ofLp.2
    rw [← hPu, MonotoneOperator.metricInv_apply_metric]
  ext z : 1
  apply WithLp.ofLp_injective
  rw [qOp_apply, hMadj, ContinuousLinearMap.blockOp_apply, sub_apply]
  set u := MonotoneOperator.metricInv hP z
  have hu1 : u.ofLp.1 = θ⁻¹ • z.ofLp.1 := by simp [u, hMinv]
  have hu2 : u.ofLp.2 = (η * γ)⁻¹ • z.ofLp.2 := by simp [u, hMinv]
  have hD : phiK K γ u - diagP θ η γ u =
      WithLp.toLp 2
        ((2 - θ) • u.ofLp.1 + γ • K.adjoint u.ofLp.2,
         γ • K u.ofLp.1 + ((2 - η) * γ) • u.ofLp.2) := by
    apply WithLp.ofLp_injective
    rw [phiK_apply, diagP_apply]
    ext
    · change ((2 : ℝ) • u.ofLp.1 + γ • K.adjoint u.ofLp.2) - θ • u.ofLp.1 = _
      rw [sub_smul]
      exact add_sub_right_comm _ _ _
    · change (γ • K u.ofLp.1 + (2 * γ) • u.ofLp.2) - (η * γ) • u.ofLp.2 = _
      have hsub : (2 * γ) • u.ofLp.2 - (η * γ) • u.ofLp.2 = ((2 - η) * γ) • u.ofLp.2 := by
        rw [← sub_smul]; ring_nf
      calc (γ • K u.ofLp.1 + (2 * γ) • u.ofLp.2) - (η * γ) • u.ofLp.2
          = γ • K u.ofLp.1 + ((2 * γ) • u.ofLp.2 - (η * γ) • u.ofLp.2) := by abel
        _ = γ • K u.ofLp.1 + ((2 - η) * γ) • u.ofLp.2 := by rw [hsub]
  rw [hD, hMinv]
  ext
  · change θ⁻¹ • ((2 - θ) • u.ofLp.1 + γ • K.adjoint u.ofLp.2) =
      ((2 - θ) / θ ^ 2) • z.ofLp.1 + (θ * η)⁻¹ • K.adjoint z.ofLp.2
    rw [hu1, hu2, smul_add, map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have hc1 : θ⁻¹ * (2 - θ) * θ⁻¹ = (2 - θ) / θ ^ 2 := by field_simp [hθ.ne']
    have hc2 : θ⁻¹ * γ * (η * γ)⁻¹ = (θ * η)⁻¹ := by field_simp [hθ.ne', hη.ne', hγ.ne']
    rw [hc1, hc2]
  · change (η * γ)⁻¹ • (γ • K u.ofLp.1 + ((2 - η) * γ) • u.ofLp.2) =
      (θ * η)⁻¹ • K z.ofLp.1 + ((2 - η) / (η ^ 2 * γ)) • z.ofLp.2
    rw [hu1, hu2, smul_add, map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have hc1 : (η * γ)⁻¹ * γ * θ⁻¹ = (θ * η)⁻¹ := by field_simp [hθ.ne', hη.ne', hγ.ne']
    have hc2 : (η * γ)⁻¹ * ((2 - η) * γ) * (η * γ)⁻¹ = (2 - η) / (η ^ 2 * γ) := by
      field_simp [hη.ne', hγ.ne']
    rw [hc1, hc2]

/-- Remark 3.3(ii): if $0 \prec P \preceq \frac{1}{2}\Phi_K$, then $Q \succeq M$ and $T_P$ is
firmly nonexpansive in the $M$-norm. -/
theorem pdsaOp_firmly_nonexpansive_of_le_half_phiK {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP)
    (hhalf : ∀ w : WithLp 2 (H × G), 0 ≤ quadForm (phiK K (τ * σ) - (2 : ℝ) • P) w) :
    let M := MonotoneOperator.metricInv hP
    (∀ w : WithLp 2 (H × G), quadForm M w ≤ quadForm (qOp K (τ * σ) P M) w) ∧
      (∀ z zBar : WithLp 2 (H × G),
        MonotoneOperator.metricNorm M (pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar) ^ 2 ≤
          MonotoneOperator.metricNorm M (z - zBar) ^ 2 -
            MonotoneOperator.metricNorm M
              ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)) ^ 2) ∧
      MonotoneOperator.IsMetricFirmlyNonexpansive M (pdsaOp A B K τ σ P) := by
  intro M
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMsymm : ∀ p q : WithLp 2 (H × G), ⟪M p, q⟫_ℝ = ⟪p, M q⟫_ℝ := fun p q ↦ hM.inner_symm p q
  have hMadj : M.adjoint = M := adjoint_eq_self_of_isSymmetric hM.isSymmetric
  have hQ_ge_M : ∀ w : WithLp 2 (H × G), quadForm M w ≤ quadForm (qOp K (τ * σ) P M) w := by
    intro w
    have h1 := hhalf (M w)
    have hPM : ⟪M w, P (M w)⟫_ℝ = ⟪w, M w⟫_ℝ := by
      rw [MonotoneOperator.apply_metricInv hP, real_inner_comm]
    have hdiff : quadForm (qOp K (τ * σ) P M) w - quadForm M w =
        quadForm (phiK K (τ * σ) - (2 : ℝ) • P) (M w) := by
      simp only [quadForm_apply, qOp_apply, hMadj, sub_apply, smul_apply, inner_sub_right,
        real_inner_smul_right]
      rw [← hMsymm w, ← hMsymm w, inner_sub_right, hPM, real_inner_comm (M w) w]
      ring
    linarith
  have hfn : ∀ z zBar : WithLp 2 (H × G),
      MonotoneOperator.metricNorm M (pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar) ^ 2 ≤
        MonotoneOperator.metricNorm M (z - zBar) ^ 2 -
          MonotoneOperator.metricNorm M
            ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)) ^ 2 := by
    intro z zBar
    rw [← quadForm_eq_metricNorm_sq hM, ← quadForm_eq_metricNorm_sq hM,
      ← quadForm_eq_metricNorm_sq hM]
    have hstep := pdsaOp_quadForm_le_of_monotone hA hB K hτ hσ hP z zBar
    have hge := hQ_ge_M ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar))
    linarith
  refine ⟨hQ_ge_M, hfn, ?_⟩
  rw [MonotoneOperator.isMetricFirmlyNonexpansive_iff]
  intro z zBar
  have h1 := hfn z zBar
  rw [← quadForm_eq_metricNorm_sq hM, ← quadForm_eq_metricNorm_sq hM,
    ← quadForm_eq_metricNorm_sq hM] at h1
  set a := pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar
  set b := z - zBar
  have hsub : (z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar) = b - a := by
    dsimp only [a, b]; abel
  rw [hsub] at h1
  have hexp : quadForm M (b - a) = quadForm M b - 2 * ⟪a, M b⟫_ℝ + quadForm M a := by
    simp only [quadForm_apply, map_sub, inner_sub_left, inner_sub_right]
    have hcomm : ⟪b, M a⟫_ℝ = ⟪a, M b⟫_ℝ := hM.inner_comm a b
    rw [hcomm]
    ring
  simp only [quadForm_apply] at h1 hexp
  rw [MonotoneOperator.metricNorm_sq hM]
  change ⟪a, M a⟫_ℝ ≤ ⟪a, M b⟫_ℝ
  linarith

/-- Remark 3.3(iii): if $\Phi_K \succeq I$, then $T_P$ is $P$-averaged (in the sense of
Definition 2.1). -/
theorem isExtendedAveraged_pdsaOp_of_id_le_phiK {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP)
    (hPhi : ∀ w : WithLp 2 (H × G),
      0 ≤ quadForm (phiK K (τ * σ) - ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) w) :
    IsExtendedAveraged Set.univ P (pdsaOp A B K τ σ P) := by
  rw [isExtendedAveraged_iff_quadForm_le hP]
  set M := MonotoneOperator.metricInv hP
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMsymm : ∀ p q : WithLp 2 (H × G), ⟪M p, q⟫_ℝ = ⟪p, M q⟫_ℝ := fun p q ↦ hM.inner_symm p q
  have hMadj : M.adjoint = M := adjoint_eq_self_of_isSymmetric hM.isSymmetric
  intro z _ zBar _
  have hstep := pdsaOp_quadForm_le_of_monotone hA hB K hτ hσ hP z zBar
  have hge : quadForm (M.comp ((ContinuousLinearMap.id ℝ (WithLp 2 (H × G)) - P).comp M))
      ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)) ≤
      quadForm (qOp K (τ * σ) P M)
        ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)) := by
    set d := (z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)
    have hdiff := hPhi (M d)
    simp only [quadForm_apply, qOp_apply, hMadj, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.id_apply, inner_sub_right] at hdiff ⊢
    rw [← hMsymm d, ← hMsymm d, inner_sub_right, inner_sub_right]
    linarith
  linarith

/-- Remark 3.3(iii): on nontrivial Hilbert spaces with $\gamma > 0$, $\Phi_K \succeq I$ holds
iff $\gamma^2 \|K\|^2 \le 2\gamma - 1$. -/
theorem id_le_phiK_iff [Nontrivial G] (K : H →L[ℝ] G) {γ : ℝ} (hγ : 0 < γ) :
    (∀ z : WithLp 2 (H × G),
      0 ≤ quadForm (phiK K γ - ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) z) ↔
      γ ^ 2 * ‖K‖ ^ 2 ≤ 2 * γ - 1 := by
  have hquad : ∀ z : WithLp 2 (H × G),
      quadForm (phiK K γ - ContinuousLinearMap.id ℝ (WithLp 2 (H × G))) z =
        ‖z.ofLp.1‖ ^ 2 + 2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ + (2 * γ - 1) * ‖z.ofLp.2‖ ^ 2 := by
    intro z
    rw [quadForm_sub, quadForm_phiK, quadForm_id, WithLp.prod_norm_sq_eq_of_L2]
    change 2 * ‖z.ofLp.1‖ ^ 2 + 2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ + 2 * γ * ‖z.ofLp.2‖ ^ 2 -
      (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2) = _
    ring
  constructor
  · intro h
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : G)
    have h2g : 0 ≤ 2 * γ - 1 := by
      have h0 := h (WithLp.toLp 2 (0, u₀))
      rw [hquad] at h0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, map_zero, inner_zero_right, mul_zero, zero_add] at h0
      exact nonneg_of_mul_nonneg_left h0 (sq_pos_of_pos (norm_pos_iff.mpr hu₀))
    have hle_K : ∀ v : H, γ * ‖K v‖ ≤ Real.sqrt (2 * γ - 1) * ‖v‖ := by
      intro v
      by_cases hKv : K v = 0
      · simp [hKv, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)]
      · have hsq : γ ^ 2 * ‖K v‖ ^ 2 ≤ (2 * γ - 1) * ‖v‖ ^ 2 := by
          by_cases h2g_eq : 2 * γ - 1 = 0
          · exfalso
            set t : ℝ := (‖v‖ ^ 2 + 1) / (2 * γ * ‖K v‖ ^ 2)
            have h0 := h (WithLp.toLp 2 (v, (-t) • K v))
            rw [hquad, h2g_eq] at h0
            simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, zero_mul, add_zero] at h0
            have hden : 2 * γ * ‖K v‖ ^ 2 ≠ 0 :=
              mul_ne_zero (mul_ne_zero two_ne_zero hγ.ne')
                (sq_pos_of_pos (norm_pos_iff.mpr hKv)).ne'
            have hsimp : 2 * γ * (-t * ‖K v‖ ^ 2) = -(‖v‖ ^ 2 + 1) := by
              dsimp only [t]; field_simp [hden]
            linarith
          · have h2g_pos : 0 < 2 * γ - 1 := lt_of_le_of_ne h2g (Ne.symm h2g_eq)
            set t : ℝ := -γ / (2 * γ - 1)
            have h0 := h (WithLp.toLp 2 (v, t • K v))
            rw [hquad] at h0
            simp only [real_inner_smul_left, real_inner_self_eq_norm_sq,
              norm_smul, Real.norm_eq_abs] at h0
            have habs : |t| ^ 2 = t ^ 2 := sq_abs t
            rw [mul_pow, habs] at h0
            have hmul2 := mul_nonneg h0 h2g_pos.le
            have hsimp : (‖v‖ ^ 2 + 2 * γ * (t * ‖K v‖ ^ 2) +
                (2 * γ - 1) * (t ^ 2 * ‖K v‖ ^ 2)) * (2 * γ - 1) =
                (2 * γ - 1) * ‖v‖ ^ 2 - γ ^ 2 * ‖K v‖ ^ 2 := by
              dsimp only [t]; field_simp [h2g_pos.ne']; ring
            linarith
        have hsq' : (γ * ‖K v‖) ^ 2 ≤ (Real.sqrt (2 * γ - 1) * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt h2g]; exact hsq
        nlinarith [mul_nonneg hγ.le (norm_nonneg (K v)),
          mul_nonneg (Real.sqrt_nonneg (2 * γ - 1)) (norm_nonneg v)]
    have hK_le : ‖K‖ ≤ Real.sqrt (2 * γ - 1) / γ := by
      refine ContinuousLinearMap.opNorm_le_bound K
        (div_nonneg (Real.sqrt_nonneg _) hγ.le) fun v ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
      linarith [hle_K v]
    have hmul : γ * ‖K‖ ≤ Real.sqrt (2 * γ - 1) := by
      rwa [le_div_iff₀ hγ, mul_comm] at hK_le
    have hsq := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg K)) hmul 2
    rwa [mul_pow, Real.sq_sqrt h2g] at hsq
  · intro hcond z
    rw [hquad]
    have h2g : 0 ≤ 2 * γ - 1 := by nlinarith [sq_nonneg γ, sq_nonneg ‖K‖]
    have hcs : |⟪z.ofLp.2, K z.ofLp.1⟫_ℝ| ≤ ‖z.ofLp.2‖ * (‖K‖ * ‖z.ofLp.1‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
    have hcross : -2 * γ * (‖z.ofLp.2‖ * (‖K‖ * ‖z.ofLp.1‖)) ≤
        2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ := by
      have h1 := neg_abs_le ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ
      nlinarith
    have hrt : γ * ‖K‖ ≤ Real.sqrt (2 * γ - 1) := by
      calc γ * ‖K‖ = Real.sqrt ((γ * ‖K‖) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg hγ.le (norm_nonneg K))).symm
        _ ≤ Real.sqrt (2 * γ - 1) := Real.sqrt_le_sqrt (by rwa [mul_pow])
    have hamgm : 2 * ‖z.ofLp.1‖ * (Real.sqrt (2 * γ - 1) * ‖z.ofLp.2‖) ≤
        ‖z.ofLp.1‖ ^ 2 + (2 * γ - 1) * ‖z.ofLp.2‖ ^ 2 := by
      have hsq : (Real.sqrt (2 * γ - 1) * ‖z.ofLp.2‖) ^ 2 = (2 * γ - 1) * ‖z.ofLp.2‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h2g]
      nlinarith [sq_nonneg (‖z.ofLp.1‖ - Real.sqrt (2 * γ - 1) * ‖z.ofLp.2‖)]
    have h1 : 2 * (γ * ‖K‖) * (‖z.ofLp.1‖ * ‖z.ofLp.2‖) ≤
        2 * Real.sqrt (2 * γ - 1) * (‖z.ofLp.1‖ * ‖z.ofLp.2‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (by norm_num))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h2 : 2 * γ * (‖z.ofLp.2‖ * (‖K‖ * ‖z.ofLp.1‖)) =
        2 * (γ * ‖K‖) * (‖z.ofLp.1‖ * ‖z.ofLp.2‖) := by ring
    have h3 : 2 * Real.sqrt (2 * γ - 1) * (‖z.ofLp.1‖ * ‖z.ofLp.2‖) =
        2 * ‖z.ofLp.1‖ * (Real.sqrt (2 * γ - 1) * ‖z.ofLp.2‖) := by ring
    linarith

omit [CompleteSpace H] [CompleteSpace G] in
/-- Remark 3.3(iii): there exists $\gamma > 0$ with $\gamma^2 \|K\|^2 \le 2\gamma - 1$ iff
$\|K\| \le 1$. -/
theorem exists_pos_sq_mul_opNorm_le_iff (K : H →L[ℝ] G) :
    (∃ γ : ℝ, 0 < γ ∧ γ ^ 2 * ‖K‖ ^ 2 ≤ 2 * γ - 1) ↔ ‖K‖ ≤ 1 := by
  constructor
  · rintro ⟨γ, hγ, hle⟩
    have hsq : ‖K‖ ^ 2 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hgt2 : γ ^ 2 < γ ^ 2 * ‖K‖ ^ 2 := by nlinarith [sq_pos_of_pos hγ]
      nlinarith [sq_nonneg (γ - 1)]
    nlinarith [norm_nonneg K]
  · intro hK
    refine ⟨1, zero_lt_one, ?_⟩
    have hsq : ‖K‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg K]
    linarith

end RemarkP

end Papers.arxiv_2510_00437
