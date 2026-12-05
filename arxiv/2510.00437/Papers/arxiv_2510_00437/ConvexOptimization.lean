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

public import Papers.arxiv_2510_00437.AlgorithmProperties
public import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# Section 4.3 and Appendix A: Composite Convex Optimization and Ergodic Convergence Rate

Formalizes Section 4.3 and Appendix A of Chang–Yang–Bai–Cao (`arXiv:2510.00437`):
- Proximal operator variational inequality characterization (Equation `property-p`),
- Equivalence between the primal-dual optimality set $\widetilde{\Omega}$ and Lagrangian saddle
  points, and existence of saddle points via Fenchel–Rockafellar qualification,
- Lemma 4.2 (`lem-opt`, Appendix A): one-step gap descent inequality for Algorithm 3.1 applied to
  $A = \partial g$ and $B = \partial f$,
- Theorem 4.3 (`thm22`): $\mathcal{O}(1/N)$ ergodic convergence rate for both the objective gap
  and the linear constraint violation.

All proofs use standard Lean axioms only.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

/-! ### Proximal Operator Characterization (Equation `property-p`) -/

section ProximalCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Variational inequality characterization of the proximal operator (Equation `property-p`):
for a proper, convex-epigraph, lower-semicontinuous $h : \mathcal{H} \to \overline{\mathbb{R}}$
and $\tau > 0$, $z = \mathrm{prox}_{\tau h}(x)$ holds iff $h(z)$ is finite and
$h(z) + \tau^{-1} \langle x - z, y - z \rangle \le h(y)$ for all $y \in \mathcal{H}$. -/
theorem proximalOp_eq_iff_subdifferential_ineq {h : H → EReal}
    (hh : VariationalAnalysis.IsProperPotential h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hlsc : LowerSemicontinuous h)
    {τ : ℝ} (hτ : 0 < τ) (x z : H) :
    z = VariationalAnalysis.proximalOp h ⟨τ, hτ.le⟩ x ↔
      h z ≠ ⊥ ∧ h z ≠ ⊤ ∧
        ∀ y : H, h z + ((τ⁻¹ * ⟪x - z, y - z⟫_ℝ : ℝ) : EReal) ≤ h y := by
  rw [← MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hh hconv hlsc hτ x,
    (MonotoneOperator.isMaximalMonotone_subdifferential hh hconv hlsc).eq_resolvent_iff_mem hτ,
    TauCeti.mem_subdifferential_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  have hinner : innerₗ H (y - z) (τ⁻¹ • (x - z)) = τ⁻¹ * ⟪x - z, y - z⟫_ℝ := by
    change ⟪y - z, τ⁻¹ • (x - z)⟫_ℝ = τ⁻¹ * ⟪x - z, y - z⟫_ℝ
    rw [real_inner_smul_right, real_inner_comm]
  rw [hinner]

/-- Real-valued form of the proximal variational inequality (Equation `property-p`):
if $z = \mathrm{prox}_{\tau h}(x)$, then $h(z)$ is finite and
$\langle x - z, y - z \rangle \le \tau (h(y) - h(z))$ for every $y$ with $h(y) \ne \top$. -/
theorem proximalOp_ineq_toReal {h : H → EReal}
    (hh : VariationalAnalysis.IsProperPotential h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hlsc : LowerSemicontinuous h)
    {τ : ℝ} (hτ : 0 < τ) {x z : H}
    (hz : z = VariationalAnalysis.proximalOp h ⟨τ, hτ.le⟩ x) :
    h z ≠ ⊥ ∧ h z ≠ ⊤ ∧
      ∀ y : H, h y ≠ ⊤ → ⟪x - z, y - z⟫_ℝ ≤ τ * ((h y).toReal - (h z).toReal) := by
  have hsub : τ⁻¹ • (x - z) ∈ TauCeti.subdifferential (innerₗ H) h z := by
    have hmax := MonotoneOperator.isMaximalMonotone_subdifferential hh hconv hlsc
    rw [← hmax.eq_resolvent_iff_mem hτ,
      MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hh hconv hlsc hτ x]
    exact hz
  refine ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hsub,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub, fun y hy ↦ ?_⟩
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hy
  have hinner : innerₗ H (y - z) (τ⁻¹ • (x - z)) = τ⁻¹ * ⟪x - z, y - z⟫_ℝ := by
    change ⟪y - z, τ⁻¹ • (x - z)⟫_ℝ = τ⁻¹ * ⟪x - z, y - z⟫_ℝ
    rw [real_inner_smul_right, real_inner_comm]
  rw [hinner] at hineq
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hineq (h z).toReal) hτ.le
  have hcancel : τ * ((h z).toReal + τ⁻¹ * ⟪x - z, y - z⟫_ℝ - (h z).toReal) =
      ⟪x - z, y - z⟫_ℝ := by
    have : (h z).toReal + τ⁻¹ * ⟪x - z, y - z⟫_ℝ - (h z).toReal = τ⁻¹ * ⟪x - z, y - z⟫_ℝ := by
      ring
    rw [this, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  rwa [hcancel] at hmul

end ProximalCharacterization

/-! ### Saddle-Point Equivalence and Existence (Section 4.3) -/

section SaddlePoints

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Characterization of Lagrangian saddle points (Equation `def:Omega`): assuming $g$ and $f$ never
take the value $\bot$, a triple $(x^\star, w^\star, y^\star)$ belongs to $\widetilde{\Omega}$ iff
it is a saddle point of $\mathcal{L}(x, w, y) = g(x) + f(w) + \langle y, K x - w \rangle$. -/
theorem mem_saddleSet_iff_isLagrangianSaddle (K : H →L[ℝ] G) {g : H → EReal} {f : G → EReal}
    (hg_bot : ∀ x, g x ≠ ⊥) (hf_bot : ∀ w, f w ≠ ⊥) {xStar : H} {wStar yStar : G} :
    (xStar, wStar, yStar) ∈ saddleSet K g f ↔ IsLagrangianSaddle K g f xStar wStar yStar := by
  rw [mem_saddleSet_iff, isLagrangianSaddle_iff]
  constructor
  · rintro ⟨hg_sub, hf_sub, hKw⟩
    have hg_nb : g xStar ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hg_sub
    have hg_nt : g xStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hg_sub
    have hf_nb : f wStar ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ G) hf_sub
    have hf_nt : f wStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ G) hf_sub
    refine ⟨hg_nb, hg_nt, hf_nb, hf_nt, fun x w y ↦ ⟨?_, ?_⟩⟩
    · simp only [compLagrangian_apply, hKw, sub_self, inner_zero_right]
      exact le_rfl
    · simp only [compLagrangian_apply, hKw, sub_self, inner_zero_right]
      by_cases hgx : g x = ⊤
      · have hsum : g x + f w = ⊤ := by rw [hgx]; exact EReal.top_add_of_ne_bot (hf_bot w)
        rw [hsum, EReal.top_add_coe]
        exact le_top
      · by_cases hfw : f w = ⊤
        · have hsum : g x + f w = ⊤ := by rw [hfw]; exact EReal.add_top_of_ne_bot (hg_bot x)
          rw [hsum, EReal.top_add_coe]
          exact le_top
        · have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hg_sub hgx
          have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hf_sub hfw
          have h1' : innerₗ H (x - xStar) (-K.adjoint yStar) = -⟪yStar, K x - K xStar⟫_ℝ := by
            change ⟪x - xStar, -K.adjoint yStar⟫_ℝ = -⟪yStar, K x - K xStar⟫_ℝ
            rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub, real_inner_comm]
          have h2' : innerₗ G (w - wStar) yStar = ⟪yStar, w - wStar⟫_ℝ := by
            change ⟪w - wStar, yStar⟫_ℝ = ⟪yStar, w - wStar⟫_ℝ
            exact real_inner_comm _ _
          rw [h1'] at h1
          rw [h2'] at h2
          have hinner_diff : ⟪yStar, K x - w⟫_ℝ =
              ⟪yStar, K x - K xStar⟫_ℝ - ⟪yStar, w - wStar⟫_ℝ := by
            rw [← inner_sub_right, hKw]
            congr 1
            abel
          have hreal : (g xStar).toReal + (f wStar).toReal + 0 ≤
              (g x).toReal + (f w).toReal + ⟪yStar, K x - w⟫_ℝ := by
            linarith
          rw [← EReal.coe_toReal hg_nt hg_nb, ← EReal.coe_toReal hf_nt hf_nb,
            ← EReal.coe_toReal hgx (hg_bot x), ← EReal.coe_toReal hfw (hf_bot w),
            ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
          exact EReal.coe_le_coe_iff.mpr hreal
  · rintro ⟨hg_nb, hg_nt, hf_nb, hf_nt, hsad⟩
    have hKw : K xStar = wStar := by
      have hle_inner : ∀ y : G, ⟪y, K xStar - wStar⟫_ℝ ≤ ⟪yStar, K xStar - wStar⟫_ℝ := by
        intro y
        have h1 := (hsad xStar wStar y).1
        simp only [compLagrangian_apply] at h1
        rw [← EReal.coe_toReal hg_nt hg_nb, ← EReal.coe_toReal hf_nt hf_nb,
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        linarith
      have hspec := hle_inner (yStar + (K xStar - wStar))
      rw [inner_add_left, real_inner_self_eq_norm_sq] at hspec
      have hnorm : ‖K xStar - wStar‖ = 0 := by
        nlinarith [norm_nonneg (K xStar - wStar)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    refine ⟨?_, ?_, hKw⟩
    · rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg_bot hg_nt]
      intro x hgx
      have h1 := (hsad x wStar yStar).2
      simp only [compLagrangian_apply, hKw, sub_self, inner_zero_right] at h1
      rw [← EReal.coe_toReal hg_nt hg_nb, ← EReal.coe_toReal hf_nt hf_nb,
        ← EReal.coe_toReal hgx (hg_bot x),
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      have hinner : innerₗ H (x - xStar) (-K.adjoint yStar) = -⟪yStar, K x - K xStar⟫_ℝ := by
        change ⟪x - xStar, -K.adjoint yStar⟫_ℝ = -⟪yStar, K x - K xStar⟫_ℝ
        rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub, real_inner_comm]
      rw [hinner, hKw]
      linarith
    · rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ G) hf_bot hf_nt]
      intro w hfw
      have h1 := (hsad xStar w yStar).2
      simp only [compLagrangian_apply, hKw, sub_self, inner_zero_right] at h1
      rw [← EReal.coe_toReal hg_nt hg_nb, ← EReal.coe_toReal hf_nt hf_nb,
        ← EReal.coe_toReal hfw (hf_bot w),
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      have hinner : innerₗ G (w - wStar) yStar = -⟪yStar, wStar - w⟫_ℝ := by
        change ⟪w - wStar, yStar⟫_ℝ = -⟪yStar, wStar - w⟫_ℝ
        rw [real_inner_comm, ← inner_neg_right, neg_sub]
      rw [hinner]
      linarith

/-- Existence of a primal-dual saddle point under Fenchel–Rockafellar qualification (Section 4.3,
Assumption 4.1): if $x^\star$ minimizes $g(x) + f(K x)$ with finite optimal value, then there
exists $y^\star \in \mathcal{G}$ with $(x^\star, K x^\star, y^\star) \in \widetilde{\Omega}$. -/
theorem exists_saddleSet_of_isMinOn_fenchelRockafellar (K : H →L[ℝ] G)
    {g : H → EReal} {f : G → EReal}
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hf_conv : Convex ℝ {q : G × ℝ | f q.1 ≤ q.2})
    (hg_bot : ∀ x, g x ≠ ⊥) (hf_bot : ∀ w, f w ≠ ⊥)
    (hqual : ∃ x₀ : H, g x₀ ≠ ⊤ ∧ f (K x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 (K x₀), f w ≤ (M : EReal))
    {xStar : H} (hmin : IsMinOn (fun x ↦ g x + f (K x)) Set.univ xStar)
    (hfin : g xStar + f (K xStar) ≠ ⊤) :
    ∃ yStar : G, (xStar, K xStar, yStar) ∈ saddleSet K g f := by
  have hzero : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ g z + f (K z)) xStar := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hg_bot xStar, hf_bot (K xStar)⟩, hfin, fun x ↦ ?_⟩
    have h0 : innerₗ H (x - xStar) 0 = 0 := by
      change ⟪x - xStar, (0 : H)⟫_ℝ = 0
      exact inner_zero_right _
    rw [h0, EReal.coe_zero, add_zero]
    exact hmin (Set.mem_univ x)
  rw [TauCeti.subdifferential_innerₗ_add_comp_eq K hg_conv hf_conv hg_bot hf_bot hqual xStar,
    Set.mem_add] at hzero
  rcases hzero with ⟨u, hu, _, ⟨yStar, hyStar, rfl⟩, hsum⟩
  have hu_eq : u = -K.adjoint yStar := eq_neg_of_add_eq_zero_left hsum
  exact ⟨yStar, mem_saddleSet_iff.mpr ⟨hu_eq ▸ hu, hyStar, rfl⟩⟩

end SaddlePoints

/-! ### Lemma 4.2 (`lem-opt`, Appendix A): One-Step Gap Descent Inequality -/

section LemmaOpt

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Core algebraic identity in Appendix A (Proof of Lemma 4.2): expresses the sum of the two
proximal variational bounds and the Lagrangian coupling term via the $M$- and $Q$-quadratic forms
of $\mathbf{z}_n - \mathbf{z}^\star(y)$ and $\mathbf{z}_{n+1} - \mathbf{z}_n$. -/
private lemma opt_gap_algebra_identity (K : H →L[ℝ] G) {θ η τ σ : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hτ : 0 < τ) (hσ : 0 < σ)
    {v x xStar : H} {u w y : G} {zNext : WithLp 2 (H × G)}
    (hzNext : zNext = WithLp.toLp 2 (v, u) +
      diagP θ η (τ * σ) (WithLp.toLp 2 (x - v, w - K x))) :
    let γ := τ * σ
    let hP := isMetricOperator_diagP (H := H) (G := G) hθ hη (mul_pos hτ hσ)
    let M := MonotoneOperator.metricInv hP
    let Q := qOp K γ (diagP θ η γ) M
    let z := WithLp.toLp 2 (v, u)
    let zStarY := WithLp.toLp 2 (xStar, γ • K xStar - τ • y)
    2 * (⟪x - v + K.adjoint (γ • K v - u), xStar - x⟫_ℝ +
        ⟪γ • w + u - γ • (K v + K x), K xStar - w⟫_ℝ +
        τ * ⟪y, K x - w⟫_ℝ) =
      quadForm M (z - zStarY) - quadForm M (zNext - zStarY) - quadForm Q (zNext - z) := by
  intro γ hP M Q z zStarY
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMsymm : ∀ p q : WithLp 2 (H × G), ⟪M p, q⟫_ℝ = ⟪p, M q⟫_ℝ := fun p q ↦ hM.inner_symm p q
  have hMadj : M.adjoint = M := adjoint_eq_self_of_isSymmetric hM.isSymmetric
  set a : H := x - v
  set b : G := w - K x
  set d : WithLp 2 (H × G) := zNext - z
  have hMd : M d = WithLp.toLp 2 (a, b) := by
    have hd : d = diagP θ η γ (WithLp.toLp 2 (a, b)) := by
      dsimp only [d, z, a, b]
      rw [hzNext]
      abel
    rw [hd, MonotoneOperator.metricInv_apply_metric]
  have hpol : 2 * ⟪M d, zStarY - z⟫_ℝ =
      quadForm M d + quadForm M (z - zStarY) - quadForm M (zNext - zStarY) := by
    have h1 := two_mul_innerWeighted_sub_eq hM.isSymmetric z zNext zStarY
    have hsub1 : z - zNext = -d := by dsimp only [d]; abel
    have hinner : innerWeighted M (-d) (z - zStarY) = ⟪M d, zStarY - z⟫_ℝ := by
      rw [innerWeighted_apply, ← hMsymm, map_neg, inner_neg_left, ← inner_neg_right, neg_sub]
    rw [hsub1, quadForm_neg, hinner] at h1
    exact h1
  have hQ : quadForm Q d =
      2 * ‖a‖ ^ 2 + 2 * γ * ⟪b, K a⟫_ℝ + 2 * γ * ‖b‖ ^ 2 - quadForm M d := by
    have h1 : quadForm Q d = quadForm (phiK K γ) (M d) - quadForm (diagP θ η γ) (M d) := by
      simp only [quadForm_apply, Q, qOp_apply, hMadj, sub_apply]
      rw [← hMsymm, inner_sub_right]
    have h2 : quadForm (diagP θ η γ) (M d) = quadForm M d := by
      rw [quadForm_apply, quadForm_apply, MonotoneOperator.apply_metricInv hP, real_inner_comm]
    rw [h1, h2, hMd, quadForm_phiK]
  have hMd_inner : ⟪M d, zStarY - z⟫_ℝ =
      ⟪a, xStar - v⟫_ℝ + ⟪b, γ • K xStar - τ • y - u⟫_ℝ := by
    rw [hMd, WithLp.prod_inner_apply]
    rfl
  set dx : H := xStar - x
  have hdv : xStar - v = dx + a := by dsimp only [dx, a]; abel
  have hdw : K xStar - w = K dx - b := by dsimp only [dx, b]; rw [map_sub]; abel
  have hT1 : ⟪x - v + K.adjoint (γ • K v - u), xStar - x⟫_ℝ =
      ⟪a, xStar - v⟫_ℝ - ‖a‖ ^ 2 + γ * ⟪K v, K dx⟫_ℝ - ⟪u, K dx⟫_ℝ := by
    have h1 : ⟪a + K.adjoint (γ • K v - u), dx⟫_ℝ =
        ⟪a, dx⟫_ℝ + γ * ⟪K v, K dx⟫_ℝ - ⟪u, K dx⟫_ℝ := by
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
        inner_sub_left (γ • K v) u, real_inner_smul_left]
      ring
    have h2 : ⟪a, xStar - v⟫_ℝ = ⟪a, dx⟫_ℝ + ‖a‖ ^ 2 := by
      rw [hdv, inner_add_right, real_inner_self_eq_norm_sq]
    change ⟪a + K.adjoint (γ • K v - u), dx⟫_ℝ = _
    linarith
  have hT2 : ⟪γ • w + u - γ • (K v + K x), K xStar - w⟫_ℝ =
      γ * (⟪b, K dx⟫_ℝ - ‖b‖ ^ 2 - ⟪K v, K dx⟫_ℝ + ⟪K v, b⟫_ℝ) +
        ⟪u, K dx⟫_ℝ - ⟪u, b⟫_ℝ := by
    have hlhs : γ • w + u - γ • (K v + K x) = γ • (b - K v) + u := by
      dsimp only [b]; simp only [smul_add, smul_sub]; abel
    rw [hlhs, hdw, inner_add_left, real_inner_smul_left, inner_sub_left, inner_sub_right b,
      inner_sub_right (K v), inner_sub_right u, real_inner_self_eq_norm_sq]
    ring
  have hT3 : τ * ⟪y, K x - w⟫_ℝ = -⟪b, τ • y⟫_ℝ := by
    have hneg : K x - w = -b := by dsimp only [b]; abel
    rw [hneg, inner_neg_right, real_inner_comm b y, real_inner_smul_right]
    ring
  have hKsum : ⟪b, K dx⟫_ℝ + ⟪K v, b⟫_ℝ = ⟪b, K xStar⟫_ℝ - ⟪b, K a⟫_ℝ := by
    rw [real_inner_comm b (K v), ← inner_add_right]
    have harg : K dx + K v = K xStar - K a := by
      dsimp only [dx, a]
      rw [map_sub, map_sub]
      abel
    rw [harg, inner_sub_right]
  have hb_inner : ⟪b, γ • K xStar - τ • y - u⟫_ℝ =
      γ * ⟪b, K xStar⟫_ℝ - ⟪b, τ • y⟫_ℝ - ⟪u, b⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_comm b u]
  have hsum : ⟪x - v + K.adjoint (γ • K v - u), xStar - x⟫_ℝ +
      ⟪γ • w + u - γ • (K v + K x), K xStar - w⟫_ℝ + τ * ⟪y, K x - w⟫_ℝ =
      ⟪M d, zStarY - z⟫_ℝ - ‖a‖ ^ 2 - γ * ⟪b, K a⟫_ℝ - γ * ‖b‖ ^ 2 := by
    rw [hT1, hT2, hT3, hMd_inner, hb_inner]
    have hmul : γ * (⟪b, K dx⟫_ℝ + ⟪K v, b⟫_ℝ) = γ * (⟪b, K xStar⟫_ℝ - ⟪b, K a⟫_ℝ) :=
      congrArg (γ * ·) hKsum
    linarith
  linarith

/-- **Lemma 4.2 (`lem-opt`, Appendix A)**: for Algorithm 3.1 applied to $A = \partial g$ and
$B = \partial f$ with proper, convex-epigraph, lower-semicontinuous $g, f$, every $n \ge 1$,
every $(x^\star, w^\star, y^\star) \in \widetilde{\Omega}$, and every $y \in \mathcal{G}$, the
iterates $(x_n, w_n)$ lie in the finite domains of $g$ and $f$ and satisfy the one-step gap
descent inequality
$\|\mathbf{z}_{n+1} - \mathbf{z}^\star(y)\|_M^2 + 2\tau J(x_n, w_n, y) \le
\|\mathbf{z}_n - \mathbf{z}^\star(y)\|_M^2 - \|\mathbf{z}_{n+1} - \mathbf{z}_n\|_Q^2$. -/
theorem lemma_opt_gap_descent {g : H → EReal} {f : G → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : G × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (K : H →L[ℝ] G) {θ η τ σ : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hτ : 0 < τ) (hσ : 0 < σ)
    (x₀ : H) (y₀ : G) {xStar : H} {wStar yStar : G}
    (hsad : (xStar, wStar, yStar) ∈ saddleSet K g f)
    {n : ℕ} (hn : 1 ≤ n) (y : G) :
    let A := TauCeti.subdifferential (innerₗ H) g
    let B := TauCeti.subdifferential (innerₗ G) f
    let hP := isMetricOperator_diagP (H := H) (G := G) hθ hη (mul_pos hτ hσ)
    let M := MonotoneOperator.metricInv hP
    let Q := qOp K (τ * σ) (diagP θ η (τ * σ)) M
    let z := pdsaAlgZ A B K θ η τ σ x₀ y₀
    let x_n := (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).x
    let w_n := pdsaW A B K τ σ (z n)
    let zStarY := WithLp.toLp 2 (xStar, (τ * σ) • K xStar - τ • y)
    (g x_n ≠ ⊥ ∧ g x_n ≠ ⊤ ∧ f w_n ≠ ⊥ ∧ f w_n ≠ ⊤) ∧
      quadForm M (z (n + 1) - zStarY) + 2 * τ * gapFunc K g f xStar wStar x_n w_n y ≤
        quadForm M (z n - zStarY) - quadForm Q (z (n + 1) - z n) := by
  intro A B hP M Q z x_n w_n zStarY
  set γ : ℝ := τ * σ
  have hγ : 0 < γ := mul_pos hτ hσ
  obtain ⟨hg_star, hf_star, hKw⟩ := mem_saddleSet_iff.mp hsad
  have hg_star_nt : g xStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hg_star
  have hf_star_nt : f wStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ G) hf_star
  set v_n : H := (z n).ofLp.1
  set u_n : G := (z n).ofLp.2
  have hx_eq : x_n = pdsaX A K τ σ (z n) :=
    pdsaAlgIter_x_eq_pdsaX A B K hτ.ne' x₀ y₀ hn
  have hx_prox : x_n = VariationalAnalysis.proximalOp g ⟨τ, hτ.le⟩
      (v_n - K.adjoint (γ • K v_n - u_n)) := by
    rw [hx_eq, pdsaX_def,
      MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hg_prop hg_conv hg_lsc hτ]
    congr 2
    rw [← map_smul, smul_sub, smul_smul, smul_inv_smul₀ hτ.ne']
  obtain ⟨hgx_nb, hgx_nt, hgx_ineq⟩ := proximalOp_ineq_toReal hg_prop hg_conv hg_lsc hτ hx_prox
  have hopt_g : τ * ((g x_n).toReal - (g xStar).toReal) ≤
      ⟪x_n - v_n + K.adjoint (γ • K v_n - u_n), xStar - x_n⟫_ℝ := by
    have h1 := hgx_ineq xStar hg_star_nt
    have hneg : v_n - K.adjoint (γ • K v_n - u_n) - x_n =
        -(x_n - v_n + K.adjoint (γ • K v_n - u_n)) := by abel
    rw [hneg, inner_neg_left] at h1
    linarith
  have hw_prox : w_n = VariationalAnalysis.proximalOp f ⟨σ⁻¹, (inv_pos.mpr hσ).le⟩
      (K v_n + K x_n - γ⁻¹ • u_n) := by
    dsimp only [w_n]
    rw [pdsaW_def, ← hx_eq,
      MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hf_prop hf_conv hf_lsc
        (inv_pos.mpr hσ)]
  obtain ⟨hfw_nb, hfw_nt, hfw_ineq⟩ :=
    proximalOp_ineq_toReal hf_prop hf_conv hf_lsc (inv_pos.mpr hσ) hw_prox
  have hopt_f : τ * ((f w_n).toReal - (f wStar).toReal) ≤
      ⟪γ • w_n + u_n - γ • (K v_n + K x_n), wStar - w_n⟫_ℝ := by
    have h1 := hfw_ineq wStar hf_star_nt
    have hmul := mul_le_mul_of_nonneg_left h1 hγ.le
    rw [← real_inner_smul_left, ← mul_assoc] at hmul
    have hcoeff : γ * σ⁻¹ = τ := by dsimp only [γ]; field_simp [hσ.ne']
    have hvec : γ • (K v_n + K x_n - γ⁻¹ • u_n - w_n) =
        -(γ • w_n + u_n - γ • (K v_n + K x_n)) := by
      rw [smul_sub, smul_sub, smul_inv_smul₀ hγ.ne']
      abel
    rw [hcoeff, hvec, inner_neg_left] at hmul
    linarith
  have hzNext : z (n + 1) = WithLp.toLp 2 (v_n, u_n) +
      diagP θ η γ (WithLp.toLp 2 (x_n - v_n, w_n - K x_n)) := by
    have hstep := pdsaAlgZ_succ_eq_pdsaOp A B K (θ := θ) hη.ne' hτ.ne' hσ.ne' x₀ y₀ hn
    rw [pdsaOp_def, ← hx_eq] at hstep
    exact hstep
  have hid := opt_gap_algebra_identity K hθ hη hτ hσ (xStar := xStar) (y := y) hzNext
  dsimp only at hid
  have hz_eq : WithLp.toLp 2 (v_n, u_n) = z n := rfl
  rw [hz_eq] at hid
  have hopt_f' : τ * ((f w_n).toReal - (f wStar).toReal) ≤
      ⟪γ • w_n + u_n - γ • (K v_n + K x_n), K xStar - w_n⟫_ℝ := by
    rwa [hKw]
  refine ⟨⟨hgx_nb, hgx_nt, hfw_nb, hfw_nt⟩, ?_⟩
  rw [gapFunc_apply]
  have hgap : τ * ((g x_n).toReal + (f w_n).toReal + ⟪y, K x_n - w_n⟫_ℝ -
      ((g xStar).toReal + (f wStar).toReal)) =
      τ * ((g x_n).toReal - (g xStar).toReal) + τ * ((f w_n).toReal - (f wStar).toReal) +
        τ * ⟪y, K x_n - w_n⟫_ℝ := by
    ring
  linarith

end LemmaOpt

/-! ### Theorem 4.3 (`thm22`): $\mathcal{O}(1/N)$ Sublinear Ergodic Convergence Rate -/

section ErgodicConvergenceRate

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Explicit evaluation of the inverse of `diagP θ η γ`. -/
private lemma metricInv_diagP_apply {θ η γ : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hγ : 0 < γ)
    (z : WithLp 2 (H × G)) :
    MonotoneOperator.metricInv (isMetricOperator_diagP (H := H) (G := G) hθ hη hγ) z =
      WithLp.toLp 2 (θ⁻¹ • z.ofLp.1, (η * γ)⁻¹ • z.ofLp.2) := by
  set w : WithLp 2 (H × G) := WithLp.toLp 2 (θ⁻¹ • z.ofLp.1, (η * γ)⁻¹ • z.ofLp.2)
  have hPw : diagP θ η γ w = z := by
    apply WithLp.ofLp_injective
    rw [diagP_apply]
    ext
    · exact smul_inv_smul₀ hθ.ne' z.ofLp.1
    · exact smul_inv_smul₀ (mul_pos hη hγ).ne' z.ofLp.2
  calc MonotoneOperator.metricInv (isMetricOperator_diagP (H := H) (G := G) hθ hη hγ) z
      = MonotoneOperator.metricInv (isMetricOperator_diagP (H := H) (G := G) hθ hη hγ)
          (diagP θ η γ w) := by
          rw [hPw]
    _ = w := MonotoneOperator.metricInv_apply_metric _ w

/-- Explicit quadratic form for the inverse of `diagP θ η γ`. -/
private lemma quadForm_metricInv_diagP {θ η γ : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hγ : 0 < γ)
    (z : WithLp 2 (H × G)) :
    quadForm (MonotoneOperator.metricInv (isMetricOperator_diagP (H := H) (G := G) hθ hη hγ)) z =
      θ⁻¹ * ‖z.ofLp.1‖ ^ 2 + (η * γ)⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
  rw [quadForm_apply, metricInv_diagP_apply hθ hη hγ, WithLp.prod_inner_apply]
  change ⟪z.ofLp.1, θ⁻¹ • z.ofLp.1⟫_ℝ + ⟪z.ofLp.2, (η * γ)⁻¹ • z.ofLp.2⟫_ℝ = _
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Jensen's inequality for ergodic averages of a convex-epigraph `EReal` function. -/
private lemma ergodicAvg_convex_epigraph_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → EReal} (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hbot : ∀ x, h x ≠ ⊥)
    {a : ℕ → E} {N : ℕ} (hN : 1 ≤ N) (htop : ∀ k ∈ Finset.range N, h (a (k + 1)) ≠ ⊤) :
    h (ergodicAvg a N) ≠ ⊥ ∧ h (ergodicAvg a N) ≠ ⊤ ∧
      (h (ergodicAvg a N)).toReal ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (h (a (k + 1))).toReal := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_w : ∑ _k ∈ Finset.range N, (1 : ℝ) = (N : ℝ) := by
    simp [Finset.sum_const]
  have hmem : (Finset.range N).centerMass (fun _ ↦ (1 : ℝ))
      (fun k ↦ (a (k + 1), (h (a (k + 1))).toReal)) ∈ {p : E × ℝ | h p.1 ≤ p.2} := by
    refine hconv.centerMass_mem (fun _ _ ↦ zero_le_one) (by rwa [hsum_w]) fun k hk ↦ ?_
    change h (a (k + 1)) ≤ ((h (a (k + 1))).toReal : EReal)
    rw [EReal.coe_toReal (htop k hk) (hbot _)]
  have hcm_eq : (Finset.range N).centerMass (fun _ ↦ (1 : ℝ))
      (fun k ↦ (a (k + 1), (h (a (k + 1))).toReal)) =
      (ergodicAvg a N, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (h (a (k + 1))).toReal) := by
    rw [Finset.centerMass, hsum_w]
    ext
    · rw [ergodicAvg_def, Prod.smul_fst]
      simp only [one_smul, Prod.fst_sum]
    · rw [Prod.smul_snd, smul_eq_mul]
      simp only [one_smul, Prod.snd_sum]
  rw [hcm_eq] at hmem
  change h (ergodicAvg a N) ≤
    (((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (h (a (k + 1))).toReal : ℝ) : EReal) at hmem
  have hnt : h (ergodicAvg a N) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hmem
  have hnb : h (ergodicAvg a N) ≠ ⊥ := hbot _
  refine ⟨hnb, hnt, ?_⟩
  rw [← EReal.coe_toReal hnt hnb, EReal.coe_le_coe_iff] at hmem
  exact hmem

/-- **Theorem 4.3 (`thm22`, Sublinear ergodic convergence rate)**: for Algorithm 3.1 applied to the
composite convex optimization problem with $A = \partial g$, $B = \partial f$, and
$(\theta, \eta, \tau\sigma) \in \Theta$, there exists $C > 0$ such that for every $N \ge 1$ the
ergodic averages $\hat{x}_N = \frac{1}{N} \sum_{n=1}^N x_n$ and
$\hat{w}_N = \frac{1}{N} \sum_{n=1}^N w_n$ lie in the finite domains of $g$ and $f$ and satisfy
$|\Phi(\hat{x}_N, \hat{w}_N) - \Phi(x^\star, w^\star)| \le C / N$ and
$\|K \hat{x}_N - \hat{w}_N\| \le (2 C / c) / N$ whenever $c > 0$ and $c \ge 2\|y^\star\|$. -/
theorem theorem_convex_ergodic_rate {g : H → EReal} {f : G → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : G × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (K : H →L[ℝ] G) {θ η τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hparam : (θ, η, τ * σ) ∈ paramSet K)
    {xStar : H} {wStar yStar : G} (hsad : (xStar, wStar, yStar) ∈ saddleSet K g f)
    {c : ℝ} (hc_pos : 0 < c) (hc_ge : 2 * ‖yStar‖ ≤ c) (x₀ : H) (y₀ : G) :
    let A := TauCeti.subdifferential (innerₗ H) g
    let B := TauCeti.subdifferential (innerₗ G) f
    let xHat := fun N ↦ ergodicAvg (fun n ↦ (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).x) N
    let wHat := fun N ↦
      ergodicAvg (fun n ↦ pdsaW A B K τ σ (pdsaAlgZ A B K θ η τ σ x₀ y₀ n)) N
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (g (xHat N) ≠ ⊥ ∧ g (xHat N) ≠ ⊤ ∧ f (wHat N) ≠ ⊥ ∧ f (wHat N) ≠ ⊤) ∧
        |compObjReal g f (xHat N) (wHat N) - compObjReal g f xStar wStar| ≤ C / (N : ℝ) ∧
        ‖K (xHat N) - wHat N‖ ≤ (2 * C / c) / (N : ℝ) := by
  intro A B xHat wHat
  obtain ⟨⟨hθ0, hθ2⟩, ⟨hη0, hη2⟩, hγ, hcond⟩ := mem_paramSet_iff.mp hparam
  set hP := isMetricOperator_diagP (H := H) (G := G) hθ0 hη0 (mul_pos hτ hσ)
  set M := MonotoneOperator.metricInv hP
  set Q := qOp K (τ * σ) (diagP θ η (τ * σ)) M
  set z := pdsaAlgZ A B K θ η τ σ x₀ y₀
  set xSeq : ℕ → H := fun n ↦ (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).x
  set wSeq : ℕ → G := fun n ↦ pdsaW A B K τ σ (z n)
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMadj : M.adjoint = M := adjoint_eq_self_of_isSymmetric hM.isSymmetric
  have hM_nn : ∀ v : WithLp 2 (H × G), 0 ≤ quadForm M v := fun v ↦ by
    rw [quadForm_metricInv_diagP hθ0 hη0 (mul_pos hτ hσ)]
    positivity
  have hQ_nn : ∀ v : WithLp 2 (H × G), 0 ≤ quadForm Q v := fun v ↦ by
    have hrew : quadForm Q v = quadForm (phiK K (τ * σ) - diagP θ η (τ * σ)) (M v) := by
      simp only [quadForm_apply, Q, qOp_apply, hMadj]
      exact (hM.inner_symm v _).symm
    rw [hrew]
    exact quadForm_phiK_sub_diagP_nonneg hθ2 hη2 hγ hcond.le (M v)
  set C : ℝ := (θ⁻¹ * ‖(z 1).ofLp.1 - xStar‖ ^ 2 +
      (η * (τ * σ))⁻¹ * (‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * c) ^ 2) / (2 * τ)
  have hC_pos : 0 < C := by
    have hterm1 : 0 ≤ θ⁻¹ * ‖(z 1).ofLp.1 - xStar‖ ^ 2 := by positivity
    have hbase : 0 < ‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * c :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) (mul_pos hτ hc_pos)
    have hterm2 : 0 < (η * (τ * σ))⁻¹ * (‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * c) ^ 2 :=
      mul_pos (inv_pos.mpr (mul_pos hη0 hγ)) (sq_pos_of_pos hbase)
    exact div_pos (by linarith) (by positivity)
  have hC_bound : ∀ y : G, ‖y‖ ≤ c →
      quadForm M (z 1 - WithLp.toLp 2 (xStar, (τ * σ) • K xStar - τ • y)) ≤ 2 * τ * C := by
    intro y hy
    rw [quadForm_metricInv_diagP hθ0 hη0 (mul_pos hτ hσ)]
    have h2 : ‖(z 1).ofLp.2 - ((τ * σ) • K xStar - τ • y)‖ ≤
        ‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * c := by
      have hsplit : (z 1).ofLp.2 - ((τ * σ) • K xStar - τ • y) =
          ((z 1).ofLp.2 - (τ * σ) • K xStar) + τ • y := by abel
      rw [hsplit]
      calc ‖((z 1).ofLp.2 - (τ * σ) • K xStar) + τ • y‖
          ≤ ‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + ‖τ • y‖ := norm_add_le _ _
        _ = ‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * ‖y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hτ.le]
        _ ≤ ‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * c := by
            gcongr
    have h2sq : ‖(z 1).ofLp.2 - ((τ * σ) • K xStar - τ • y)‖ ^ 2 ≤
        (‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * c) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hmul : (η * (τ * σ))⁻¹ * ‖(z 1).ofLp.2 - ((τ * σ) • K xStar - τ • y)‖ ^ 2 ≤
        (η * (τ * σ))⁻¹ * (‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * c) ^ 2 :=
      mul_le_mul_of_nonneg_left h2sq (inv_pos.mpr (mul_pos hη0 hγ)).le
    have h2tauC : 2 * τ * C = θ⁻¹ * ‖(z 1).ofLp.1 - xStar‖ ^ 2 +
        (η * (τ * σ))⁻¹ * (‖(z 1).ofLp.2 - (τ * σ) • K xStar‖ + τ * c) ^ 2 := by
      dsimp only [C]
      field_simp [hτ.ne']
    change θ⁻¹ * ‖(z 1).ofLp.1 - xStar‖ ^ 2 +
        (η * (τ * σ))⁻¹ * ‖(z 1).ofLp.2 - ((τ * σ) • K xStar - τ • y)‖ ^ 2 ≤ 2 * τ * C
    linarith
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_dom : ∀ k ∈ Finset.range N, g (xSeq (k + 1)) ≠ ⊤ ∧ f (wSeq (k + 1)) ≠ ⊤ := by
    intro k _
    have hlem := lemma_opt_gap_descent hg_prop hg_conv hg_lsc hf_prop hf_conv hf_lsc K
      hθ0 hη0 hτ hσ x₀ y₀ hsad (Nat.succ_pos k) 0
    exact ⟨hlem.1.2.1, hlem.1.2.2.2⟩
  obtain ⟨hg_hat_nb, hg_hat_nt, hg_jensen⟩ :=
    ergodicAvg_convex_epigraph_le hg_conv hg_prop.ne_bot hN fun k hk ↦ (hstep_dom k hk).1
  obtain ⟨hf_hat_nb, hf_hat_nt, hf_jensen⟩ :=
    ergodicAvg_convex_epigraph_le hf_conv hf_prop.ne_bot hN fun k hk ↦ (hstep_dom k hk).2
  have hgap_bound : ∀ y : G, ‖y‖ ≤ c →
      gapFunc K g f xStar wStar (xHat N) (wHat N) y ≤ C / (N : ℝ) := by
    intro y hy
    set zStarY := WithLp.toLp 2 (xStar, (τ * σ) • K xStar - τ • y)
    have hsum_le : 2 * τ * ∑ k ∈ Finset.range N,
        gapFunc K g f xStar wStar (xSeq (k + 1)) (wSeq (k + 1)) y ≤
        quadForm M (z 1 - zStarY) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range N,
          2 * τ * gapFunc K g f xStar wStar (xSeq (k + 1)) (wSeq (k + 1)) y ≤
            quadForm M (z (k + 1) - zStarY) - quadForm M (z (k + 2) - zStarY) := by
        intro k _
        have hlem := lemma_opt_gap_descent hg_prop hg_conv hg_lsc hf_prop hf_conv hf_lsc K
          hθ0 hη0 hτ hσ x₀ y₀ hsad (Nat.succ_pos k) y
        have hq := hQ_nn (z (k + 2) - z (k + 1))
        linarith [hlem.2]
      have htele : ∑ k ∈ Finset.range N,
          (quadForm M (z (k + 1) - zStarY) - quadForm M (z (k + 2) - zStarY)) =
          quadForm M (z 1 - zStarY) - quadForm M (z (N + 1) - zStarY) := by
        simpa using Finset.sum_range_sub' (fun k ↦ quadForm M (z (k + 1) - zStarY)) N
      have hle1 := (Finset.sum_le_sum hterm).trans_eq htele
      linarith [hM_nn (z (N + 1) - zStarY)]
    have hinner_avg : ⟪y, K (xHat N) - wHat N⟫_ℝ =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪y, K (xSeq (k + 1)) - wSeq (k + 1)⟫_ℝ := by
      have hKhat : K (xHat N) - wHat N =
          (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (K (xSeq (k + 1)) - wSeq (k + 1)) := by
        simp only [xHat, wHat, xSeq, wSeq, z, ergodicAvg_def, map_smul, map_sum, ← smul_sub,
          Finset.sum_sub_distrib]
      rw [hKhat, real_inner_smul_right, inner_sum]
    have hconst_g : (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, (g xStar).toReal = (g xStar).toReal := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
    have hconst_f : (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, (f wStar).toReal = (f wStar).toReal := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
    have hjensen : gapFunc K g f xStar wStar (xHat N) (wHat N) y ≤
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          gapFunc K g f xStar wStar (xSeq (k + 1)) (wSeq (k + 1)) y := by
      simp only [gapFunc_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, mul_sub]
      rw [hinner_avg, hconst_g, hconst_f]
      linarith
    have hmul_jensen : 2 * τ * (N : ℝ) * gapFunc K g f xStar wStar (xHat N) (wHat N) y ≤
        2 * τ * C := by
      have hpos : 0 < 2 * τ * (N : ℝ) := mul_pos (by positivity) hN_pos
      have h1 := mul_le_mul_of_nonneg_left hjensen hpos.le
      have hcancel : 2 * τ * (N : ℝ) * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          gapFunc K g f xStar wStar (xSeq (k + 1)) (wSeq (k + 1)) y) =
          2 * τ * ∑ k ∈ Finset.range N,
            gapFunc K g f xStar wStar (xSeq (k + 1)) (wSeq (k + 1)) y := by
        rw [← mul_assoc, mul_assoc (2 * τ), mul_inv_cancel₀ hN_pos.ne', mul_one]
      rw [hcancel] at h1
      exact h1.trans (hsum_le.trans (hC_bound y hy))
    have hden : 0 < 2 * τ * (N : ℝ) := mul_pos (by positivity) hN_pos
    rw [le_div_iff₀ hN_pos]
    nlinarith
  set d : G := K (xHat N) - wHat N
  classical
  set yTest : G := if d = 0 then 0 else (c / ‖d‖) • d
  have hyTest_norm : ‖yTest‖ ≤ c := by
    dsimp only [yTest]
    split_ifs with hd
    · simpa using hc_pos.le
    · have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc_pos.le hdn.le),
        div_mul_cancel₀ c hdn.ne']
  have hyTest_inner : ⟪yTest, d⟫_ℝ = c * ‖d‖ := by
    dsimp only [yTest]
    split_ifs with hd
    · simp [hd]
    · have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp [hdn.ne']
  have hkey : compObjReal g f (xHat N) (wHat N) - compObjReal g f xStar wStar + c * ‖d‖ ≤
      C / (N : ℝ) := by
    have h1 := hgap_bound yTest hyTest_norm
    simp only [gapFunc_apply, compObjReal_apply] at h1 ⊢
    change (g (xHat N)).toReal + (f (wHat N)).toReal + ⟪yTest, d⟫_ℝ -
        ((g xStar).toReal + (f wStar).toReal) ≤ C / (N : ℝ) at h1
    rw [hyTest_inner] at h1
    linarith
  have hlower : compObjReal g f xStar wStar - compObjReal g f (xHat N) (wHat N) ≤
      (c / 2) * ‖d‖ := by
    obtain ⟨hg_star, hf_star, hKw⟩ := mem_saddleSet_iff.mp hsad
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hg_star hg_hat_nt
    have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ G) hf_star hf_hat_nt
    have h1' : innerₗ H (xHat N - xStar) (-K.adjoint yStar) = -⟪yStar, K (xHat N) - K xStar⟫_ℝ := by
      change ⟪xHat N - xStar, -K.adjoint yStar⟫_ℝ = -⟪yStar, K (xHat N) - K xStar⟫_ℝ
      rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub, real_inner_comm]
    have h2' : innerₗ G (wHat N - wStar) yStar = ⟪yStar, wHat N - wStar⟫_ℝ := by
      change ⟪wHat N - wStar, yStar⟫_ℝ = ⟪yStar, wHat N - wStar⟫_ℝ
      exact real_inner_comm _ _
    rw [h1'] at h1
    rw [h2'] at h2
    have hinner_eq :
        ⟪yStar, d⟫_ℝ = ⟪yStar, K (xHat N) - K xStar⟫_ℝ - ⟪yStar, wHat N - wStar⟫_ℝ := by
      dsimp only [d]
      rw [← inner_sub_right, hKw]
      congr 1
      abel
    have hcs : ⟪yStar, d⟫_ℝ ≤ (c / 2) * ‖d‖ := by
      calc ⟪yStar, d⟫_ℝ ≤ ‖yStar‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ (c / 2) * ‖d‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg d)
    simp only [compObjReal_apply]
    linarith
  have hfeas : ‖d‖ ≤ (2 * C / c) / (N : ℝ) := by
    have hhalf : (c / 2) * ‖d‖ ≤ C / (N : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (div_pos (by norm_num : (0 : ℝ) < 2) hc_pos).le
    have hlhs : (2 / c) * ((c / 2) * ‖d‖) = ‖d‖ := by field_simp [hc_pos.ne']
    have hrhs : (2 / c) * (C / (N : ℝ)) = (2 * C / c) / (N : ℝ) := by ring
    rwa [hlhs, hrhs] at hmul
  have habs : |compObjReal g f (xHat N) (wHat N) - compObjReal g f xStar wStar| ≤ C / (N : ℝ) := by
    rw [abs_le]
    have hupper :
        compObjReal g f (xHat N) (wHat N) - compObjReal g f xStar wStar ≤ C / (N : ℝ) := by
      nlinarith [mul_nonneg hc_pos.le (norm_nonneg d)]
    have hlow : -(C / (N : ℝ)) ≤
        compObjReal g f (xHat N) (wHat N) - compObjReal g f xStar wStar := by
      have h1 : (c / 2) * ‖d‖ ≤ C / (N : ℝ) := by
        calc (c / 2) * ‖d‖ ≤ (c / 2) * ((2 * C / c) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hfeas (by positivity)
          _ = C / (N : ℝ) := by field_simp [hc_pos.ne']
      linarith
    exact ⟨hlow, hupper⟩
  exact ⟨⟨hg_hat_nb, hg_hat_nt, hf_hat_nb, hf_hat_nt⟩, habs, hfeas⟩

end ErgodicConvergenceRate

end Papers.arxiv_2510_00437
