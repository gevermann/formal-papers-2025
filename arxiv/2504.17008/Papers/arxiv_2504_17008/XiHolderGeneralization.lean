module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, "Relationship between
   Hölder Divergence and Functional Density Power Divergence: Intersection and Generalization",
   arXiv:2504.17008 (v1), https://arxiv.org/abs/2504.17008. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17008.IntersectionJHHB

/-!
# Section 5 & Appendix D: The $\xi$-Hölder Generalization and Theorem 3

This module formalizes Definition 6 (`\label{eq:3HS}`, `\label{eq:3HD}`), the two-step
nonnegativity and strict properness of the $\xi$-Hölder divergence, its three reductions to Hölder
divergence and FDPD, and Theorem 3 (`\label{thm:fdp_inq}` & Appendix D eq. (29)
`\label{eq:fdp_lower}`) of Masahiro Kobayashi, *Relationship between Hölder Divergence and
Functional Density Power Divergence: Intersection and Generalization* (`arXiv:2504.17008v1`).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_17008

/-! ### Section 5: Definition 6 ($\xi$-Hölder Score and Divergence, eqs. (8)–(9)) -/

section XiHolderDivergence

/-- **Admissible $\xi$-generator for Definition 6 (`\label{sec:generalization}`)**:
A function $\xi : \mathbb{R} \to \mathbb{R}$ is an admissible $\xi$-generator if $\xi(z) \ge 0$ for
all $z \ge 0$, $\xi(z) > 0$ for all $z > 0$, and $\varphi(z) = \log \xi(z)$ is an admissible FDPD
generator (`IsFDPDGenerator (fun z ↦ Real.log (ξ z))`), i.e., $\psi(t) = \log \xi(e^t)$ is
continuous, strictly increasing, and convex on $\mathbb{R}$ so that
$\xi(z) = \exp(\psi(\log z))$ for all $z > 0$. -/
def IsXiGenerator (ξ : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, 0 ≤ z → 0 ≤ ξ z) ∧
  (∀ z : ℝ, 0 < z → 0 < ξ z) ∧
  IsFDPDGenerator (fun z ↦ Real.log (ξ z))

theorem isXiGenerator_id : IsXiGenerator id := by
  refine ⟨fun _ hz ↦ hz, fun _ hz ↦ hz, isFDPDGenerator_log⟩

theorem IsXiGenerator.exp_comp_of_isFDPDGenerator {φ : ℝ → ℝ} (hφ : IsFDPDGenerator φ) :
    IsXiGenerator (fun z ↦ Real.exp (φ z)) := by
  refine ⟨fun _ _ ↦ (Real.exp_pos _).le, fun _ _ ↦ Real.exp_pos _, ?_⟩
  have hEq : (fun z ↦ Real.log (Real.exp (φ z))) = φ := by ext z; exact Real.log_exp (φ z)
  rwa [hEq]

variable {X : Type*} [MeasurableSpace X]

/-- **Definition 6 ($\xi$-Hölder score $S_{\eta, \xi, \gamma}(g, f)$, eq. (8) `\label{eq:3HS}`)**:
$$S_{\eta, \xi, \gamma}(g, f) =
\eta\left(\frac{\xi(\langle g f^\gamma \rangle)}{\xi(\langle f^{1+\gamma} \rangle)}\right)
\xi(\langle f^{1+\gamma} \rangle).$$ -/
noncomputable def xiHolderScore (ν : Measure X) (η ξ : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) : ℝ :=
  η (ξ (crossPowerIntegral ν γ g f) / ξ (powerIntegral ν γ f)) * ξ (powerIntegral ν γ f)

theorem xiHolderScore_def (ν : Measure X) (η ξ : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) :
    xiHolderScore ν η ξ γ g f =
      η (ξ (crossPowerIntegral ν γ g f) / ξ (powerIntegral ν γ f)) * ξ (powerIntegral ν γ f) :=
  rfl

/-- **Definition 6 ($\xi$-Hölder divergence $D_{\eta, \xi, \gamma}(g, f)$, eq. (9)
`\label{eq:3HD}`)**:
$$D_{\eta, \xi, \gamma}(g, f) =
\eta\left(\frac{\xi(\langle g f^\gamma \rangle)}{\xi(\langle f^{1+\gamma} \rangle)}\right)
\xi(\langle f^{1+\gamma} \rangle) + \xi(\langle g^{1+\gamma} \rangle).$$ -/
noncomputable def xiHolderDivergence (ν : Measure X) (η ξ : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) : ℝ :=
  xiHolderScore ν η ξ γ g f + ξ (powerIntegral ν γ g)

theorem xiHolderDivergence_def (ν : Measure X) (η ξ : ℝ → ℝ) (γ : ℝ) (g f : X → ℝ) :
    xiHolderDivergence ν η ξ γ g f = xiHolderScore ν η ξ γ g f + ξ (powerIntegral ν γ g) :=
  rfl

theorem xiHolderScore_self (ν : Measure X) {η ξ : ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hη1 : η 1 = -1)
    {g : X → ℝ} (hg : ∀ᵐ x ∂ν, 0 ≤ g x) (hξg : ξ (powerIntegral ν γ g) ≠ 0) :
    xiHolderScore ν η ξ γ g g = - ξ (powerIntegral ν γ g) := by
  dsimp [xiHolderScore]
  rw [crossPowerIntegral_self ν hγ hg, div_self hξg, hη1, neg_one_mul]

/-- The $\xi$-Hölder divergence is the score divergence induced by the $\xi$-Hölder score. -/
theorem xiHolderDivergence_eq_scoreDivergence (ν : Measure X) {η ξ : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hη1 : η 1 = -1) {g : X → ℝ} (hg : ∀ᵐ x ∂ν, 0 ≤ g x) (f : X → ℝ)
    (hξg : ξ (powerIntegral ν γ g) ≠ 0) :
    xiHolderDivergence ν η ξ γ g f = scoreDivergence (xiHolderScore ν η ξ γ) g f := by
  rw [xiHolderDivergence, scoreDivergence_def, xiHolderScore_self ν hγ hη1 hg hξg, sub_neg_eq_add]

/-- **Two-step nonnegativity of $\xi$-Hölder divergence, Step (a) (Section 5, line 287)**:
For $\gamma > 0$ and `IsHolderGenerator γ η`, if $\xi(\langle g f^\gamma \rangle) \ge 0$ and
$\xi(\langle f^{1+\gamma} \rangle) > 0$, then
$$S_{\eta, \xi, \gamma}(g, f) \ge
-\frac{\xi(\langle g f^\gamma \rangle)^{1+\gamma}}{\xi(\langle f^{1+\gamma} \rangle)^\gamma}.$$ -/
theorem xiHolderScore_ge_neg_rpow_div_rpow (ν : Measure X) {η ξ : ℝ → ℝ} {γ : ℝ}
    (hη : IsHolderGenerator γ η) {g f : X → ℝ}
    (hξ_cross : 0 ≤ ξ (crossPowerIntegral ν γ g f))
    (hξ_f : 0 < ξ (powerIntegral ν γ f)) :
    - (ξ (crossPowerIntegral ν γ g f) ^ (1 + γ) / ξ (powerIntegral ν γ f) ^ γ) ≤
      xiHolderScore ν η ξ γ g f := by
  dsimp [xiHolderScore]
  set Xv := ξ (crossPowerIntegral ν γ g f)
  set Yv := ξ (powerIntegral ν γ f)
  have h1 := hη.2 (Xv / Yv) (div_nonneg hξ_cross hξ_f.le)
  have h2 := mul_le_mul_of_nonneg_right h1 hξ_f.le
  have hY_pow : Yv ^ (1 + γ) = Yv ^ γ * Yv := by
    rw [add_comm 1 γ, Real.rpow_add hξ_f γ 1, Real.rpow_one]
  have hrhs : - (Xv / Yv) ^ (1 + γ) * Yv = - (Xv ^ (1 + γ) / Yv ^ γ) := by
    rw [Real.div_rpow hξ_cross hξ_f.le, hY_pow, neg_mul,
      div_mul_eq_mul_div, mul_div_mul_right _ _ hξ_f.ne']
  rwa [hrhs] at h2

/-- **Two-step nonnegativity of $\xi$-Hölder divergence, Step (b) (Section 5, line 287)**:
For $\gamma > 0$, `IsXiGenerator ξ`, and $g, f \in \mathcal{F}_\gamma(\nu)$ with
$\langle g f^\gamma \rangle > 0$,
$$-\xi(\langle g^{1+\gamma} \rangle) \le
-\frac{\xi(\langle g f^\gamma \rangle)^{1+\gamma}}{\xi(\langle f^{1+\gamma} \rangle)^\gamma}.$$ -/
theorem neg_rpow_div_rpow_ge_neg_xi_powerIntegral (ν : Measure X) {ξ : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hξ : IsXiGenerator ξ) {g f : X → ℝ}
    (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ g f) :
    - ξ (powerIntegral ν γ g) ≤
      - (ξ (crossPowerIntegral ν γ g f) ^ (1 + γ) / ξ (powerIntegral ν γ f) ^ γ) := by
  rw [neg_le_neg_iff]
  have hG : 0 < powerIntegral ν γ g := powerIntegral_pos hg
  have hF : 0 < powerIntegral ν γ f := powerIntegral_pos hf
  have hξG : 0 < ξ (powerIntegral ν γ g) := hξ.2.1 _ hG
  have hξC : 0 < ξ (crossPowerIntegral ν γ g f) := hξ.2.1 _ hcross
  have hξF : 0 < ξ (powerIntegral ν γ f) := hξ.2.1 _ hF
  have hfdpd := fdpDivergence_nonneg hξ.2.2 hγ hg hf hcross
  rw [fdpDivergence_of_pos ν _ hγ] at hfdpd
  have hmul : 0 ≤ γ * ((1 / γ) * Real.log (ξ (powerIntegral ν γ g)) -
      ((1 + γ) / γ) * Real.log (ξ (crossPowerIntegral ν γ g f)) +
      Real.log (ξ (powerIntegral ν γ f))) := mul_nonneg hγ.le hfdpd
  have hsimp : γ * ((1 / γ) * Real.log (ξ (powerIntegral ν γ g)) -
      ((1 + γ) / γ) * Real.log (ξ (crossPowerIntegral ν γ g f)) +
      Real.log (ξ (powerIntegral ν γ f))) =
      Real.log (ξ (powerIntegral ν γ g)) -
        (Real.log (ξ (crossPowerIntegral ν γ g f)) * (1 + γ) -
          Real.log (ξ (powerIntegral ν γ f)) * γ) := by
    field_simp [hγ.ne']; ring
  rw [hsimp, sub_nonneg] at hmul
  have hexp := Real.exp_le_exp.2 hmul
  rw [Real.exp_log hξG, Real.exp_sub,
    ← Real.rpow_def_of_pos hξC, ← Real.rpow_def_of_pos hξF] at hexp
  exact hexp

/-- **Nonnegativity of the $\xi$-Hölder divergence (`\label{eq:3HD}`, Section 5 lines 285–289)**:
For $\gamma > 0$, `IsHolderGenerator γ η`, `IsXiGenerator ξ`, and
$g, f \in \mathcal{F}_\gamma(\nu)$ with $\langle g f^\gamma \rangle > 0$,
$D_{\eta, \xi, \gamma}(g, f) \ge 0$. -/
theorem xiHolderDivergence_nonneg (ν : Measure X) {η ξ : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hη : IsHolderGenerator γ η) (hξ : IsXiGenerator ξ)
    {g f : X → ℝ} (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ g f) :
    0 ≤ xiHolderDivergence ν η ξ γ g f := by
  have hstep_a := xiHolderScore_ge_neg_rpow_div_rpow ν hη
    (hξ.2.1 _ hcross).le (hξ.2.1 _ (powerIntegral_pos hf))
  have hstep_b := neg_rpow_div_rpow_ge_neg_xi_powerIntegral ν hγ hξ hg hf hcross
  rw [xiHolderDivergence]
  linarith

/-- When $\xi(0) = 0$ and $\langle g f^\gamma \rangle = 0$, the $\xi$-Hölder divergence is
strictly positive. -/
theorem xiHolderDivergence_pos_of_crossPowerIntegral_eq_zero (ν : Measure X)
    {η ξ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hη : IsHolderGenerator γ η) (hξ : IsXiGenerator ξ)
    (hξ0 : ξ 0 = 0) {g f : X → ℝ}
    (hg : g ∈ PowerIntegrableClass ν γ) (hf : f ∈ PowerIntegrableClass ν γ)
    (hcross0 : crossPowerIntegral ν γ g f = 0) :
    0 < xiHolderDivergence ν η ξ γ g f := by
  have h1γ : 0 < 1 + γ := by linarith
  have hξG : 0 < ξ (powerIntegral ν γ g) := hξ.2.1 _ (powerIntegral_pos hg)
  have hξF : 0 < ξ (powerIntegral ν γ f) := hξ.2.1 _ (powerIntegral_pos hf)
  have hη0 : 0 ≤ η 0 := by
    have h := hη.2 0 le_rfl
    rwa [Real.zero_rpow h1γ.ne', neg_zero] at h
  rw [xiHolderDivergence, xiHolderScore, hcross0, hξ0, zero_div]
  have hmul_nn : 0 ≤ η 0 * ξ (powerIntegral ν γ f) := mul_nonneg hη0 hξF.le
  linarith

/-- **Strict properness / zero-characterization of the $\xi$-Hölder divergence on probability
distributions $\mathcal{P}_\gamma(\nu)$**:
For $\gamma > 0$, `IsHolderGenerator γ η`, `IsXiGenerator ξ`, and
$q, p \in \mathcal{P}_\gamma(\nu)$ with $\langle q p^\gamma \rangle > 0$,
$D_{\eta, \xi, \gamma}(q, p) = 0 \iff q =ᵐ[ν] p$. -/
theorem xiHolderDivergence_prob_eq_zero_iff (ν : Measure X) {η ξ : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hη : IsHolderGenerator γ η) (hξ : IsXiGenerator ξ)
    {q p : X → ℝ} (hq : q ∈ PowerProbDistClass ν γ) (hp : p ∈ PowerProbDistClass ν γ)
    (hcross : 0 < crossPowerIntegral ν γ q p) :
    xiHolderDivergence ν η ξ γ q p = 0 ↔ q =ᵐ[ν] p := by
  constructor
  · intro h0
    have hG : 0 < powerIntegral ν γ q := powerIntegral_pos hq.1
    have hF : 0 < powerIntegral ν γ p := powerIntegral_pos hp.1
    have hξG : 0 < ξ (powerIntegral ν γ q) := hξ.2.1 _ hG
    have hξC : 0 < ξ (crossPowerIntegral ν γ q p) := hξ.2.1 _ hcross
    have hξF : 0 < ξ (powerIntegral ν γ p) := hξ.2.1 _ hF
    have hstep_a := xiHolderScore_ge_neg_rpow_div_rpow ν hη hξC.le hξF
    have hstep_b := neg_rpow_div_rpow_ge_neg_xi_powerIntegral ν hγ hξ hq.1 hp.1 hcross
    rw [xiHolderDivergence] at h0
    have heq_b : ξ (crossPowerIntegral ν γ q p) ^ (1 + γ) / ξ (powerIntegral ν γ p) ^ γ =
        ξ (powerIntegral ν γ q) := by linarith
    have hlog_eq : Real.log (ξ (crossPowerIntegral ν γ q p) ^ (1 + γ) /
        ξ (powerIntegral ν γ p) ^ γ) = Real.log (ξ (powerIntegral ν γ q)) :=
      congrArg Real.log heq_b
    rw [Real.log_div (Real.rpow_pos_of_pos hξC _).ne' (Real.rpow_pos_of_pos hξF _).ne',
      Real.log_rpow hξC, Real.log_rpow hξF] at hlog_eq
    have hfdpd0 : fdpDivergence ν (fun z ↦ Real.log (ξ z)) γ q p = 0 := by
      rw [fdpDivergence_of_pos ν _ hγ]
      have hsub : Real.log (ξ (powerIntegral ν γ q)) -
          (1 + γ) * Real.log (ξ (crossPowerIntegral ν γ q p)) +
          γ * Real.log (ξ (powerIntegral ν γ p)) = 0 := by linarith
      have hdiv := congrArg (· / γ) hsub
      rw [zero_div] at hdiv
      have hident : (Real.log (ξ (powerIntegral ν γ q)) -
          (1 + γ) * Real.log (ξ (crossPowerIntegral ν γ q p)) +
          γ * Real.log (ξ (powerIntegral ν γ p))) / γ =
          1 / γ * Real.log (ξ (powerIntegral ν γ q)) -
            (1 + γ) / γ * Real.log (ξ (crossPowerIntegral ν γ q p)) +
            Real.log (ξ (powerIntegral ν γ p)) := by field_simp [hγ.ne']
      rwa [hident] at hdiv
    exact (fdpDivergence_prob_eq_zero_iff hξ.2.2 hγ hq hp hcross).1 hfdpd0
  · intro hae
    have hξG : 0 < ξ (powerIntegral ν γ q) := hξ.2.1 _ (powerIntegral_pos hq.1)
    have hC_eq : crossPowerIntegral ν γ q p = powerIntegral ν γ q := by
      rw [crossPowerIntegral_def, integral_congr_ae (g := fun x ↦ q x * q x ^ γ)
        (hae.mono fun x hx ↦ by dsimp only; rw [hx]),
        ← crossPowerIntegral_def, crossPowerIntegral_self ν hγ.le hq.1.1.2.1]
    have hF_eq : powerIntegral ν γ p = powerIntegral ν γ q :=
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [xiHolderDivergence, xiHolderScore, hC_eq, hF_eq, div_self hξG.ne', hη.1]; ring

/-- **Reduction 1 (Section 5, line 290)**:
When $\xi(z) = z$, the $\xi$-Hölder score and divergence reduce to the Hölder score and
divergence (`holderScore`, `holderDivergence`). -/
theorem xiHolderScore_id_eq_holderScore (ν : Measure X) (η : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (g f : X → ℝ) :
    xiHolderScore ν η id γ g f = holderScore ν η γ g f := by
  rw [holderScore_of_pos ν η hγ]; rfl

theorem xiHolderDivergence_id_eq_holderDivergence (ν : Measure X) (η : ℝ → ℝ) {γ : ℝ}
    (hγ : 0 < γ) (g f : X → ℝ) :
    xiHolderDivergence ν η id γ g f = holderDivergence ν η γ g f := by
  rw [xiHolderDivergence, xiHolderScore_id_eq_holderScore ν η hγ,
    holderDivergence_of_pos ν η hγ, holderScore_of_pos ν η hγ]
  rfl

/-- **Reduction 2 (Section 5, line 291)**:
When $\eta(z) = \gamma - (1+\gamma) z$ (`dpdHolderEta γ`), the $\xi$-Hölder score reduces to the
FDPS (`fdpScore ν ξ γ`) defined by $\varphi(z) = \xi(z)$. -/
theorem xiHolderScore_dpdEta_eq_fdpScore (ν : Measure X) (ξ : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    {g f : X → ℝ} (hξ_f : ξ (powerIntegral ν γ f) ≠ 0) :
    xiHolderScore ν (dpdHolderEta γ) ξ γ g f = fdpScore ν ξ γ g f := by
  rw [xiHolderScore, dpdHolderEta_def, fdpScore_of_pos ν ξ hγ,
    sub_mul, mul_assoc, div_mul_cancel₀ _ hξ_f]

/-- **Reduction 3 (Section 5, line 292)**:
When $\eta(z) = -z^{1+\gamma}$ (`psHolderEta γ`), for $\xi(\langle g f^\gamma \rangle) > 0$ and
$\xi(\langle f^{1+\gamma} \rangle) > 0$, the $\xi$-Hölder score equals
$-\exp(- S_{\log \circ \xi, \gamma}(g, f))$, which is score-equivalent via the strictly increasing
link $w \mapsto -e^{-w}$ to the FDPS defined by $\varphi(z) = \log \xi(z)$. -/
theorem xiHolderScore_psEta_eq_neg_exp_neg_fdpScore_log (ν : Measure X) (ξ : ℝ → ℝ)
    {γ : ℝ} (hγ : 0 < γ) {g f : X → ℝ}
    (hξ_cross : 0 < ξ (crossPowerIntegral ν γ g f))
    (hξ_f : 0 < ξ (powerIntegral ν γ f)) :
    xiHolderScore ν (psHolderEta γ) ξ γ g f =
      - Real.exp (- fdpScore ν (fun z ↦ Real.log (ξ z)) γ g f) := by
  rw [xiHolderScore, psHolderEta_def, fdpScore_of_pos ν _ hγ]
  set Xv := ξ (crossPowerIntegral ν γ g f)
  set Yv := ξ (powerIntegral ν γ f)
  have hY_pow : Yv ^ (1 + γ) = Yv ^ γ * Yv := by
    rw [add_comm 1 γ, Real.rpow_add hξ_f γ 1, Real.rpow_one]
  have hlhs : - (Xv / Yv) ^ (1 + γ) * Yv = - (Xv ^ (1 + γ) / Yv ^ γ) := by
    rw [Real.div_rpow hξ_cross.le hξ_f.le, hY_pow, neg_mul,
      div_mul_eq_mul_div, mul_div_mul_right _ _ hξ_f.ne']
  rw [hlhs, neg_sub, Real.exp_sub,
    mul_comm (1 + γ), Real.exp_mul, Real.exp_log hξ_cross,
    mul_comm γ, Real.exp_mul, Real.exp_log hξ_f]

end XiHolderDivergence

/-! ### Section 5 & Appendix D: Theorem 3 (`\label{thm:fdp_inq}`) -/

section Theorem3

variable {X : Type*} [MeasurableSpace X]

/-- **Theorem 3 (`\label{thm:fdp_inq}` & Appendix D eq. (29) `\label{eq:fdp_lower}`, part 1)**:
For $\gamma > 0$, $\varphi : \mathbb{R} \to \mathbb{R}$, and $g, f$ with
$\varphi(\langle g f^\gamma \rangle) > 0$ and $\varphi(\langle f^{1+\gamma} \rangle) > 0$, define
$\varphi_*(z) = \log \varphi(z)$. Then the FDPS $S_{\varphi, \gamma}(g, f)$ satisfies the lower
bound
$$\gamma \varphi(\langle f^{1+\gamma} \rangle) - (1+\gamma) \varphi(\langle g f^\gamma \rangle)
\ge -\frac{\varphi(\langle g f^\gamma \rangle)^{1+\gamma}}
  {\varphi(\langle f^{1+\gamma} \rangle)^\gamma}
= -\exp\left(-\left[\gamma \varphi_*(\langle f^{1+\gamma} \rangle) -
  (1+\gamma) \varphi_*(\langle g f^\gamma \rangle)\right]\right).$$ -/
theorem fdpScore_ge_neg_exp_neg_fdpScore_log (ν : Measure X) (φ : ℝ → ℝ)
    {γ : ℝ} (hγ : 0 < γ) {g f : X → ℝ}
    (hφ_cross : 0 < φ (crossPowerIntegral ν γ g f))
    (hφ_f : 0 < φ (powerIntegral ν γ f)) :
    - Real.exp (- fdpScore ν (fun z ↦ Real.log (φ z)) γ g f) ≤
      fdpScore ν φ γ g f := by
  rw [← xiHolderScore_psEta_eq_neg_exp_neg_fdpScore_log ν φ hγ hφ_cross hφ_f,
    ← xiHolderScore_dpdEta_eq_fdpScore ν φ hγ hφ_f.ne',
    xiHolderScore, xiHolderScore, psHolderEta_def]
  exact mul_le_mul_of_nonneg_right
    ((isHolderGenerator_dpdHolderEta hγ).2 _ (div_nonneg hφ_cross.le hφ_f.le)) hφ_f.le

/-- **Theorem 3 (`\label{thm:fdp_inq}`, part 2 — Log-convexity characterization)**:
For $\varphi : \mathbb{R} \to \mathbb{R}$ positive on $(0, \infty)$, let
$\varphi_*(z) = \log \varphi(z)$. Then $\varphi_*$ is an admissible FDPD generator
(`IsFDPDGenerator (fun z ↦ Real.log (φ z))`) if and only if $z \mapsto \varphi(e^z)$ is strictly
increasing and log-convex on $\mathbb{R}$ (with continuity of $\log \circ \varphi \circ \exp$
derived automatically from convexity on $\mathbb{R}$). -/
theorem isFDPDGenerator_log_comp_iff {φ : ℝ → ℝ} (hφ_pos : ∀ z : ℝ, 0 < z → 0 < φ z) :
    IsFDPDGenerator (fun z ↦ Real.log (φ z)) ↔
      StrictMono (fun z ↦ φ (Real.exp z)) ∧
      ConvexOn ℝ Set.univ (fun z ↦ Real.log (φ (Real.exp z))) := by
  constructor
  · rintro ⟨_, hmono, hconv⟩
    refine ⟨fun a b hab ↦ ?_, hconv⟩
    have hlt := hmono hab
    have hexp := Real.exp_lt_exp.2 hlt
    rwa [Real.exp_log (hφ_pos _ (Real.exp_pos a)), Real.exp_log (hφ_pos _ (Real.exp_pos b))] at hexp
  · rintro ⟨hmono, hconv⟩
    have hcont : Continuous (fun z ↦ Real.log (φ (Real.exp z))) := by
      rw [← continuousOn_univ]
      have h := hconv.continuousOn_interior
      rwa [interior_univ] at h
    refine ⟨hcont, fun a b hab ↦ ?_, hconv⟩
    exact Real.log_lt_log (hφ_pos _ (Real.exp_pos a)) (hmono hab)

end Theorem3

end Papers.arxiv_2504_17008
