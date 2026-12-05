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

public import Papers.arxiv_2510_00437.Preliminaries
public import PaperLib.Optimization.VariationalAnalysis.UniformConvexity

/-!
# Section 3.1–3.2: Basic Scheme, Algorithm 3.1, and Proposition 3.1

Formalizes Section 3.1 and Proposition 3.1 of Chang–Yang–Bai–Cao (`arXiv:2510.00437`):
- Section 3.1 basic PDSA scheme (`bs`) and its reductions to CP-PDHG / `(PDSA)` (via Moreau
  decomposition), PDAc, and Algorithm 3.1,
- Equation `os-y1` (Moreau reformulation of the dual update) and Remark 3.1,
- Lemma 3.1 (`lem-a`): equivalence of Algorithm 3.1 with $\mathbf{z}_{n+1} = T_P(\mathbf{z}_n)$
  for $P = \mathrm{Diag}(\theta I_{\mathcal{H}}, \eta\gamma I_{\mathcal{G}})$,
- Proposition 3.1 (`l:T_A ne`): extended firm nonexpansiveness of $T_P$ (plus its uniform
  monotonicity refinement for Theorem 5.1 and $M$-nonexpansiveness under $\Phi_K - P \succeq 0$).
-/

public section

open Set
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-! ### Section 3.1: Basic Scheme `(bs)` Reductions, Eq. `os-y1`, and Remark 3.1 -/

section BasicSchemeIdentities

/-- Section 3.1 (`.tex:446–453`): choosing $(v_{n+1}, z_{n+1}, \omega_{n+1}) =
(x_n, 2 x_{n+1} - x_n, 2 x_{n+1} - x_n)$ and $\eta = 1$ in the basic scheme `(bs)` yields
Chambolle–Pock PDHG / `(PDSA)`, with dual update
$y_{n+1} = J_{\sigma B^{-1}}(y_n + \sigma K(2 x_{n+1} - x_n))$ by Moreau's decomposition. -/
theorem basicPdsaStep_eq_cpPdHG {A : H → Set H} {B : G → Set G}
    (hB : MonotoneOperator.IsMaximalMonotone B) (K : H →L[ℝ] G)
    {τ σ : ℝ} (hσ : 0 < σ) (s : PDSAState H G) :
    let s' := basicPdsaStep A B K 1 τ σ (fun x _ ↦ x)
      (fun x _ x' ↦ (2 : ℝ) • x' - x) (fun x _ x' ↦ (2 : ℝ) • x' - x) s
    s'.v = s.x ∧
      s'.x = MonotoneOperator.resolvent A τ (s.x - τ • K.adjoint s.y) ∧
      s'.z = (2 : ℝ) • s'.x - s.x ∧
      s'.y = MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
        (s.y + σ • K ((2 : ℝ) • s'.x - s.x)) := by
  intro s'
  have hs' : s' = _ := basicPdsaStep_def A B K 1 τ σ (fun x _ ↦ x)
    (fun x _ x' ↦ (2 : ℝ) • x' - x) (fun x _ x' ↦ (2 : ℝ) • x' - x) s
  refine ⟨by rw [hs'], by rw [hs'], by rw [hs'], ?_⟩
  rw [hs']
  dsimp only
  rw [hB.resolvent_opInv_eq hσ (s.y + σ • K ((2 : ℝ) •
      MonotoneOperator.resolvent A τ (s.x - τ • K.adjoint s.y) - s.x)),
    smul_add, inv_smul_smul₀ hσ.ne', one_mul, smul_sub]
  abel

/-- Section 3.1 (`.tex:454–464`): choosing $v_{n+1} = \theta x_n + (1 - \theta) v_n$,
$z_{n+1} = \omega_{n+1} = x_{n+1}$, and $\eta = 1$ in `(bs)` recovers PDAc. -/
theorem basicPdsaStep_eq_pdac (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ τ σ : ℝ) (s : PDSAState H G) :
    let s' := basicPdsaStep A B K 1 τ σ (fun x v ↦ θ • x + (1 - θ) • v)
      (fun _ _ x' ↦ x') (fun _ _ x' ↦ x') s
    s'.v = θ • s.x + (1 - θ) • s.v ∧
      s'.x = MonotoneOperator.resolvent A τ (s'.v - τ • K.adjoint s.y) ∧
      s'.y = s.y + σ • (K s'.x - MonotoneOperator.resolvent B σ⁻¹ (σ⁻¹ • s.y + K s'.x)) := by
  intro s'
  have hs' : s' = _ := basicPdsaStep_def A B K 1 τ σ (fun x v ↦ θ • x + (1 - θ) • v)
    (fun _ _ x' ↦ x') (fun _ _ x' ↦ x') s
  refine ⟨by rw [hs'], by rw [hs'], ?_⟩
  rw [hs']
  dsimp only
  rw [one_mul]

/-- Section 3.1 (`.tex:471–475`): choosing $v_{n+1} = \theta x_n + (1 - \theta) v_n$,
$z_{n+1} = x_{n+1} + (\theta / \eta)(x_{n+1} - v_{n+1})$, and $\omega_{n+1} = x_{n+1}$ in `(bs)`
recovers Algorithm 3.1 (`pdsaAlgStep`). -/
theorem basicPdsaStep_eq_pdsaAlgStep (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (s : PDSAState H G) :
    basicPdsaStep A B K η τ σ (fun x v ↦ θ • x + (1 - θ) • v)
      (fun _ v' x' ↦ x' + (θ / η) • (x' - v')) (fun _ _ x' ↦ x') s =
      pdsaAlgStep A B K θ η τ σ s := by
  rw [basicPdsaStep_def, pdsaAlgStep_def]

/-- Equation `os-y1`: by Moreau's decomposition, the dual update `os-y` of Algorithm 3.1 equals
$y_{n+1} = y_n + \eta (J_{\sigma B^{-1}}(y_n + \sigma K x_{n+1}) +
\sigma K(z_{n+1} - x_{n+1}) - y_n)$. -/
theorem pdsaAlgIter_y_succ_moreau {A : H → Set H} {B : G → Set G}
    (hB : MonotoneOperator.IsMaximalMonotone B) (K : H →L[ℝ] G)
    {θ η τ σ : ℝ} (hσ : 0 < σ) (x₀ : H) (y₀ : G) (n : ℕ) :
    (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).y =
      (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).y +
        η • (MonotoneOperator.resolvent (MonotoneOperator.opInv B) σ
            ((pdsaAlgIter A B K θ η τ σ x₀ y₀ n).y +
              σ • K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).x) +
          σ • K ((pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).z -
            (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).x) -
          (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).y) := by
  set s := pdsaAlgIter A B K θ η τ σ x₀ y₀ n
  set s' := pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)
  have hmoreau := hB.resolvent_opInv_eq hσ (s.y + σ • K s'.x)
  rw [smul_add, inv_smul_smul₀ hσ.ne'] at hmoreau
  rw [show s'.y = s.y + (η * σ) • (K s'.z - MonotoneOperator.resolvent B σ⁻¹
      (σ⁻¹ • s.y + K s'.x)) from pdsaAlgIter_y_succ A B K θ η τ σ x₀ y₀ n]
  rw [hmoreau, mul_smul, map_sub]
  congr 1
  congr 1
  rw [smul_sub, smul_sub]
  abel

/-- Remark 3.1: recursive evaluation of $K v_{n+1} = \theta K x_n + (1 - \theta) K v_n$. -/
theorem pdsaAlgIter_K_v_succ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).v =
      θ • K (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).x +
        (1 - θ) • K (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v := by
  rw [pdsaAlgIter_v_succ, map_add, map_smul, map_smul]

/-- Remark 3.1: recursive evaluation of
$K z_{n+1} = K x_{n+1} + (\theta / \eta)(K x_{n+1} - K v_{n+1})$. -/
theorem pdsaAlgIter_K_z_succ (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (θ η τ σ : ℝ) (x₀ : H) (y₀ : G) (n : ℕ) :
    K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).z =
      K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).x +
        (θ / η) • (K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).x -
          K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n + 1)).v) := by
  rw [pdsaAlgIter_z_succ, map_add, map_smul, map_sub]

end BasicSchemeIdentities

/-! ### Lemma 3.1: Fixed-Point Representation of Algorithm 3.1 -/

section FixedPointRepresentation

/-- Equation `x_n_op` (in the proof of Lemma 3.1): for $n \ge 1$ and $\tau > 0$,
$x_n = x(\mathbf{z}_n)$. -/
theorem pdsaAlgIter_x_eq_pdsaX (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    {θ η τ σ : ℝ} (hτ : τ ≠ 0) (x₀ : H) (y₀ : G) {n : ℕ} (hn : 1 ≤ n) :
    (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).x =
      pdsaX A K τ σ (pdsaAlgZ A B K θ η τ σ x₀ y₀ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one, pdsaAlgIter_x_succ, pdsaX_def, pdsaAlgZ_fst, pdsaAlgZ_snd,
    pdsaAlgU_def, Nat.add_sub_cancel]
  congr 1
  have hu : σ • K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (m + 1)).v -
      τ⁻¹ • ((τ * σ) • K (pdsaAlgIter A B K θ η τ σ x₀ y₀ (m + 1)).v -
        τ • (pdsaAlgIter A B K θ η τ σ x₀ y₀ m).y) =
      (pdsaAlgIter A B K θ η τ σ x₀ y₀ m).y := by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel_left₀ hτ, inv_mul_cancel₀ hτ, one_smul]
    abel
  rw [hu]

/-- Helper for Lemma 3.1 and Lemma 4.2: the dual-side resolvent $w(\mathbf{z}_n)$ equals
$J_{B/\sigma}(y_{n-1}/\sigma + K x_n)$ for $n \ge 1$. -/
theorem pdsaW_pdsaAlgZ_eq (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    {θ η τ σ : ℝ} (hτ : τ ≠ 0) (hσ : σ ≠ 0) (x₀ : H) (y₀ : G) {n : ℕ} (hn : 1 ≤ n) :
    pdsaW A B K τ σ (pdsaAlgZ A B K θ η τ σ x₀ y₀ n) =
      MonotoneOperator.resolvent B σ⁻¹
        (σ⁻¹ • (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n - 1)).y +
          K (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).x) := by
  rw [pdsaW_def, pdsaAlgZ_fst, pdsaAlgZ_snd, pdsaAlgU_def,
    ← pdsaAlgIter_x_eq_pdsaX A B K (θ := θ) (η := η) (σ := σ) hτ x₀ y₀ hn]
  congr 1
  have hts : τ * σ ≠ 0 := mul_ne_zero hτ hσ
  have hcalc : (τ * σ)⁻¹ • ((τ * σ) • K (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v -
      τ • (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n - 1)).y) =
      K (pdsaAlgIter A B K θ η τ σ x₀ y₀ n).v -
        σ⁻¹ • (pdsaAlgIter A B K θ η τ σ x₀ y₀ (n - 1)).y := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hts, one_smul, smul_smul]
    have hcoeff : (τ * σ)⁻¹ * τ = σ⁻¹ := by field_simp [hτ, hσ]
    rw [hcoeff]
  rw [hcalc]
  abel

/-- **Lemma 3.1 (`lem-a`)**: for the sequence generated by Algorithm 3.1, the lifted iterates
$\mathbf{z}_n = (v_n, u_n)^\top$ satisfy $\mathbf{z}_{n+1} = T_P(\mathbf{z}_n)$ for every
$n \ge 1$, where $P = \mathrm{Diag}(\theta I_{\mathcal{H}}, \eta\gamma I_{\mathcal{G}})$
with $\gamma = \tau\sigma$. -/
theorem pdsaAlgZ_succ_eq_pdsaOp (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    {θ η τ σ : ℝ} (hη : η ≠ 0) (hτ : τ ≠ 0) (hσ : σ ≠ 0)
    (x₀ : H) (y₀ : G) {n : ℕ} (hn : 1 ≤ n) :
    pdsaAlgZ A B K θ η τ σ x₀ y₀ (n + 1) =
      pdsaOp A B K τ σ (diagP θ η (τ * σ)) (pdsaAlgZ A B K θ η τ σ x₀ y₀ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_eq_add_one]
  have hx := pdsaAlgIter_x_eq_pdsaX A B K (θ := θ) (η := η) (σ := σ) hτ x₀ y₀
    (n := m + 1) (Nat.succ_pos m)
  have hw := pdsaW_pdsaAlgZ_eq A B K (θ := θ) (η := η) hτ hσ x₀ y₀
    (n := m + 1) (Nat.succ_pos m)
  simp only [Nat.add_sub_cancel] at hw
  set s₀ := pdsaAlgIter A B K θ η τ σ x₀ y₀ m
  set s₁ := pdsaAlgIter A B K θ η τ σ x₀ y₀ (m + 1)
  set s₂ := pdsaAlgIter A B K θ η τ σ x₀ y₀ (m + 2)
  set z₁ := pdsaAlgZ A B K θ η τ σ x₀ y₀ (m + 1)
  apply WithLp.ofLp_injective
  rw [pdsaOp_def, diagP_apply]
  simp only [WithLp.ofLp_add, pdsaAlgZ_def]
  ext
  · simp only [Prod.fst_add]
    have hz1 : z₁.ofLp.1 = s₁.v := pdsaAlgZ_fst A B K θ η τ σ x₀ y₀ (m + 1)
    rw [hz1, ← hx]
    have hv : s₂.v = θ • s₁.x + (1 - θ) • s₁.v :=
      pdsaAlgIter_v_succ A B K θ η τ σ x₀ y₀ (m + 1)
    change s₂.v = s₁.v + θ • (s₁.x - s₁.v)
    rw [hv, sub_smul, one_smul, smul_sub]
    abel
  · simp only [Prod.snd_add]
    have hz2 : z₁.ofLp.2 = pdsaAlgU A B K θ η τ σ x₀ y₀ (m + 1) :=
      pdsaAlgZ_snd A B K θ η τ σ x₀ y₀ (m + 1)
    rw [hz2, ← hx, hw]
    change pdsaAlgU A B K θ η τ σ x₀ y₀ (m + 2) =
      pdsaAlgU A B K θ η τ σ x₀ y₀ (m + 1) +
        (η * (τ * σ)) • (MonotoneOperator.resolvent B σ⁻¹ (σ⁻¹ • s₀.y + K s₁.x) - K s₁.x)
    rw [pdsaAlgU_def, pdsaAlgU_def]
    change (τ * σ) • K s₂.v - τ • s₁.y =
      (τ * σ) • K s₁.v - τ • s₀.y +
        (η * (τ * σ)) • (MonotoneOperator.resolvent B σ⁻¹ (σ⁻¹ • s₀.y + K s₁.x) - K s₁.x)
    have hv : s₂.v = s₁.v + θ • (s₁.x - s₁.v) := by
      have h1 : s₂.v = θ • s₁.x + (1 - θ) • s₁.v :=
        pdsaAlgIter_v_succ A B K θ η τ σ x₀ y₀ (m + 1)
      rw [h1, sub_smul, one_smul, smul_sub]; abel
    have hy : s₁.y = s₀.y + (η * σ) •
        (K (s₁.x + (θ / η) • (s₁.x - s₁.v)) -
          MonotoneOperator.resolvent B σ⁻¹ (σ⁻¹ • s₀.y + K s₁.x)) := by
      have h1 := pdsaAlgIter_y_succ A B K θ η τ σ x₀ y₀ m
      have h2 := pdsaAlgIter_z_succ A B K θ η τ σ x₀ y₀ m
      simpa only [h2] using h1
    rw [hv, hy, map_add, map_smul, map_add, map_smul]
    have hcoeff1 : τ * (η * σ) = η * (τ * σ) := by ring
    have hcoeff2 : τ * (η * σ * (θ / η)) = τ * σ * θ := by field_simp [hη]
    simp only [smul_add, smul_sub, smul_smul, hcoeff1, hcoeff2]
    abel

end FixedPointRepresentation

/-! ### Proposition 3.1: Extended Firm Nonexpansiveness of $T_P$ -/

section Proposition31

/-- Core algebraic identity behind Proposition 3.1 and Theorem 5.1: for any metric operator $P$
with $M = P^{-1}$ and any $\mathbf{z}, \bar{\mathbf{z}} \in \mathcal{H} \times \mathcal{G}$,
the sum of the monotonicity pairings for $\tau A$ and $\tau B$ equals
$\frac{1}{2}(\|\mathbf{z} - \bar{\mathbf{z}}\|_M^2 - \|T_P\mathbf{z} - T_P\bar{\mathbf{z}}\|_M^2
- \|(I - T_P)\mathbf{z} - (I - T_P)\bar{\mathbf{z}}\|_Q^2)$. -/
private lemma pdsaOp_monotone_pairing_identity (A : H → Set H) (B : G → Set G) (K : H →L[ℝ] G)
    (τ σ : ℝ) {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP) (z zBar : WithLp 2 (H × G)) :
    let γ := τ * σ
    let M := MonotoneOperator.metricInv hP
    let x := pdsaX A K τ σ z
    let xBar := pdsaX A K τ σ zBar
    let w := pdsaW A B K τ σ z
    let wBar := pdsaW A B K τ σ zBar
    let zP := pdsaOp A B K τ σ P z
    let zBarP := pdsaOp A B K τ σ P zBar
    ⟪x - xBar, (z.ofLp.1 - K.adjoint (γ • K z.ofLp.1 - z.ofLp.2) - x) -
        (zBar.ofLp.1 - K.adjoint (γ • K zBar.ofLp.1 - zBar.ofLp.2) - xBar)⟫_ℝ +
      ⟪w - wBar, (γ • (K z.ofLp.1 + K x) - z.ofLp.2 - γ • w) -
        (γ • (K zBar.ofLp.1 + K xBar) - zBar.ofLp.2 - γ • wBar)⟫_ℝ =
      (quadForm M (z - zBar) - quadForm M (zP - zBarP) -
        quadForm (qOp K γ P M) ((z - zP) - (zBar - zBarP))) / 2 := by
  intro γ M x xBar w wBar zP zBarP
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMsymm : ∀ p q : WithLp 2 (H × G), ⟪M p, q⟫_ℝ = ⟪p, M q⟫_ℝ := fun p q ↦ hM.inner_symm p q
  have hMadj : M.adjoint = M := adjoint_eq_self_of_isSymmetric hM.isSymmetric
  have hdiff : ∀ q : WithLp 2 (H × G),
      M (q - pdsaOp A B K τ σ P q) =
        WithLp.toLp 2 (q.ofLp.1 - pdsaX A K τ σ q,
          K (pdsaX A K τ σ q) - pdsaW A B K τ σ q) := by
    intro q
    have hsub : q - pdsaOp A B K τ σ P q =
        P (WithLp.toLp 2 (q.ofLp.1 - pdsaX A K τ σ q,
          K (pdsaX A K τ σ q) - pdsaW A B K τ σ q)) := by
      rw [pdsaOp_def]
      have hneg : -(WithLp.toLp 2 (pdsaX A K τ σ q - q.ofLp.1,
          pdsaW A B K τ σ q - K (pdsaX A K τ σ q))) =
          WithLp.toLp 2 (q.ofLp.1 - pdsaX A K τ σ q,
            K (pdsaX A K τ σ q) - pdsaW A B K τ σ q) := by
        apply WithLp.ofLp_injective; ext <;> simp
      rw [← hneg, map_neg]; abel
    rw [hsub, MonotoneOperator.metricInv_apply_metric]
  set Δz := z - zBar
  set ΔzP := zP - zBarP
  set d := (z - zP) - (zBar - zBarP)
  set a := (z.ofLp.1 - x) - (zBar.ofLp.1 - xBar)
  set b := (K x - w) - (K xBar - wBar)
  have hMd : M d = WithLp.toLp 2 (a, b) := by
    rw [show d = (z - zP) - (zBar - zBarP) from rfl, map_sub, hdiff z, hdiff zBar]
    apply WithLp.ofLp_injective; ext <;> rfl
  have hpol : 2 * ⟪M d, Δz⟫_ℝ = quadForm M d + quadForm M Δz - quadForm M ΔzP := by
    have h1 := two_mul_innerWeighted_sub_eq hM.isSymmetric (z - zBar) (zP - zBarP) 0
    simp only [sub_zero] at h1
    have hsub_eq : (z - zBar) - (zP - zBarP) = d := by dsimp only [d]; abel
    rw [hsub_eq, innerWeighted_apply, ← hMsymm] at h1
    exact h1
  have hQ : quadForm (qOp K γ P M) d =
      2 * ‖a‖ ^ 2 + 2 * γ * ⟪b, K a⟫_ℝ + 2 * γ * ‖b‖ ^ 2 - quadForm M d := by
    have h1 : quadForm (qOp K γ P M) d = quadForm (phiK K γ) (M d) - quadForm P (M d) := by
      simp only [quadForm_apply, qOp_apply, hMadj, sub_apply]
      rw [← hMsymm, inner_sub_right]
    have h2 : quadForm P (M d) = quadForm M d := by
      rw [quadForm_apply, quadForm_apply, MonotoneOperator.apply_metricInv hP, real_inner_comm]
    rw [h1, h2, hMd, quadForm_phiK]
  have hMd_inner : ⟪M d, Δz⟫_ℝ = ⟪a, z.ofLp.1 - zBar.ofLp.1⟫_ℝ + ⟪b, z.ofLp.2 - zBar.ofLp.2⟫_ℝ := by
    rw [hMd, WithLp.prod_inner_apply]
    rfl
  set Δx := x - xBar
  set Δv := z.ofLp.1 - zBar.ofLp.1
  set Δu := z.ofLp.2 - zBar.ofLp.2
  set Δw := w - wBar
  have hΔv : Δv = Δx + a := by dsimp only [Δv, Δx, a]; abel
  have hΔw : Δw = K Δx - b := by dsimp only [Δw, Δx, b]; rw [map_sub]; abel
  have hLHS1 :
      ⟪x - xBar, (z.ofLp.1 - K.adjoint (γ • K z.ofLp.1 - z.ofLp.2) - x) -
        (zBar.ofLp.1 - K.adjoint (γ • K zBar.ofLp.1 - zBar.ofLp.2) - xBar)⟫_ℝ =
      ⟪Δx, a⟫_ℝ - γ * ⟪K Δx, K Δv⟫_ℝ + ⟪K Δx, Δu⟫_ℝ := by
    have hr : (z.ofLp.1 - K.adjoint (γ • K z.ofLp.1 - z.ofLp.2) - x) -
        (zBar.ofLp.1 - K.adjoint (γ • K zBar.ofLp.1 - zBar.ofLp.2) - xBar) =
        a - K.adjoint (γ • K Δv - Δu) := by
      dsimp only [a, Δv, Δu]
      simp only [map_sub, map_smul, smul_sub]
      abel
    rw [hr, show x - xBar = Δx from rfl, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
    simp only [inner_sub_right, real_inner_smul_right]
    ring
  have hLHS2 :
      ⟪w - wBar, (γ • (K z.ofLp.1 + K x) - z.ofLp.2 - γ • w) -
        (γ • (K zBar.ofLp.1 + K xBar) - zBar.ofLp.2 - γ • wBar)⟫_ℝ =
      γ * ⟪Δw, K Δv + K Δx - Δw⟫_ℝ - ⟪Δw, Δu⟫_ℝ := by
    have hr : (γ • (K z.ofLp.1 + K x) - z.ofLp.2 - γ • w) -
        (γ • (K zBar.ofLp.1 + K xBar) - zBar.ofLp.2 - γ • wBar) =
        γ • (K Δv + K Δx - Δw) - Δu := by
      dsimp only [Δv, Δx, Δw, Δu]
      simp only [map_sub, smul_sub, smul_add]
      abel
    rw [hr, show w - wBar = Δw from rfl, inner_sub_right, real_inner_smul_right]
  rw [hLHS1, hLHS2]
  have hAterm : ⟪Δx, a⟫_ℝ = ⟪a, Δv⟫_ℝ - ‖a‖ ^ 2 := by
    rw [hΔv, inner_add_right, real_inner_comm a Δx, real_inner_self_eq_norm_sq]; ring
  have hUterm : ⟪K Δx, Δu⟫_ℝ - ⟪Δw, Δu⟫_ℝ = ⟪b, Δu⟫_ℝ := by
    rw [← inner_sub_left, hΔw, sub_sub_cancel]
  have hGterm : ⟪Δw, K Δv + K Δx - Δw⟫_ℝ - ⟪K Δx, K Δv⟫_ℝ = -⟪b, K a⟫_ℝ - ‖b‖ ^ 2 := by
    rw [hΔw, hΔv, map_add]
    have hr : K Δx + K a + K Δx - (K Δx - b) = K Δx + K a + b := by abel
    rw [hr]
    simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm b (K Δx)]
    ring
  have hGterm' : γ * (⟪Δw, K Δv + K Δx - Δw⟫_ℝ - ⟪K Δx, K Δv⟫_ℝ) =
      γ * (-⟪b, K a⟫_ℝ - ‖b‖ ^ 2) := congrArg (γ * ·) hGterm
  have h_all : ⟪Δx, a⟫_ℝ - γ * ⟪K Δx, K Δv⟫_ℝ + ⟪K Δx, Δu⟫_ℝ +
      (γ * ⟪Δw, K Δv + K Δx - Δw⟫_ℝ - ⟪Δw, Δu⟫_ℝ) =
      ⟪M d, Δz⟫_ℝ - ‖a‖ ^ 2 - γ * ⟪b, K a⟫_ℝ - γ * ‖b‖ ^ 2 := by
    rw [hMd_inner]
    linarith [hAterm, hUterm, hGterm']
  rw [h_all]
  linarith [hpol, hQ]

/-- Core descent inequality for $T_P$ (holds for any metric operator $P$, even when
$\Phi_K - P$ is only positive semidefinite or arbitrary symmetric). -/
theorem pdsaOp_quadForm_le_of_monotone {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP) (z zBar : WithLp 2 (H × G)) :
    let M := MonotoneOperator.metricInv hP
    quadForm M (pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar) ≤
      quadForm M (z - zBar) -
        quadForm (qOp K (τ * σ) P M)
          ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)) := by
  intro M
  set γ := τ * σ
  have hA_mem : ∀ q : WithLp 2 (H × G),
      τ⁻¹ • (q.ofLp.1 - K.adjoint (γ • K q.ofLp.1 - q.ofLp.2) - pdsaX A K τ σ q) ∈
        A (pdsaX A K τ σ q) := by
    intro q
    have h1 := hA.sub_resolvent_mem hτ (q.ofLp.1 - τ • K.adjoint (σ • K q.ofLp.1 - τ⁻¹ • q.ofLp.2))
    have harg : q.ofLp.1 - τ • K.adjoint (σ • K q.ofLp.1 - τ⁻¹ • q.ofLp.2) =
        q.ofLp.1 - K.adjoint (γ • K q.ofLp.1 - q.ofLp.2) := by
      congr 1
      rw [← map_smul, smul_sub, smul_smul, smul_inv_smul₀ hτ.ne']
    rwa [← pdsaX_def, harg] at h1
  have hB_mem : ∀ q : WithLp 2 (H × G),
      τ⁻¹ • (γ • (K q.ofLp.1 + K (pdsaX A K τ σ q)) - q.ofLp.2 - γ • pdsaW A B K τ σ q) ∈
        B (pdsaW A B K τ σ q) := by
    intro q
    have h1 := hB.sub_resolvent_mem (inv_pos.mpr hσ)
      (K q.ofLp.1 + K (pdsaX A K τ σ q) - γ⁻¹ • q.ofLp.2)
    rw [inv_inv] at h1
    have hcalc : σ • (K q.ofLp.1 + K (pdsaX A K τ σ q) - γ⁻¹ • q.ofLp.2 - pdsaW A B K τ σ q) =
        τ⁻¹ • (γ • (K q.ofLp.1 + K (pdsaX A K τ σ q)) - q.ofLp.2 - γ • pdsaW A B K τ σ q) := by
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
      have h1' : τ⁻¹ * γ = σ := by dsimp only [γ]; field_simp [hτ.ne']
      have h2' : σ * γ⁻¹ = τ⁻¹ := by dsimp only [γ]; field_simp [hτ.ne', hσ.ne']
      rw [h1', h2']
    rwa [← pdsaW_def, hcalc] at h1
  have hmonoA : 0 ≤ ⟪pdsaX A K τ σ z - pdsaX A K τ σ zBar,
      (z.ofLp.1 - K.adjoint (γ • K z.ofLp.1 - z.ofLp.2) - pdsaX A K τ σ z) -
        (zBar.ofLp.1 - K.adjoint (γ • K zBar.ofLp.1 - zBar.ofLp.2) - pdsaX A K τ σ zBar)⟫_ℝ := by
    have h := hA.isSetMonotone (hA_mem z) (hA_mem zBar)
    rw [← smul_sub, real_inner_smul_right] at h
    exact nonneg_of_mul_nonneg_right h (inv_pos.mpr hτ)
  have hmonoB : 0 ≤ ⟪pdsaW A B K τ σ z - pdsaW A B K τ σ zBar,
      (γ • (K z.ofLp.1 + K (pdsaX A K τ σ z)) - z.ofLp.2 - γ • pdsaW A B K τ σ z) -
        (γ • (K zBar.ofLp.1 + K (pdsaX A K τ σ zBar)) - zBar.ofLp.2 -
          γ • pdsaW A B K τ σ zBar)⟫_ℝ := by
    have h := hB.isSetMonotone (hB_mem z) (hB_mem zBar)
    rw [← smul_sub, real_inner_smul_right] at h
    exact nonneg_of_mul_nonneg_right h (inv_pos.mpr hτ)
  have hid := pdsaOp_monotone_pairing_identity A B K τ σ hP z zBar
  dsimp only at hid
  linarith

/-- Uniform-monotonicity refinement of Proposition 3.1 (used in Theorem 5.1, Equation `um-z`),
stated with the canonical `VariationalAnalysis.IsMonotoneWithModulus` carrier. -/
theorem pdsaOp_quadForm_le_of_uniformlyMonotone {A : H → Set H} {B : G → Set G}
    {φ : ℝ → ℝ≥0∞} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hA_unif : VariationalAnalysis.IsMonotoneWithModulus φ A)
    (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP) (z zBar : WithLp 2 (H × G)) :
    let M := MonotoneOperator.metricInv hP
    φ ‖pdsaX A K τ σ z - pdsaX A K τ σ zBar‖ ≠ ⊤ ∧
      quadForm M (pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar) +
        quadForm (qOp K (τ * σ) P M)
          ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)) +
        2 * τ * (φ ‖pdsaX A K τ σ z - pdsaX A K τ σ zBar‖).toReal ≤
      quadForm M (z - zBar) := by
  intro M
  set γ := τ * σ
  have hA_mem : ∀ q : WithLp 2 (H × G),
      τ⁻¹ • (q.ofLp.1 - K.adjoint (γ • K q.ofLp.1 - q.ofLp.2) - pdsaX A K τ σ q) ∈
        A (pdsaX A K τ σ q) := by
    intro q
    have h1 := hA.sub_resolvent_mem hτ (q.ofLp.1 - τ • K.adjoint (σ • K q.ofLp.1 - τ⁻¹ • q.ofLp.2))
    have harg : q.ofLp.1 - τ • K.adjoint (σ • K q.ofLp.1 - τ⁻¹ • q.ofLp.2) =
        q.ofLp.1 - K.adjoint (γ • K q.ofLp.1 - q.ofLp.2) := by
      congr 1; rw [← map_smul, smul_sub, smul_smul, smul_inv_smul₀ hτ.ne']
    rwa [← pdsaX_def, harg] at h1
  have hB_mem : ∀ q : WithLp 2 (H × G),
      τ⁻¹ • (γ • (K q.ofLp.1 + K (pdsaX A K τ σ q)) - q.ofLp.2 - γ • pdsaW A B K τ σ q) ∈
        B (pdsaW A B K τ σ q) := by
    intro q
    have h1 := hB.sub_resolvent_mem (inv_pos.mpr hσ)
      (K q.ofLp.1 + K (pdsaX A K τ σ q) - γ⁻¹ • q.ofLp.2)
    rw [inv_inv] at h1
    have hcalc : σ • (K q.ofLp.1 + K (pdsaX A K τ σ q) - γ⁻¹ • q.ofLp.2 - pdsaW A B K τ σ q) =
        τ⁻¹ • (γ • (K q.ofLp.1 + K (pdsaX A K τ σ q)) - q.ofLp.2 - γ • pdsaW A B K τ σ q) := by
      rw [smul_sub, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
      have h1' : τ⁻¹ * γ = σ := by dsimp only [γ]; field_simp [hτ.ne']
      have h2' : σ * γ⁻¹ = τ⁻¹ := by dsimp only [γ]; field_simp [hτ.ne', hσ.ne']
      rw [h1', h2']
    rwa [← pdsaW_def, hcalc] at h1
  have hU := hA_unif (hA_mem z) (hA_mem zBar)
  have hne_top : φ ‖pdsaX A K τ σ z - pdsaX A K τ σ zBar‖ ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hU
    exact EReal.coe_ne_top _ (top_le_iff.mp hU)
  have hU_real : (φ ‖pdsaX A K τ σ z - pdsaX A K τ σ zBar‖).toReal ≤
      ⟪pdsaX A K τ σ z - pdsaX A K τ σ zBar,
        τ⁻¹ • (z.ofLp.1 - K.adjoint (γ • K z.ofLp.1 - z.ofLp.2) - pdsaX A K τ σ z) -
          τ⁻¹ • (zBar.ofLp.1 - K.adjoint (γ • K zBar.ofLp.1 - zBar.ofLp.2) -
            pdsaX A K τ σ zBar)⟫_ℝ := by
    rwa [← EReal.coe_ennreal_toReal hne_top, EReal.coe_le_coe_iff] at hU
  rw [← smul_sub, real_inner_smul_right] at hU_real
  have hmonoA : τ * (φ ‖pdsaX A K τ σ z - pdsaX A K τ σ zBar‖).toReal ≤
      ⟪pdsaX A K τ σ z - pdsaX A K τ σ zBar,
        (z.ofLp.1 - K.adjoint (γ • K z.ofLp.1 - z.ofLp.2) - pdsaX A K τ σ z) -
          (zBar.ofLp.1 - K.adjoint (γ • K zBar.ofLp.1 - zBar.ofLp.2) - pdsaX A K τ σ zBar)⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hU_real hτ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul] at hmul
  have hmonoB : 0 ≤ ⟪pdsaW A B K τ σ z - pdsaW A B K τ σ zBar,
      (γ • (K z.ofLp.1 + K (pdsaX A K τ σ z)) - z.ofLp.2 - γ • pdsaW A B K τ σ z) -
        (γ • (K zBar.ofLp.1 + K (pdsaX A K τ σ zBar)) - zBar.ofLp.2 -
          γ • pdsaW A B K τ σ zBar)⟫_ℝ := by
    have h := hB.isSetMonotone (hB_mem z) (hB_mem zBar)
    rw [← smul_sub, real_inner_smul_right] at h
    exact nonneg_of_mul_nonneg_right h (inv_pos.mpr hτ)
  have hid := pdsaOp_monotone_pairing_identity A B K τ σ hP z zBar
  dsimp only at hid
  exact ⟨hne_top, by linarith⟩

/-- **Proposition 3.1 (`l:T_A ne`)**: if $P \in \mathcal{B}(\mathcal{H} \times \mathcal{G})$ is
self-adjoint and satisfies $0 \prec P \prec \Phi_K$ (both $P$ and $\Phi_K - P$ are metric
operators), then with $M := P^{-1}$ and $Q := M^*(\Phi_K - P)M$, we have $Q \succ 0$ and for all
$\mathbf{z}, \bar{\mathbf{z}} \in \mathcal{H} \times \mathcal{G}$,
$\|T_P(\mathbf{z}) - T_P(\bar{\mathbf{z}})\|_M^2 \le \|\mathbf{z} - \bar{\mathbf{z}}\|_M^2 -
\|(I - T_P)(\mathbf{z}) - (I - T_P)(\bar{\mathbf{z}})\|_Q^2$. -/
theorem prop_pdsaOp_extended_firmly_nonexpansive {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP lD uD : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP)
    (hDiff : MonotoneOperator.IsMetricOperator (phiK K (τ * σ) - P) lD uD) :
    let M := MonotoneOperator.metricInv hP
    let Q := qOp K (τ * σ) P M
    (∃ lQ uQ : ℝ, MonotoneOperator.IsMetricOperator Q lQ uQ) ∧
      ∀ z zBar : WithLp 2 (H × G),
        MonotoneOperator.metricNorm M (pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar) ^ 2 ≤
          MonotoneOperator.metricNorm M (z - zBar) ^ 2 -
            MonotoneOperator.metricNorm Q
              ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)) ^ 2 := by
  intro M Q
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  obtain ⟨lQ, uQ, hQ⟩ : ∃ lQ uQ : ℝ, MonotoneOperator.IsMetricOperator Q lQ uQ := by
    rw [show Q = M.adjoint.comp ((phiK K (τ * σ) - P).comp M) from qOp_def K (τ * σ) P M]
    exact exists_isMetricOperator_conj hM hDiff
  refine ⟨⟨lQ, uQ, hQ⟩, fun z zBar ↦ ?_⟩
  rw [← quadForm_eq_metricNorm_sq hM, ← quadForm_eq_metricNorm_sq hM,
    ← quadForm_eq_metricNorm_sq hQ]
  exact pdsaOp_quadForm_le_of_monotone hA hB K hτ hσ hP z zBar


/-- $M$-nonexpansiveness of $T_P$ whenever $\Phi_K - P$ is positive semidefinite (covers both
$0 \prec P \prec \Phi_K$ in Theorem 4.1 and the limiting case $Q \succeq 0$ in Theorem 5.1). -/
theorem metricNorm_pdsaOp_sub_le {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP)
    (hPsd : ∀ w : WithLp 2 (H × G), 0 ≤ quadForm (phiK K (τ * σ) - P) w)
    (z zBar : WithLp 2 (H × G)) :
    MonotoneOperator.metricNorm (MonotoneOperator.metricInv hP)
        (pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar) ≤
      MonotoneOperator.metricNorm (MonotoneOperator.metricInv hP) (z - zBar) := by
  set M := MonotoneOperator.metricInv hP
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMsymm : ∀ p q : WithLp 2 (H × G), ⟪M p, q⟫_ℝ = ⟪p, M q⟫_ℝ := fun p q ↦ hM.inner_symm p q
  have hMadj : M.adjoint = M := adjoint_eq_self_of_isSymmetric hM.isSymmetric
  have hQ_nn : 0 ≤ quadForm (qOp K (τ * σ) P M)
      ((z - pdsaOp A B K τ σ P z) - (zBar - pdsaOp A B K τ σ P zBar)) := by
    simp only [quadForm_apply, qOp_apply, hMadj]
    rw [← hMsymm]
    simpa only [quadForm_apply] using hPsd _
  have hsq : MonotoneOperator.metricNorm M (pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar) ^ 2 ≤
      MonotoneOperator.metricNorm M (z - zBar) ^ 2 := by
    rw [← quadForm_eq_metricNorm_sq hM, ← quadForm_eq_metricNorm_sq hM]
    linarith [pdsaOp_quadForm_le_of_monotone hA hB K hτ hσ hP z zBar]
  nlinarith [MonotoneOperator.metricNorm_nonneg M (pdsaOp A B K τ σ P z - pdsaOp A B K τ σ P zBar),
    MonotoneOperator.metricNorm_nonneg M (z - zBar)]

end Proposition31

end Papers.arxiv_2510_00437
