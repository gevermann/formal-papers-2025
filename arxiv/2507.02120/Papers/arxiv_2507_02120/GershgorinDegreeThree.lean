module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Dick den Hertog,
   Thodoris Koukouvinos, "A novel exact approach to polynomial optimization", arXiv:2507.02120,
   https://arxiv.org/abs/2507.02120v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02120.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gershgorin Linearized Reformulation for Degree-3 Polynomial Optimization

Appendix A (`\label{thm:gersh_degree3}`) of Dimitris Bertsimas, Dick den Hertog, and Thodoris
Koukouvinos, *"A novel exact approach to polynomial optimization"* (`arXiv:2507.02120`), proved
under standard Lean axioms: strong conic duality between
$\sup_{\boldsymbol{Z} \in \mathcal{Z}_2} g_3(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{Z})$
and `(21a)–(21p)`, and optimality equivalence on $\overline{\mathcal{X}}$.

## Main declarations

- `GershgorinEqData`, `GershgorinCutData`, `GershgorinVar`, `gershgorinZ2`, `gershgorinRptObj3`,
  `gershgorinDualObj`, `GershgorinDualFeasible`, `gershgorin_reformulation_degree3` (in
  `Papers.«arxiv-2507.02120»`), matching `RPT_paper1.tex`,
  Appendix A (`\label{thm:gersh_degree3}`).
-/

public section

namespace Papers.arxiv_2507_02120

open Matrix

/-! ### Appendix A: Gershgorin linearized reformulation for degree 3 -/

/-- Equality-constraint coefficient data matching the polynomial coefficients of $p_3$ in
$\mathcal{Z}_1$ and $\mathcal{Z}_2$ (Section 2.2 and Appendix A). -/
structure GershgorinEqData (n m : ℕ) where
  /-- Equality matrix $A^j_i$. -/ A : Fin m → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Equality matrix $B^j_i$. -/ B : Fin m → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Equality matrix $\Xi^j$. -/ Xi : Fin m → Matrix (Fin n) (Fin n) ℝ
  /-- Equality vector $c^j_i$. -/ c : Fin m → Fin n → Fin n → ℝ
  /-- Equality vector $d^j_i$. -/ d : Fin m → Fin n → Fin n → ℝ
  /-- Equality vector $\omega^j$. -/ omega : Fin m → Fin n → ℝ
  /-- Equality coefficient $\mu^j_i$. -/ mu : Fin m → Fin n → ℝ
  /-- Equality coefficient $\nu^j_i$. -/ nu : Fin m → Fin n → ℝ
  /-- Equality scalar $\gamma^j$. -/ gamma : Fin m → ℝ
  /-- Equality right-hand side $s_j$. -/ s : Fin m → ℝ

/-- Linear inequality data encoding the Gershgorin diagonal-dominance linearization
constraints in Appendix A (`\label{thm:gersh_degree3}`). -/
structure GershgorinCutData (n m₂ : ℕ) where
  /-- Inequality matrix $\hat{A}^j_i$. -/ Ahat : Fin m₂ → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Inequality matrix $\hat{B}^j_i$. -/ Bhat : Fin m₂ → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Gershgorin matrix $H^j_i$. -/ H : Fin m₂ → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Gershgorin matrix $G^j_i$. -/ G : Fin m₂ → Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Gershgorin matrix $\Psi^j$. -/ Psi : Fin m₂ → Matrix (Fin n) (Fin n) ℝ
  /-- Inequality matrix $\hat{\Xi}^j$. -/ Xihat : Fin m₂ → Matrix (Fin n) (Fin n) ℝ
  /-- Inequality vector $\hat{c}^j_i$. -/ chat : Fin m₂ → Fin n → Fin n → ℝ
  /-- Inequality vector $\hat{d}^j_i$. -/ dhat : Fin m₂ → Fin n → Fin n → ℝ
  /-- Inequality vector $\hat{\omega}^j$. -/ omegahat : Fin m₂ → Fin n → ℝ
  /-- Inequality coefficient $\hat{\mu}^j_i$. -/ muhat : Fin m₂ → Fin n → ℝ
  /-- Inequality coefficient $\hat{\nu}^j_i$. -/ nuhat : Fin m₂ → Fin n → ℝ
  /-- Inequality scalar $\hat{\gamma}^j$. -/ gammahat : Fin m₂ → ℝ
  /-- Inequality right-hand side $s^2_j$. -/ s₂ : Fin m₂ → ℝ

/-- Variables $Z = (P^i, Q^i, P', T^i, S^i, T', r^i, f^i, r', w^i, g^i, w')$ of the Gershgorin
uncertainty set $\mathcal{Z}_2$ in Appendix A. -/
structure GershgorinVar (n : ℕ) where
  /-- Quadratic variable $P^i$. -/ P : Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Quadratic variable $Q^i$. -/ Q : Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Quadratic variable $P'$. -/ P' : Matrix (Fin n) (Fin n) ℝ
  /-- Gershgorin slack matrix $T^i$. -/ T : Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Gershgorin slack matrix $S^i$. -/ S : Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- Gershgorin slack matrix $T'$. -/ T' : Matrix (Fin n) (Fin n) ℝ
  /-- Linear variable $r^i$. -/ r : Fin n → Fin n → ℝ
  /-- Linear variable $f^i$. -/ f : Fin n → Fin n → ℝ
  /-- Linear variable $r'$. -/ r' : Fin n → ℝ
  /-- Scalar variable $w^i$. -/ w : Fin n → ℝ
  /-- Scalar variable $g^i$. -/ g : Fin n → ℝ
  /-- Scalar variable $w'$. -/ w' : ℝ

/-- Entrywise Frobenius inner product $\sum_{a,b} M_{ab} N_{ab}$ of two real $n \times n$
matrices. -/
def frobInner {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, M a b * N a b

/-- Definitional expansion of `frobInner`. -/
lemma frobInner_def {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    frobInner M N = ∑ a : Fin n, ∑ b : Fin n, M a b * N a b := by unfold frobInner; rfl

private lemma frobInner_comm {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    frobInner M N = frobInner N M := by simp only [frobInner_def, mul_comm]

private lemma trace_mul_eq_frobInner_of_isSymm {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) : (M * N).trace = frobInner M N := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, frobInner_def]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hM.apply b a]

/-- Left-hand side of the $j$-th linear equality constraint in $\mathcal{Z}_2$. -/
def gershgorinEqLhs {n m : ℕ} (data : GershgorinEqData n m) (Z : GershgorinVar n)
    (j : Fin m) : ℝ :=
  (∑ i : Fin n, (frobInner (data.A j i) (Z.P i) + frobInner (data.B j i) (Z.Q i) +
    dotProduct (data.c j i) (Z.r i) + dotProduct (data.d j i) (Z.f i) +
    data.mu j i * Z.w i + data.nu j i * Z.g i)) +
  frobInner (data.Xi j) Z.P' + dotProduct (data.omega j) Z.r' + data.gamma j * Z.w'

/-- Definitional expansion of `gershgorinEqLhs`. -/
lemma gershgorinEqLhs_def {n m : ℕ} (data : GershgorinEqData n m) (Z : GershgorinVar n)
    (j : Fin m) :
    gershgorinEqLhs data Z j =
      (∑ i : Fin n, (frobInner (data.A j i) (Z.P i) + frobInner (data.B j i) (Z.Q i) +
        dotProduct (data.c j i) (Z.r i) + dotProduct (data.d j i) (Z.f i) +
        data.mu j i * Z.w i + data.nu j i * Z.g i)) +
      frobInner (data.Xi j) Z.P' + dotProduct (data.omega j) Z.r' + data.gamma j * Z.w' := by
  unfold gershgorinEqLhs; rfl

/-- Left-hand side of the $j$-th Gershgorin linearization inequality in $\mathcal{Z}_2$. -/
def gershgorinIneqLhs {n m₂ : ℕ} (cut : GershgorinCutData n m₂) (Z : GershgorinVar n)
    (j : Fin m₂) : ℝ :=
  (∑ i : Fin n, (frobInner (cut.Ahat j i) (Z.P i) + frobInner (cut.Bhat j i) (Z.Q i) +
    frobInner (cut.H j i) (Z.T i) + frobInner (cut.G j i) (Z.S i) +
    dotProduct (cut.chat j i) (Z.r i) + dotProduct (cut.dhat j i) (Z.f i) +
    cut.muhat j i * Z.w i + cut.nuhat j i * Z.g i)) +
  frobInner (cut.Psi j) Z.T' + frobInner (cut.Xihat j) Z.P' +
  dotProduct (cut.omegahat j) Z.r' + cut.gammahat j * Z.w'

/-- Definitional expansion of `gershgorinIneqLhs`. -/
lemma gershgorinIneqLhs_def {n m₂ : ℕ} (cut : GershgorinCutData n m₂) (Z : GershgorinVar n)
    (j : Fin m₂) :
    gershgorinIneqLhs cut Z j =
      (∑ i : Fin n, (frobInner (cut.Ahat j i) (Z.P i) + frobInner (cut.Bhat j i) (Z.Q i) +
        frobInner (cut.H j i) (Z.T i) + frobInner (cut.G j i) (Z.S i) +
        dotProduct (cut.chat j i) (Z.r i) + dotProduct (cut.dhat j i) (Z.f i) +
        cut.muhat j i * Z.w i + cut.nuhat j i * Z.g i)) +
      frobInner (cut.Psi j) Z.T' + frobInner (cut.Xihat j) Z.P' +
      dotProduct (cut.omegahat j) Z.r' + cut.gammahat j * Z.w' := by
  unfold gershgorinIneqLhs; rfl

/-- Gershgorin linearized polyhedral feasible set $\mathcal{Z}_2$ in Appendix A. -/
def gershgorinZ2 {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) : Set (GershgorinVar n) :=
  {Z | (∀ j : Fin m, gershgorinEqLhs data Z j = data.s j) ∧
       (∀ j : Fin m₂, gershgorinIneqLhs cut Z j ≤ cut.s₂ j)}

/-- Definitional expansion of `gershgorinZ2`. -/
lemma gershgorinZ2_def {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) :
    gershgorinZ2 data cut =
      {Z | (∀ j : Fin m, gershgorinEqLhs data Z j = data.s j) ∧
           (∀ j : Fin m₂, gershgorinIneqLhs cut Z j ≤ cut.s₂ j)} := by unfold gershgorinZ2; rfl

/-- Perspective-linearized degree-3 RPT objective $g_3(x, U, Z)$ for `GershgorinVar`. -/
noncomputable def gershgorinRptObj3 {n : ℕ} (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Z : GershgorinVar n) : ℝ :=
  (∑ i : Fin n, ((x i)⁻¹ * dotProduct (U i) (Z.P i *ᵥ U i) + dotProduct (U i) (Z.r i) +
    Z.w i * x i + (1 - x i)⁻¹ * dotProduct (x - U i) (Z.Q i *ᵥ (x - U i)) +
    dotProduct (x - U i) (Z.f i) + (1 - x i) * Z.g i)) +
  dotProduct x (Z.P' *ᵥ x) + dotProduct x Z.r' + Z.w'

/-- Definitional expansion of `gershgorinRptObj3`. -/
lemma gershgorinRptObj3_def {n : ℕ} (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Z : GershgorinVar n) :
    gershgorinRptObj3 x U Z =
      (∑ i : Fin n, ((x i)⁻¹ * dotProduct (U i) (Z.P i *ᵥ U i) + dotProduct (U i) (Z.r i) +
        Z.w i * x i + (1 - x i)⁻¹ * dotProduct (x - U i) (Z.Q i *ᵥ (x - U i)) +
        dotProduct (x - U i) (Z.f i) + (1 - x i) * Z.g i)) +
      dotProduct x (Z.P' *ᵥ x) + dotProduct x Z.r' + Z.w' := by unfold gershgorinRptObj3; rfl

/-- Dual objective $\sum_{j=1}^{m_2} \theta_j s^2_j - \sum_{j=1}^m \lambda_j s_j$ of `(21)`. -/
def gershgorinDualObj {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) (lam : Fin m → ℝ) (theta : Fin m₂ → ℝ) : ℝ :=
  (∑ j : Fin m₂, theta j * cut.s₂ j) - ∑ j : Fin m, lam j * data.s j

/-- Definitional expansion of `gershgorinDualObj`. -/
lemma gershgorinDualObj_def {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) (lam : Fin m → ℝ) (theta : Fin m₂ → ℝ) :
    gershgorinDualObj data cut lam theta =
      (∑ j : Fin m₂, theta j * cut.s₂ j) - ∑ j : Fin m, lam j * data.s j := by
  unfold gershgorinDualObj; rfl

/-- Feasibility constraints `(21a)`–`(21p)` for the Gershgorin degree-3 reformulation `(21)`. -/
structure GershgorinDualFeasible {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) (Xbar : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)))
    (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Y R : Fin n → Matrix (Fin n) (Fin n) ℝ) (Y' : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin m → ℝ) (theta : Fin m₂ → ℝ) : Prop where
  eq_Y : ∀ i,
    Y i + (∑ j : Fin m, lam j • data.A j i) - (∑ j : Fin m₂, theta j • cut.Ahat j i) = 0
  eq_R : ∀ i,
    R i + (∑ j : Fin m, lam j • data.B j i) - (∑ j : Fin m₂, theta j • cut.Bhat j i) = 0
  eq_Y' : Y' + (∑ j : Fin m, lam j • data.Xi j) - (∑ j : Fin m₂, theta j • cut.Xihat j) = 0
  eq_U : ∀ i, U i + (∑ j : Fin m, lam j • data.c j i) - (∑ j : Fin m₂, theta j • cut.chat j i) = 0
  eq_xU : ∀ i,
    (x - U i) + (∑ j : Fin m, lam j • data.d j i) - (∑ j : Fin m₂, theta j • cut.dhat j i) = 0
  eq_x : x + (∑ j : Fin m, lam j • data.omega j) - (∑ j : Fin m₂, theta j • cut.omegahat j) = 0
  eq_xi : ∀ i,
    x i + (∑ j : Fin m, lam j * data.mu j i) - (∑ j : Fin m₂, theta j * cut.muhat j i) = 0
  eq_one_sub_xi : ∀ i,
    (1 - x i) + (∑ j : Fin m, lam j * data.nu j i) - (∑ j : Fin m₂, theta j * cut.nuhat j i) = 0
  eq_one : 1 + (∑ j : Fin m, lam j * data.gamma j) - (∑ j : Fin m₂, theta j * cut.gammahat j) = 0
  eq_H : ∀ i : Fin n, (∑ j : Fin m₂, theta j • cut.H j i) = 0
  eq_G : ∀ i : Fin n, (∑ j : Fin m₂, theta j • cut.G j i) = 0
  eq_Psi : (∑ j : Fin m₂, theta j • cut.Psi j) = 0
  lmi_Y : ∀ i : Fin n, (arrowBlock (Y i) (U i) (x i)).PosSemidef
  lmi_R : ∀ i : Fin n, (arrowBlock (R i) (x - U i) (1 - x i)).PosSemidef
  lmi_Y' : (arrowBlock Y' x 1).PosSemidef
  mem_Xbar : (x, U) ∈ Xbar
  theta_nonneg : ∀ j : Fin m₂, 0 ≤ theta j

/-- Flat finite coordinate type for `GershgorinVar n` used to embed $\mathcal{Z}_2$ into a
finite-dimensional real Hilbert space. -/
abbrev GershgorinIdx (n : ℕ) : Type :=
  (Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕
  (Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕
  (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Unit

private def varToEuclidean {n : ℕ} (Z : GershgorinVar n) :
    EuclideanSpace ℝ (GershgorinIdx n) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | .inl (i, a, b) => Z.P i a b
    | .inr (.inl (i, a, b)) => Z.Q i a b
    | .inr (.inr (.inl (a, b))) => Z.P' a b
    | .inr (.inr (.inr (.inl (i, a, b)))) => Z.T i a b
    | .inr (.inr (.inr (.inr (.inl (i, a, b))))) => Z.S i a b
    | .inr (.inr (.inr (.inr (.inr (.inl (a, b)))))) => Z.T' a b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, a))))))) => Z.r i a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, a)))))))) => Z.f i a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) => Z.r' a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))) => Z.w i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))) => Z.g i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))) => Z.w'

private def euclideanToVar {n : ℕ} (v : EuclideanSpace ℝ (GershgorinIdx n)) :
    GershgorinVar n :=
  { P := fun i ↦ Matrix.of fun a b ↦ v.ofLp (.inl (i, a, b)),
    Q := fun i ↦ Matrix.of fun a b ↦ v.ofLp (.inr (.inl (i, a, b))),
    P' := Matrix.of fun a b ↦ v.ofLp (.inr (.inr (.inl (a, b)))),
    T := fun i ↦ Matrix.of fun a b ↦ v.ofLp (.inr (.inr (.inr (.inl (i, a, b))))),
    S := fun i ↦ Matrix.of fun a b ↦ v.ofLp (.inr (.inr (.inr (.inr (.inl (i, a, b)))))),
    T' := Matrix.of fun a b ↦ v.ofLp (.inr (.inr (.inr (.inr (.inr (.inl (a, b))))))),
    r := fun i a ↦ v.ofLp (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, a)))))))),
    f := fun i a ↦ v.ofLp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (i, a))))))))),
    r' := fun a ↦ v.ofLp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))))),
    w := fun i ↦ v.ofLp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))),
    g := fun i ↦
      v.ofLp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))))),
    w' :=
      v.ofLp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))))) }

private lemma euclideanToVar_varToEuclidean {n : ℕ} (Z : GershgorinVar n) :
    euclideanToVar (varToEuclidean Z) = Z := by cases Z; rfl

private lemma varToEuclidean_euclideanToVar {n : ℕ}
    (v : EuclideanSpace ℝ (GershgorinIdx n)) :
    varToEuclidean (euclideanToVar v) = v := by
  ext idx; rcases idx with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ |
    ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | _ | ⟨⟩ <;> rfl

private lemma inner_varToEuclidean {n : ℕ} (Z₁ Z₂ : GershgorinVar n) :
    inner ℝ (varToEuclidean Z₁) (varToEuclidean Z₂) =
      (∑ i : Fin n,
        (frobInner (Z₁.P i) (Z₂.P i) + frobInner (Z₁.Q i) (Z₂.Q i) +
          frobInner (Z₁.T i) (Z₂.T i) + frobInner (Z₁.S i) (Z₂.S i) +
          dotProduct (Z₁.r i) (Z₂.r i) + dotProduct (Z₁.f i) (Z₂.f i) +
          Z₁.w i * Z₂.w i + Z₁.g i * Z₂.g i)) +
      frobInner Z₁.P' Z₂.P' + frobInner Z₁.T' Z₂.T' +
      dotProduct Z₁.r' Z₂.r' + Z₁.w' * Z₂.w' := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, varToEuclidean,
    frobInner_def, dotProduct, Finset.sum_add_distrib]
  simp_rw [mul_comm (Z₂.P _ _ _), mul_comm (Z₂.Q _ _ _), mul_comm (Z₂.P' _ _),
    mul_comm (Z₂.T _ _ _), mul_comm (Z₂.S _ _ _), mul_comm (Z₂.T' _ _), mul_comm (Z₂.r _ _),
    mul_comm (Z₂.f _ _), mul_comm (Z₂.r' _), mul_comm (Z₂.w _), mul_comm (Z₂.g _)]; ring

private lemma dotProduct_vecMulVec_mulVec_eq_frobInner {n : ℕ} (u : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    dotProduct u (M *ᵥ u) = frobInner (Matrix.vecMulVec u u) M := by
  simp only [dotProduct, mulVec, frobInner_def, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private noncomputable def gershgorinConicOp {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) :
    WithLp 2 (EuclideanSpace ℝ (GershgorinIdx n) × EuclideanSpace ℝ (Fin m₂)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + m₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun k : Fin (m + m₂) ↦
        Sum.elim (fun j ↦ gershgorinEqLhs data (euclideanToVar z.fst) j)
          (fun j ↦ gershgorinIneqLhs cut (euclideanToVar z.fst) j + z.snd.ofLp j)
          (finSumFinEquiv.symm k))
      map_add' := fun z₁ z₂ ↦ by
        have hfst : (z₁ + z₂).fst = z₁.fst + z₂.fst := rfl
        have hsnd : (z₁ + z₂).snd = z₁.snd + z₂.snd := rfl
        ext k; rcases h : finSumFinEquiv.symm k with j | j
        · simp only [h, Sum.elim_inl, gershgorinEqLhs_def, frobInner_def, dotProduct,
            euclideanToVar, Matrix.of_apply, hfst, PiLp.add_apply, mul_add,
            Finset.sum_add_distrib]; ring
        · simp only [h, Sum.elim_inr, gershgorinIneqLhs_def, frobInner_def, dotProduct,
            euclideanToVar, Matrix.of_apply, hfst, hsnd, PiLp.add_apply, mul_add,
            Finset.sum_add_distrib]; ring
      map_smul' := fun r z ↦ by
        have hfst : (r • z).fst = r • z.fst := rfl
        have hsnd : (r • z).snd = r • z.snd := rfl
        have hmul : ∀ a b : ℝ, a * (r * b) = r * (a * b) := fun a b ↦ by ring
        ext k; rcases h : finSumFinEquiv.symm k with j | j
        · simp only [h, Sum.elim_inl, gershgorinEqLhs_def, frobInner_def, dotProduct,
            euclideanToVar, Matrix.of_apply, hfst, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, mul_add, Finset.mul_sum, hmul]
        · simp only [h, Sum.elim_inr, gershgorinIneqLhs_def, frobInner_def, dotProduct,
            euclideanToVar, Matrix.of_apply, hfst, hsnd, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, mul_add, Finset.mul_sum, hmul] }

private noncomputable def gershgorinObjVar {n : ℕ} (x : Fin n → ℝ)
    (U : Fin n → Fin n → ℝ) : GershgorinVar n :=
  { P := fun i ↦ (x i)⁻¹ • Matrix.vecMulVec (U i) (U i),
    Q := fun i ↦ (1 - x i)⁻¹ • Matrix.vecMulVec (x - U i) (x - U i),
    P' := Matrix.vecMulVec x x, T := 0, S := 0, T' := 0,
    r := U, f := fun i ↦ x - U i, r' := x, w := x, g := fun i ↦ 1 - x i, w' := 1 }

private lemma frobInner_smul_left {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma inner_gershgorinObjVar {n : ℕ} (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Z : GershgorinVar n) :
    inner ℝ (varToEuclidean (gershgorinObjVar x U)) (varToEuclidean Z) =
      gershgorinRptObj3 x U Z := by
  rw [inner_varToEuclidean]
  have hfrob_zero : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      frobInner (0 : Matrix (Fin n) (Fin n) ℝ) B = 0 := fun _ ↦ by simp [frobInner_def]
  simp only [gershgorinObjVar, Pi.zero_apply, frobInner_smul_left, hfrob_zero, add_zero,
    gershgorinRptObj3_def, dotProduct_vecMulVec_mulVec_eq_frobInner, one_mul, add_left_inj]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma frobInner_sum_left {n k : ℕ} (w : Fin k → ℝ)
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (∑ j : Fin k, w j • M j) X = ∑ j : Fin k, w j * frobInner (M j) X := by
  simp only [frobInner_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  have h1 : ∀ a : Fin n, (∑ b : Fin n, ∑ j : Fin k, w j * M j a b * X a b) =
      ∑ j : Fin k, ∑ b : Fin n, w j * (M j a b * X a b) := fun a ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [h1]; exact Finset.sum_comm

private lemma dotProduct_sum_left {n k : ℕ} (w : Fin k → ℝ) (v : Fin k → Fin n → ℝ)
    (r : Fin n → ℝ) :
    dotProduct (∑ j : Fin k, w j • v j) r = ∑ j : Fin k, w j * dotProduct (v j) r := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma sum_comm_fin (a b : ℕ) (f : Fin a → Fin b → ℝ) :
    (∑ j, ∑ i, f j i) = ∑ i, ∑ j, f j i := Finset.sum_comm

private lemma stationarity_iff_inner_zero {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (lam : Fin m → ℝ) (theta : Fin m₂ → ℝ) :
    (∀ Z : GershgorinVar n,
      gershgorinRptObj3 x U Z + (∑ j : Fin m, lam j * gershgorinEqLhs data Z j) -
        (∑ j : Fin m₂, theta j * gershgorinIneqLhs cut Z j) = 0) ↔
    (∀ i : Fin n,
      (x i)⁻¹ • Matrix.vecMulVec (U i) (U i) + (∑ j : Fin m, lam j • data.A j i) -
        (∑ j : Fin m₂, theta j • cut.Ahat j i) = 0) ∧
    (∀ i : Fin n,
      (1 - x i)⁻¹ • Matrix.vecMulVec (x - U i) (x - U i) +
        (∑ j : Fin m, lam j • data.B j i) - (∑ j : Fin m₂, theta j • cut.Bhat j i) = 0) ∧
    (Matrix.vecMulVec x x + (∑ j : Fin m, lam j • data.Xi j) -
      (∑ j : Fin m₂, theta j • cut.Xihat j) = 0) ∧
    (∀ i : Fin n,
      U i + (∑ j : Fin m, lam j • data.c j i) - (∑ j : Fin m₂, theta j • cut.chat j i) = 0) ∧
    (∀ i : Fin n,
      (x - U i) + (∑ j : Fin m, lam j • data.d j i) -
        (∑ j : Fin m₂, theta j • cut.dhat j i) = 0) ∧
    (x + (∑ j : Fin m, lam j • data.omega j) - (∑ j : Fin m₂, theta j • cut.omegahat j) = 0) ∧
    (∀ i : Fin n,
      x i + (∑ j : Fin m, lam j * data.mu j i) - (∑ j : Fin m₂, theta j * cut.muhat j i) = 0) ∧
    (∀ i : Fin n,
      (1 - x i) + (∑ j : Fin m, lam j * data.nu j i) -
        (∑ j : Fin m₂, theta j * cut.nuhat j i) = 0) ∧
    (1 + (∑ j : Fin m, lam j * data.gamma j) - (∑ j : Fin m₂, theta j * cut.gammahat j) = 0) ∧
    (∀ i : Fin n, (∑ j : Fin m₂, theta j • cut.H j i) = 0) ∧
    (∀ i : Fin n, (∑ j : Fin m₂, theta j • cut.G j i) = 0) ∧
    ((∑ j : Fin m₂, theta j • cut.Psi j) = 0) := by
  have hfrob_sub : ∀ A B C X : Matrix (Fin n) (Fin n) ℝ,
      frobInner (A + B - C) X = frobInner A X + frobInner B X - frobInner C X := fun _ _ _ _ ↦ by
    simp only [frobInner_def, Matrix.add_apply, Matrix.sub_apply, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hfrob_neg : ∀ A X : Matrix (Fin n) (Fin n) ℝ, frobInner (-A) X = -frobInner A X :=
    fun _ _ ↦ by simp only [frobInner_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hdot_sub : ∀ u v w r : Fin n → ℝ,
      dotProduct (u + v - w) r = dotProduct u r + dotProduct v r - dotProduct w r :=
    fun _ _ _ _ ↦ by
      simp only [dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hlin : ∀ Z : GershgorinVar n,
      gershgorinRptObj3 x U Z + (∑ j : Fin m, lam j * gershgorinEqLhs data Z j) -
        (∑ j : Fin m₂, theta j * gershgorinIneqLhs cut Z j) =
      (∑ i : Fin n,
        (frobInner ((x i)⁻¹ • Matrix.vecMulVec (U i) (U i) + (∑ j, lam j • data.A j i) -
            (∑ j, theta j • cut.Ahat j i)) (Z.P i) +
          frobInner ((1 - x i)⁻¹ • Matrix.vecMulVec (x - U i) (x - U i) +
            (∑ j, lam j • data.B j i) - (∑ j, theta j • cut.Bhat j i)) (Z.Q i) +
          frobInner (-(∑ j, theta j • cut.H j i)) (Z.T i) +
          frobInner (-(∑ j, theta j • cut.G j i)) (Z.S i) +
          dotProduct (U i + (∑ j, lam j • data.c j i) - (∑ j, theta j • cut.chat j i)) (Z.r i) +
          dotProduct ((x - U i) + (∑ j, lam j • data.d j i) -
            (∑ j, theta j • cut.dhat j i)) (Z.f i) +
          (x i + (∑ j, lam j * data.mu j i) - (∑ j, theta j * cut.muhat j i)) * Z.w i +
          ((1 - x i) + (∑ j, lam j * data.nu j i) -
            (∑ j, theta j * cut.nuhat j i)) * Z.g i)) +
      frobInner (Matrix.vecMulVec x x + (∑ j, lam j • data.Xi j) -
        (∑ j, theta j • cut.Xihat j)) Z.P' +
      frobInner (-(∑ j, theta j • cut.Psi j)) Z.T' +
      dotProduct (x + (∑ j, lam j • data.omega j) - (∑ j, theta j • cut.omegahat j)) Z.r' +
      (1 + (∑ j, lam j * data.gamma j) - (∑ j, theta j * cut.gammahat j)) * Z.w' := by
    intro Z
    have hzw : (∑ i : Fin n, Z.w i * x i) = ∑ i : Fin n, x i * Z.w i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [hfrob_sub, hfrob_neg, frobInner_smul_left, frobInner_sum_left, hdot_sub,
      dotProduct_sum_left, gershgorinRptObj3_def, gershgorinEqLhs_def, gershgorinIneqLhs_def,
      dotProduct_vecMulVec_mulVec_eq_frobInner, sub_mul, add_mul, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_mul, mul_assoc]
    rw [hzw]; simp_rw [sum_comm_fin m n, sum_comm_fin m₂ n]; ring
  let z0 : GershgorinVar n := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let d3 (i a b : Fin n) : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i' ↦ Matrix.of fun a' b' ↦
    if i' = i then if a' = a then if b' = b then 1 else 0 else 0 else 0
  let d2 (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a' b' ↦ if a' = a then if b' = b then 1 else 0 else 0
  let dv (i a : Fin n) : Fin n → Fin n → ℝ :=
    fun i' a' ↦ if i' = i then if a' = a then 1 else 0 else 0
  let d1 (a : Fin n) : Fin n → ℝ := fun a' ↦ if a' = a then 1 else 0
  constructor
  · intro hall; have h := fun Z ↦ (hlin Z).symm.trans (hall Z)
    refine ⟨
      fun i ↦ by
        ext a b; simpa [z0, d3, frobInner_def, Matrix.of_apply] using h { z0 with P := d3 i a b },
      fun i ↦ by
        ext a b; simpa [z0, d3, frobInner_def, Matrix.of_apply] using h { z0 with Q := d3 i a b },
      by ext a b; simpa [z0, d2, frobInner_def, Matrix.of_apply] using h { z0 with P' := d2 a b },
      fun i ↦ by ext a; simpa [z0, dv, dotProduct, frobInner_def] using h { z0 with r := dv i a },
      fun i ↦ by ext a; simpa [z0, dv, dotProduct, frobInner_def] using h { z0 with f := dv i a },
      by ext a; simpa [z0, d1, dotProduct, frobInner_def] using h { z0 with r' := d1 a },
      fun i ↦ by simpa [z0, d1, frobInner_def] using h { z0 with w := d1 i },
      fun i ↦ by simpa [z0, d1, frobInner_def] using h { z0 with g := d1 i },
      by simpa [z0, frobInner_def] using h { z0 with w' := 1 },
      fun i ↦ by
        ext a b; simpa [z0, d3, frobInner_def, Matrix.of_apply, neg_eq_zero] using
          h { z0 with T := d3 i a b },
      fun i ↦ by
        ext a b; simpa [z0, d3, frobInner_def, Matrix.of_apply, neg_eq_zero] using
          h { z0 with S := d3 i a b },
      by
        ext a b; simpa [z0, d2, frobInner_def, Matrix.of_apply, neg_eq_zero] using
          h { z0 with T' := d2 a b }⟩
  · rintro ⟨hA, hB, hXi, hc, hd, hom, hmu, hnu, hga, hH, hG, hPsi⟩ Z
    rw [hlin]; simp only [hA, hB, hXi, hc, hd, hom, hmu, hnu, hga, hH, hG, hPsi, neg_zero,
      frobInner_def, dotProduct, Matrix.zero_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]

private lemma sum_theta_frobInner_eq_zero {n m₂ : ℕ} {theta : Fin m₂ → ℝ}
    {M : Fin m₂ → Matrix (Fin n) (Fin n) ℝ} (h : ∑ j : Fin m₂, theta j • M j = 0)
    (X : Matrix (Fin n) (Fin n) ℝ) : ∑ j : Fin m₂, theta j * frobInner (M j) X = 0 := by
  rw [← frobInner_sum_left, h]; simp [frobInner_def]

private lemma frobInner_sub_sum_left {n m m₂ : ℕ} (Ahat : Fin m₂ → Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (theta : Fin m₂ → ℝ) (lam : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    frobInner ((∑ j : Fin m₂, theta j • Ahat j) - (∑ j : Fin m, lam j • A j)) X =
      (∑ j : Fin m₂, theta j * frobInner (Ahat j) X) -
        ∑ j : Fin m, lam j * frobInner (A j) X := by
  rw [← frobInner_sum_left, ← frobInner_sum_left]
  simp only [frobInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dotProduct_sub_sum_left {n m m₂ : ℕ} (chat : Fin m₂ → Fin n → ℝ)
    (c : Fin m → Fin n → ℝ) (theta : Fin m₂ → ℝ) (lam : Fin m → ℝ) (x : Fin n → ℝ) :
    dotProduct ((∑ j : Fin m₂, theta j • chat j) - (∑ j : Fin m, lam j • c j)) x =
      (∑ j : Fin m₂, theta j * dotProduct (chat j) x) -
        ∑ j : Fin m, lam j * dotProduct (c j) x := by
  rw [← dotProduct_sum_left, ← dotProduct_sum_left]
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma quadForm_le_frobInner_of_arrowBlock {n : ℕ} {Y Z : Matrix (Fin n) (Fin n) ℝ}
    {u : Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t) (hZ : Z.PosSemidef)
    (hlmi : (arrowBlock Y u t).PosSemidef) : t⁻¹ * dotProduct u (Z *ᵥ u) ≤ frobInner Y Z := by
  have hY : Y.IsSymm := by
    ext a b; exact congr_fun (congr_fun hlmi.isHermitian (.inl a)) (.inl b)
  have hu0 : t = 0 → u = 0 := ((posSemidef_arrowBlock_iff hY ht).mp hlmi).2.1
  have h1 := (arrowBlock_posSemidef_iff_forall_trace_nonneg hY ht hu0).mp hlmi Z hZ
  rw [trace_mul_eq_frobInner_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hZ.isHermitian),
    frobInner_comm] at h1
  have hsub : frobInner (Y - t⁻¹ • Matrix.vecMulVec u u) Z =
      frobInner Y Z - frobInner (t⁻¹ • Matrix.vecMulVec u u) Z := by
    simp only [frobInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, frobInner_smul_left] at h1; rw [dotProduct_vecMulVec_mulVec_eq_frobInner]; linarith

private lemma posSemidef_arrowBlock_rankOne {n : ℕ} (u : Fin n → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hu0 : t = 0 → u = 0) :
    (arrowBlock (t⁻¹ • Matrix.vecMulVec u u) u t).PosSemidef := by
  have hsymm : (t⁻¹ • Matrix.vecMulVec u u).IsSymm := by
    ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [posSemidef_arrowBlock_iff hsymm ht]
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr ht), hu0, fun _ ↦ ?_⟩
  simp only [sub_self]; exact Matrix.PosSemidef.zero

private lemma dual_weak_bound {n m m₂ : ℕ} {data : GershgorinEqData n m}
    {cut : GershgorinCutData n m₂} {Xbar : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ))}
    (hPSD : ∀ Z ∈ gershgorinZ2 data cut,
      (∀ i : Fin n, (Z.P i).PosSemidef) ∧ (∀ i : Fin n, (Z.Q i).PosSemidef) ∧ Z.P'.PosSemidef)
    {x : Fin n → ℝ} {U : Fin n → Fin n → ℝ}
    (hx0 : ∀ i : Fin n, 0 ≤ x i) (hx1 : ∀ i : Fin n, x i ≤ 1)
    {Y R : Fin n → Matrix (Fin n) (Fin n) ℝ} {Y' : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin m → ℝ} {theta : Fin m₂ → ℝ}
    (hFeas : GershgorinDualFeasible data cut Xbar x U Y R Y' lam theta)
    {Z : GershgorinVar n} (hZ : Z ∈ gershgorinZ2 data cut) :
    gershgorinRptObj3 x U Z ≤ gershgorinDualObj data cut lam theta := by
  obtain ⟨hZ_eq, hZ_ineq⟩ := hZ; obtain ⟨hZP, hZQ, hZP'⟩ := hPSD Z ⟨hZ_eq, hZ_ineq⟩
  have hub : gershgorinRptObj3 x U Z ≤
      (∑ i : Fin n, (frobInner (Y i) (Z.P i) + frobInner (R i) (Z.Q i) +
        dotProduct (U i) (Z.r i) + dotProduct (x - U i) (Z.f i) +
        x i * Z.w i + (1 - x i) * Z.g i)) + frobInner Y' Z.P' + dotProduct x Z.r' + Z.w' := by
    rw [gershgorinRptObj3_def]
    refine add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_) le_rfl) le_rfl
    · linarith [quadForm_le_frobInner_of_arrowBlock (hx0 i) (hZP i) (hFeas.lmi_Y i),
        quadForm_le_frobInner_of_arrowBlock (sub_nonneg.mpr (hx1 i)) (hZQ i) (hFeas.lmi_R i)]
    · simpa only [inv_one, one_mul] using
        quadForm_le_frobInner_of_arrowBlock zero_le_one hZP' hFeas.lmi_Y'
  have hid :
      (∑ i : Fin n, (frobInner (Y i) (Z.P i) + frobInner (R i) (Z.Q i) +
        dotProduct (U i) (Z.r i) + dotProduct (x - U i) (Z.f i) +
        x i * Z.w i + (1 - x i) * Z.g i)) + frobInner Y' Z.P' + dotProduct x Z.r' + Z.w' +
      (∑ j : Fin m, lam j * gershgorinEqLhs data Z j) -
      (∑ j : Fin m₂, theta j * gershgorinIneqLhs cut Z j) = 0 := by
    have hA : ∀ i, Y i = (∑ j, theta j • cut.Ahat j i) - ∑ j, lam j • data.A j i :=
      fun i ↦ eq_sub_of_add_eq (sub_eq_zero.mp (hFeas.eq_Y i))
    have hB : ∀ i, R i = (∑ j, theta j • cut.Bhat j i) - ∑ j, lam j • data.B j i :=
      fun i ↦ eq_sub_of_add_eq (sub_eq_zero.mp (hFeas.eq_R i))
    have hXi : Y' = (∑ j, theta j • cut.Xihat j) - ∑ j, lam j • data.Xi j :=
      eq_sub_of_add_eq (sub_eq_zero.mp hFeas.eq_Y')
    have hc : ∀ i, U i = (∑ j, theta j • cut.chat j i) - ∑ j, lam j • data.c j i :=
      fun i ↦ eq_sub_of_add_eq (sub_eq_zero.mp (hFeas.eq_U i))
    have hd : ∀ i, x - U i = (∑ j, theta j • cut.dhat j i) - ∑ j, lam j • data.d j i :=
      fun i ↦ eq_sub_of_add_eq (sub_eq_zero.mp (hFeas.eq_xU i))
    have hom : x = (∑ j, theta j • cut.omegahat j) - ∑ j, lam j • data.omega j :=
      eq_sub_of_add_eq (sub_eq_zero.mp hFeas.eq_x)
    have hmu : ∀ i, x i = (∑ j, theta j * cut.muhat j i) - ∑ j, lam j * data.mu j i :=
      fun i ↦ by linarith [hFeas.eq_xi i]
    have hnu : ∀ i, 1 - x i = (∑ j, theta j * cut.nuhat j i) - ∑ j, lam j * data.nu j i :=
      fun i ↦ by linarith [hFeas.eq_one_sub_xi i]
    have hH0 := fun i ↦ sum_theta_frobInner_eq_zero (hFeas.eq_H i) (Z.T i)
    have hG0 := fun i ↦ sum_theta_frobInner_eq_zero (hFeas.eq_G i) (Z.S i)
    have hPsi0 := sum_theta_frobInner_eq_zero hFeas.eq_Psi Z.T'
    have h_w : ∑ i, x i * Z.w i = (∑ i, ∑ j, theta j * (cut.muhat j i * Z.w i)) -
        ∑ i, ∑ j, lam j * (data.mu j i * Z.w i) := by
      simp_rw [hmu, sub_mul, Finset.sum_mul, mul_assoc, Finset.sum_sub_distrib]
    have h_g : ∑ i, (1 - x i) * Z.g i = (∑ i, ∑ j, theta j * (cut.nuhat j i * Z.g i)) -
        ∑ i, ∑ j, lam j * (data.nu j i * Z.g i) := by
      simp_rw [hnu, sub_mul, Finset.sum_mul, mul_assoc, Finset.sum_sub_distrib]
    have h_w' : Z.w' = (∑ j, theta j * (cut.gammahat j * Z.w')) -
        ∑ j, lam j * (data.gamma j * Z.w') := by
      conv_lhs => rw [← one_mul Z.w', eq_sub_of_add_eq (sub_eq_zero.mp hFeas.eq_one)]
      simp_rw [sub_mul, Finset.sum_mul, mul_assoc]
    simp only [Finset.sum_add_distrib]; rw [h_w, h_g, h_w']
    simp_rw [hd, hA, hB, hc, frobInner_sub_sum_left, dotProduct_sub_sum_left]
    rw [hXi, hom, frobInner_sub_sum_left, dotProduct_sub_sum_left]
    simp only [gershgorinEqLhs_def, gershgorinIneqLhs_def, mul_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, hPsi0, add_zero]
    simp_rw [sum_comm_fin m n, sum_comm_fin m₂ n]
    simp only [hH0, hG0, Finset.sum_const_zero]; ring
  have htheta_ineq : ∑ j : Fin m₂, theta j * gershgorinIneqLhs cut Z j ≤
      ∑ j : Fin m₂, theta j * cut.s₂ j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hZ_ineq j) (hFeas.theta_nonneg j)
  have hlam_eq : ∑ j : Fin m, lam j * gershgorinEqLhs data Z j =
      ∑ j : Fin m, lam j * data.s j := Finset.sum_congr rfl fun j _ ↦ by rw [hZ_eq j]
  rw [gershgorinDualObj_def]; linarith

private lemma sSup_gershgorinRptObj3_le_dualObj {n m m₂ : ℕ} {data : GershgorinEqData n m}
    {cut : GershgorinCutData n m₂} {Xbar : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ))}
    (hXbar : ∀ xU ∈ Xbar, ∀ i : Fin n,
      0 ≤ xU.1 i ∧ xU.1 i ≤ 1 ∧ (xU.1 i = 0 → xU.2 i = 0) ∧ (xU.1 i = 1 → xU.1 - xU.2 i = 0))
    (hPSD : ∀ Z ∈ gershgorinZ2 data cut,
      (∀ i : Fin n, (Z.P i).PosSemidef) ∧ (∀ i : Fin n, (Z.Q i).PosSemidef) ∧ Z.P'.PosSemidef)
    (hZ2Nonempty : (gershgorinZ2 data cut).Nonempty)
    {xU : (Fin n → ℝ) × (Fin n → Fin n → ℝ)}
    {Y R : Fin n → Matrix (Fin n) (Fin n) ℝ} {Y' : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin m → ℝ} {theta : Fin m₂ → ℝ}
    (hFeas : GershgorinDualFeasible data cut Xbar xU.1 xU.2 Y R Y' lam theta) :
    sSup {gershgorinRptObj3 xU.1 xU.2 Z | Z ∈ gershgorinZ2 data cut} ≤
      gershgorinDualObj data cut lam theta := by
  obtain ⟨Z₀, hZ₀⟩ := hZ2Nonempty
  refine csSup_le ⟨_, Z₀, hZ₀, rfl⟩ ?_
  rintro _ ⟨Z, hZ, rfl⟩
  exact dual_weak_bound hPSD (fun i ↦ (hXbar xU hFeas.mem_Xbar i).1)
    (fun i ↦ (hXbar xU hFeas.mem_Xbar i).2.1) hFeas hZ

private def negVar {n : ℕ} (Z : GershgorinVar n) : GershgorinVar n :=
  { P := -Z.P, Q := -Z.Q, P' := -Z.P', T := -Z.T, S := -Z.S, T' := -Z.T',
    r := -Z.r, f := -Z.f, r' := -Z.r', w := -Z.w, g := -Z.g, w' := -Z.w' }

private lemma gershgorinRptObj3_neg {n : ℕ} (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Z : GershgorinVar n) : gershgorinRptObj3 x U (negVar Z) = -gershgorinRptObj3 x U Z := by
  have hmv : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      dotProduct v ((-M) *ᵥ v) = -dotProduct v (M *ᵥ v) := fun _ _ ↦ by
    simp only [dotProduct, Matrix.neg_mulVec, Pi.neg_apply, mul_neg, ← Finset.sum_neg_distrib]
  have hdp : ∀ u v : Fin n → ℝ, dotProduct u (-v) = -dotProduct u v := fun _ _ ↦ by
    simp only [dotProduct, Pi.neg_apply, mul_neg, ← Finset.sum_neg_distrib]
  simp only [negVar, gershgorinRptObj3_def, hmv, hdp, Pi.neg_apply, mul_neg, neg_mul,
    sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib]

private lemma gershgorinEqLhs_neg {n m : ℕ} (data : GershgorinEqData n m)
    (Z : GershgorinVar n) (j : Fin m) :
    gershgorinEqLhs data (negVar Z) j = -gershgorinEqLhs data Z j := by
  simp only [negVar, gershgorinEqLhs_def, frobInner_def, dotProduct, Matrix.neg_apply,
    Pi.neg_apply, mul_neg, neg_add, ← Finset.sum_neg_distrib]

private lemma gershgorinIneqLhs_neg {n m₂ : ℕ} (cut : GershgorinCutData n m₂)
    (Z : GershgorinVar n) (j : Fin m₂) :
    gershgorinIneqLhs cut (negVar Z) j = -gershgorinIneqLhs cut Z j := by
  simp only [negVar, gershgorinIneqLhs_def, frobInner_def, dotProduct, Matrix.neg_apply,
    Pi.neg_apply, mul_neg, neg_add, ← Finset.sum_neg_distrib]

private lemma mem_gershgorinZ2_of_conic {n m m₂ : ℕ} {data : GershgorinEqData n m}
    {cut : GershgorinCutData n m₂}
    {z : WithLp 2 (EuclideanSpace ℝ (GershgorinIdx n) × EuclideanSpace ℝ (Fin m₂))}
    (hzK : z ∈ (⊤ : ProperCone ℝ (EuclideanSpace ℝ (GershgorinIdx n))).prodLp
      (ProperCone.nonnegOrthant (Fin m₂)))
    (hzA : gershgorinConicOp data cut z =
      WithLp.toLp 2 fun k : Fin (m + m₂) ↦ Sum.elim data.s cut.s₂ (finSumFinEquiv.symm k)) :
    euclideanToVar z.fst ∈ gershgorinZ2 data cut := by
  rw [ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff] at hzK
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h := congr_arg (fun w : EuclideanSpace ℝ (Fin (m + m₂)) ↦
      w.ofLp (finSumFinEquiv (.inl j))) hzA
    simp only [gershgorinConicOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Equiv.symm_apply_apply, Sum.elim_inl] at h
    exact h
  · have h := congr_arg (fun w : EuclideanSpace ℝ (Fin (m + m₂)) ↦
      w.ofLp (finSumFinEquiv (.inr j))) hzA
    simp only [gershgorinConicOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Equiv.symm_apply_apply, Sum.elim_inr] at h
    linarith [hzK.2 j]

private lemma gershgorinConicOp_slack_eq {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) {Z : GershgorinVar n}
    (hZeq : ∀ j : Fin m, gershgorinEqLhs data Z j = data.s j) :
    gershgorinConicOp data cut (WithLp.toLp 2 (varToEuclidean Z,
      WithLp.toLp 2 fun j : Fin m₂ ↦ cut.s₂ j - gershgorinIneqLhs cut Z j)) =
      WithLp.toLp 2 fun k : Fin (m + m₂) ↦ Sum.elim data.s cut.s₂ (finSumFinEquiv.symm k) := by
  ext k; dsimp [gershgorinConicOp]
  rcases finSumFinEquiv.symm k with j | j
  · rw [Sum.elim_inl, Sum.elim_inl, euclideanToVar_varToEuclidean, hZeq j]
  · rw [Sum.elim_inr, Sum.elim_inr, euclideanToVar_varToEuclidean]; ring

private lemma gershgorin_inner_sSup_eq_sInf {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) (Xbar : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)))
    (hXbar : ∀ xU ∈ Xbar, ∀ i : Fin n,
      0 ≤ xU.1 i ∧ xU.1 i ≤ 1 ∧ (xU.1 i = 0 → xU.2 i = 0) ∧ (xU.1 i = 1 → xU.1 - xU.2 i = 0))
    (hPSD : ∀ Z ∈ gershgorinZ2 data cut,
      (∀ i : Fin n, (Z.P i).PosSemidef) ∧ (∀ i : Fin n, (Z.Q i).PosSemidef) ∧ Z.P'.PosSemidef)
    {Z₀ : GershgorinVar n}
    (hZ₀_eq : ∀ j : Fin m, gershgorinEqLhs data Z₀ j = data.s j)
    (hZ₀_lt : ∀ j : Fin m₂, gershgorinIneqLhs cut Z₀ j < cut.s₂ j)
    {xU : (Fin n → ℝ) × (Fin n → Fin n → ℝ)} (hxU : xU ∈ Xbar)
    {Y₀ R₀ : Fin n → Matrix (Fin n) (Fin n) ℝ} {Y'₀ : Matrix (Fin n) (Fin n) ℝ}
    {lam₀ : Fin m → ℝ} {theta₀ : Fin m₂ → ℝ}
    (hFeas₀ : GershgorinDualFeasible data cut Xbar xU.1 xU.2 Y₀ R₀ Y'₀ lam₀ theta₀) :
    ∃ (YStar RStar : Fin n → Matrix (Fin n) (Fin n) ℝ) (Y'Star : Matrix (Fin n) (Fin n) ℝ)
      (lamStar : Fin m → ℝ) (thetaStar : Fin m₂ → ℝ),
      GershgorinDualFeasible data cut Xbar xU.1 xU.2 YStar RStar Y'Star lamStar thetaStar ∧
      sSup {gershgorinRptObj3 xU.1 xU.2 Z | Z ∈ gershgorinZ2 data cut} =
        gershgorinDualObj data cut lamStar thetaStar ∧
      sInf {gershgorinDualObj data cut lam theta |
        (Y : Fin n → Matrix (Fin n) (Fin n) ℝ) (R : Fin n → Matrix (Fin n) (Fin n) ℝ)
        (Y' : Matrix (Fin n) (Fin n) ℝ) (lam : Fin m → ℝ) (theta : Fin m₂ → ℝ)
        (_ : GershgorinDualFeasible data cut Xbar xU.1 xU.2 Y R Y' lam theta)} =
        gershgorinDualObj data cut lamStar thetaStar := by
  let V := WithLp 2 (EuclideanSpace ℝ (GershgorinIdx n) × EuclideanSpace ℝ (Fin m₂))
  let K : ProperCone ℝ V := (⊤ : ProperCone ℝ _).prodLp (ProperCone.nonnegOrthant (Fin m₂))
  let Aop := gershgorinConicOp data cut
  let bvec : EuclideanSpace ℝ (Fin (m + m₂)) :=
    WithLp.toLp 2 fun k : Fin (m + m₂) ↦ Sum.elim data.s cut.s₂ (finSumFinEquiv.symm k)
  have hKSlater : K.HasPrimalSlater Aop bvec := by
    rw [ProperCone.hasPrimalSlater_iff]
    refine ⟨WithLp.toLp 2 (varToEuclidean Z₀,
        WithLp.toLp 2 fun j ↦ cut.s₂ j - gershgorinIneqLhs cut Z₀ j), ?_,
      gershgorinConicOp_slack_eq data cut hZ₀_eq⟩
    rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_nonnegOrthant_iff]
    exact ⟨by simp, fun j ↦ sub_pos.mpr (hZ₀_lt j)⟩
  let cvec : V := WithLp.toLp 2 (varToEuclidean (gershgorinObjVar xU.1 xU.2), 0)
  have hc_eval : ∀ z : V, inner ℝ z cvec = gershgorinRptObj3 xU.1 xU.2 (euclideanToVar z.fst) :=
    fun z ↦ by
      rw [real_inner_comm]
      change inner ℝ (varToEuclidean (gershgorinObjVar xU.1 xU.2)) z.fst + inner ℝ 0 z.snd = _
      rw [inner_zero_left, add_zero]
      have h := inner_gershgorinObjVar xU.1 xU.2 (euclideanToVar z.fst)
      rwa [varToEuclidean_euclideanToVar] at h
  have hPolarIff : ∀ mu : Fin (m + m₂) → ℝ,
      (cvec + ∑ idx : Fin (m + m₂), mu idx • Aop.adjoint (EuclideanSpace.single idx 1) ∈
        ProperCone.polar K) ↔
      ((∀ Z : GershgorinVar n,
        gershgorinRptObj3 xU.1 xU.2 Z +
          (∑ j : Fin m, mu (finSumFinEquiv (.inl j)) * gershgorinEqLhs data Z j) +
          (∑ j : Fin m₂, mu (finSumFinEquiv (.inr j)) * gershgorinIneqLhs cut Z j) = 0) ∧
       ∀ j : Fin m₂, mu (finSumFinEquiv (.inr j)) ≤ 0) := by
    intro mu; rw [ProperCone.mem_polar_iff]
    have hinner : ∀ z : V, inner ℝ z (cvec + ∑ idx : Fin (m + m₂),
          mu idx • Aop.adjoint (EuclideanSpace.single idx 1)) =
        gershgorinRptObj3 xU.1 xU.2 (euclideanToVar z.fst) +
          (∑ j, mu (finSumFinEquiv (.inl j)) * gershgorinEqLhs data (euclideanToVar z.fst) j) +
          (∑ j, mu (finSumFinEquiv (.inr j)) * gershgorinIneqLhs cut (euclideanToVar z.fst) j) +
          ∑ j : Fin m₂, mu (finSumFinEquiv (.inr j)) * z.snd.ofLp j := by
      intro z; rw [inner_add_right, inner_sum]
      have hadj : ∀ idx, inner ℝ z (mu idx • Aop.adjoint (EuclideanSpace.single idx 1)) =
          mu idx * (Aop z).ofLp idx := fun idx ↦ by
        rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
        simp [EuclideanSpace.inner_single_right]
      simp_rw [hadj, hc_eval]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [Aop, gershgorinConicOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, mul_add,
        Finset.sum_add_distrib]; ring
    constructor
    · intro hp
      have hK0 : ∀ Z : GershgorinVar n,
          WithLp.toLp 2 (varToEuclidean Z, (0 : EuclideanSpace ℝ (Fin m₂))) ∈ K := fun _ ↦ by
        rw [ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff]; exact ⟨trivial, by simp⟩
      refine ⟨fun Z ↦ ?_, fun j ↦ ?_⟩
      · have hpos := hp _ (hK0 Z); have hneg := hp _ (hK0 (negVar Z))
        rw [hinner] at hpos hneg
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, euclideanToVar_varToEuclidean] at hpos hneg
        simp only [gershgorinRptObj3_neg, gershgorinEqLhs_neg, gershgorinIneqLhs_neg, mul_neg,
          Finset.sum_neg_distrib] at hneg; linarith
      · have h := hp (WithLp.toLp 2 (0, EuclideanSpace.single j 1)) (by
          rw [ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff]
          exact ⟨trivial, fun j' ↦ by simp [EuclideanSpace.single]; split_ifs <;> norm_num⟩)
        have h0 : gershgorinRptObj3 xU.1 xU.2 (euclideanToVar 0) +
            (∑ i, mu (finSumFinEquiv (.inl i)) * gershgorinEqLhs data (euclideanToVar 0) i) +
            ∑ i, mu (finSumFinEquiv (.inr i)) * gershgorinIneqLhs cut (euclideanToVar 0) i =
            0 := by simp [euclideanToVar, Matrix.of_apply, gershgorinRptObj3_def,
              gershgorinEqLhs_def, gershgorinIneqLhs_def, frobInner_def, dotProduct, mulVec]
        rw [hinner] at h; simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h
        rw [h0, zero_add, Finset.sum_eq_single j] at h
        · simpa [EuclideanSpace.single] using h
        · intro j' _ hne; simp [EuclideanSpace.single, hne]
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ j))
    · rintro ⟨heq, hle⟩ z hz
      rw [ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff] at hz
      rw [hinner, heq (euclideanToVar z.fst), zero_add]
      exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle j) (hz.2 j)
  have hDualNonempty : ∃ mu : Fin (m + m₂) → ℝ,
      cvec + ∑ idx : Fin (m + m₂), mu idx • Aop.adjoint (EuclideanSpace.single idx 1) ∈
        ProperCone.polar K := by
    have hPrimalLower : ((-gershgorinDualObj data cut lam₀ theta₀ : ℝ) : EReal) ≤
        K.primalOptVal Aop bvec (-cvec) := by
      rw [K.le_primalOptVal_iff]; rintro z ⟨hzK, hzA⟩
      rw [EReal.coe_le_coe_iff, inner_neg_left]
      have hle := dual_weak_bound hPSD (fun i ↦ (hXbar xU hxU i).1)
        (fun i ↦ (hXbar xU hxU i).2.1) hFeas₀ (mem_gershgorinZ2_of_conic hzK hzA)
      rw [real_inner_comm, hc_eval]; linarith
    obtain ⟨yStar, hyStarOpt, _⟩ := hKSlater.exists_isDualOptimal_of_bot_lt_primalOptVal
      (lt_of_lt_of_le (EReal.bot_lt_coe _) hPrimalLower)
    refine ⟨yStar.ofLp, ?_⟩
    have hmem := (K.mem_dualFeasible_iff).mp hyStarOpt.1
    rw [← ProperCone.neg_mem_polar_iff_mem_innerDual, neg_sub, sub_neg_eq_add, add_comm] at hmem
    have hAdj : Aop.adjoint yStar =
        ∑ idx : Fin (m + m₂), yStar.ofLp idx • Aop.adjoint (EuclideanSpace.single idx 1) := by
      conv_lhs => rw [show yStar = ∑ idx, yStar.ofLp idx • EuclideanSpace.single idx (1 : ℝ)
        from by ext idx; simp [EuclideanSpace.single, Pi.single_apply]]
      simp only [map_sum, map_smul]
    rwa [← hAdj]
  obtain ⟨muStar, hmuStarPolar, hsSupEq, _⟩ :=
    conic_max_sSup_eq_dual_sInf K Aop bvec cvec hKSlater hDualNonempty
  let lamStar : Fin m → ℝ := fun j ↦ muStar (finSumFinEquiv (.inl j))
  let thetaStar : Fin m₂ → ℝ := fun j ↦ -muStar (finSumFinEquiv (.inr j))
  have hPolarStar := (hPolarIff muStar).mp hmuStarPolar
  obtain ⟨hSY, hSR, hSY', hSU, hSxU, hSx, hSxi, hS1xi, hS1, hSH, hSG, hSPsi⟩ :=
    (stationarity_iff_inner_zero data cut xU.1 xU.2 lamStar thetaStar).mp
      fun Z ↦ by simpa [lamStar, thetaStar, sub_eq_add_neg, neg_mul] using hPolarStar.1 Z
  let YStar := fun i ↦ (xU.1 i)⁻¹ • Matrix.vecMulVec (xU.2 i) (xU.2 i)
  let RStar := fun i ↦ (1 - xU.1 i)⁻¹ • Matrix.vecMulVec (xU.1 - xU.2 i) (xU.1 - xU.2 i)
  let Y'Star := Matrix.vecMulVec xU.1 xU.1
  have hFeasStar :
      GershgorinDualFeasible data cut Xbar xU.1 xU.2 YStar RStar Y'Star lamStar thetaStar :=
    { eq_Y := hSY, eq_R := hSR, eq_Y' := hSY', eq_U := hSU, eq_xU := hSxU, eq_x := hSx,
      eq_xi := hSxi, eq_one_sub_xi := hS1xi, eq_one := hS1, eq_H := hSH, eq_G := hSG,
      eq_Psi := hSPsi,
      lmi_Y := fun i ↦ posSemidef_arrowBlock_rankOne (xU.2 i) (hXbar xU hxU i).1
        (hXbar xU hxU i).2.2.1,
      lmi_R := fun i ↦ posSemidef_arrowBlock_rankOne (xU.1 - xU.2 i)
        (sub_nonneg.mpr (hXbar xU hxU i).2.1) fun h0 ↦ (hXbar xU hxU i).2.2.2 (by linarith),
      lmi_Y' := by simpa only [inv_one, one_smul] using
        posSemidef_arrowBlock_rankOne xU.1 zero_le_one fun h0 ↦ False.elim (one_ne_zero h0),
      mem_Xbar := hxU, theta_nonneg := fun j ↦ neg_nonneg.mpr (hPolarStar.2 j) }
  have hSetEq :
      {inner ℝ cvec z | (z : V) (_ : z ∈ K) (_ : Aop z = bvec)} =
      {gershgorinRptObj3 xU.1 xU.2 Z | Z ∈ gershgorinZ2 data cut} := by
    ext val; constructor
    · rintro ⟨z, hzK, hzA, rfl⟩
      exact ⟨euclideanToVar z.fst, mem_gershgorinZ2_of_conic hzK hzA,
        (hc_eval z).symm.trans (real_inner_comm cvec z)⟩
    · rintro ⟨Z, ⟨hZeq, hZineq⟩, rfl⟩
      refine ⟨WithLp.toLp 2 (varToEuclidean Z,
          WithLp.toLp 2 fun j ↦ cut.s₂ j - gershgorinIneqLhs cut Z j), ?_,
        gershgorinConicOp_slack_eq data cut hZeq, ?_⟩
      · rw [ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff]
        exact ⟨trivial, fun j ↦ sub_nonneg.mpr (hZineq j)⟩
      · rw [real_inner_comm, hc_eval]; simp [euclideanToVar_varToEuclidean]
  have hRhsEq : - ∑ idx : Fin (m + m₂), muStar idx * bvec.ofLp idx =
      gershgorinDualObj data cut lamStar thetaStar := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [bvec, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, lamStar, thetaStar,
      gershgorinDualObj_def, neg_mul, Finset.sum_neg_distrib]; ring
  have hsSupZ2 : sSup {gershgorinRptObj3 xU.1 xU.2 Z | Z ∈ gershgorinZ2 data cut} =
      gershgorinDualObj data cut lamStar thetaStar := by rw [← hSetEq, hsSupEq, hRhsEq]
  have hZ2Nonempty : (gershgorinZ2 data cut).Nonempty := ⟨Z₀, hZ₀_eq, fun j ↦ (hZ₀_lt j).le⟩
  have hDualBound : ∀ Y R Y' lam theta,
      GershgorinDualFeasible data cut Xbar xU.1 xU.2 Y R Y' lam theta →
        gershgorinDualObj data cut lamStar thetaStar ≤ gershgorinDualObj data cut lam theta :=
    fun _ _ _ _ _ hFeas ↦ hsSupZ2 ▸ sSup_gershgorinRptObj3_le_dualObj hXbar hPSD hZ2Nonempty hFeas
  refine ⟨YStar, RStar, Y'Star, lamStar, thetaStar, hFeasStar, hsSupZ2, le_antisymm
    (csInf_le ⟨_, fun _ ⟨_, _, _, _, _, hF, hE⟩ ↦ hE ▸ hDualBound _ _ _ _ _ hF⟩
      ⟨YStar, RStar, Y'Star, lamStar, thetaStar, hFeasStar, rfl⟩)
    (le_csInf ⟨_, YStar, RStar, Y'Star, lamStar, thetaStar, hFeasStar, rfl⟩
      fun _ ⟨_, _, _, _, _, hF, hE⟩ ↦ hE ▸ hDualBound _ _ _ _ _ hF)⟩

/-- **Appendix A, Theorem 7 (`\label{thm:gersh_degree3}`)**: Under RPT box and boundary
consistency on `Xbar`, PSD validity of Gershgorin-dominant matrices in $\mathcal{Z}_2$, Slater
strict feasibility of $\mathcal{Z}_2$, and dual feasibility at each `(x, U) ∈ Xbar`, the inner
supremum `sSup {gershgorinRptObj3 x U Z | Z ∈ gershgorinZ2 data cut}` equals the dual infimum of
`(21)`, and `(x, U) ∈ Xbar` minimizes `sSup {gershgorinRptObj3 x U Z | Z ∈ gershgorinZ2 data cut}`
over `Xbar` if and only if there exist `(Y, R, Y', lam, theta)` optimal for `(21a)–(21p)`. -/
theorem gershgorin_reformulation_degree3 {n m m₂ : ℕ} (data : GershgorinEqData n m)
    (cut : GershgorinCutData n m₂) (Xbar : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)))
    (hXbar : ∀ xU ∈ Xbar, ∀ i : Fin n,
      0 ≤ xU.1 i ∧ xU.1 i ≤ 1 ∧ (xU.1 i = 0 → xU.2 i = 0) ∧ (xU.1 i = 1 → xU.1 - xU.2 i = 0))
    (hPSD : ∀ Z ∈ gershgorinZ2 data cut,
      (∀ i : Fin n, (Z.P i).PosSemidef) ∧ (∀ i : Fin n, (Z.Q i).PosSemidef) ∧ Z.P'.PosSemidef)
    (hSlater : ∃ Z₀ : GershgorinVar n,
      (∀ j : Fin m, gershgorinEqLhs data Z₀ j = data.s j) ∧
      (∀ j : Fin m₂, gershgorinIneqLhs cut Z₀ j < cut.s₂ j))
    (hDualFeas : ∀ xU ∈ Xbar, ∃ Y R Y' lam theta,
      GershgorinDualFeasible data cut Xbar xU.1 xU.2 Y R Y' lam theta) :
    (∀ xU ∈ Xbar,
      ∃ (YStar RStar : Fin n → Matrix (Fin n) (Fin n) ℝ) (Y'Star : Matrix (Fin n) (Fin n) ℝ)
        (lamStar : Fin m → ℝ) (thetaStar : Fin m₂ → ℝ),
        GershgorinDualFeasible data cut Xbar xU.1 xU.2 YStar RStar Y'Star lamStar thetaStar ∧
        sSup {gershgorinRptObj3 xU.1 xU.2 Z | Z ∈ gershgorinZ2 data cut} =
          gershgorinDualObj data cut lamStar thetaStar ∧
        sInf {gershgorinDualObj data cut lam theta |
          (Y : Fin n → Matrix (Fin n) (Fin n) ℝ) (R : Fin n → Matrix (Fin n) (Fin n) ℝ)
          (Y' : Matrix (Fin n) (Fin n) ℝ) (lam : Fin m → ℝ) (theta : Fin m₂ → ℝ)
          (_ : GershgorinDualFeasible data cut Xbar xU.1 xU.2 Y R Y' lam theta)} =
          gershgorinDualObj data cut lamStar thetaStar) ∧
    (∀ xU ∈ Xbar,
      (∀ xU' ∈ Xbar,
        sSup {gershgorinRptObj3 xU.1 xU.2 Z | Z ∈ gershgorinZ2 data cut} ≤
          sSup {gershgorinRptObj3 xU'.1 xU'.2 Z | Z ∈ gershgorinZ2 data cut}) ↔
      ∃ (Y R : Fin n → Matrix (Fin n) (Fin n) ℝ) (Y' : Matrix (Fin n) (Fin n) ℝ)
        (lam : Fin m → ℝ) (theta : Fin m₂ → ℝ),
        GershgorinDualFeasible data cut Xbar xU.1 xU.2 Y R Y' lam theta ∧
        ∀ (xU' : (Fin n → ℝ) × (Fin n → Fin n → ℝ))
          (Y'' R'' : Fin n → Matrix (Fin n) (Fin n) ℝ) (Y''' : Matrix (Fin n) (Fin n) ℝ)
          (lam' : Fin m → ℝ) (theta' : Fin m₂ → ℝ),
          GershgorinDualFeasible data cut Xbar xU'.1 xU'.2 Y'' R'' Y''' lam' theta' →
            gershgorinDualObj data cut lam theta ≤ gershgorinDualObj data cut lam' theta') := by
  obtain ⟨Z₀, hZ₀_eq, hZ₀_lt⟩ := hSlater
  have hZ2Nonempty : (gershgorinZ2 data cut).Nonempty := ⟨Z₀, hZ₀_eq, fun j ↦ (hZ₀_lt j).le⟩
  let hInner := fun xU (hxU : xU ∈ Xbar) ↦
    let ⟨_, _, _, _, _, hFeas₀⟩ := hDualFeas xU hxU
    gershgorin_inner_sSup_eq_sInf data cut Xbar hXbar hPSD hZ₀_eq hZ₀_lt hxU hFeas₀
  refine ⟨hInner, fun xU hxU ↦ ?_⟩
  obtain ⟨YStar, RStar, Y'Star, lamStar, thetaStar, hFeasStar, hsSupStar, _⟩ := hInner xU hxU
  refine ⟨fun hmin ↦ ⟨YStar, RStar, Y'Star, lamStar, thetaStar, hFeasStar,
    fun xU' _ _ _ _ _ hFeas' ↦ ?_⟩, fun ⟨Y, R, Y', lam, theta, hFeas, hopt⟩ xU' hxU' ↦ ?_⟩
  · linarith [sSup_gershgorinRptObj3_le_dualObj hXbar hPSD hZ2Nonempty hFeas',
      hmin xU' hFeas'.mem_Xbar]
  · obtain ⟨Y'S, R'S, Y''S, lam'S, theta'S, hFeas'S, hsSup'S, _⟩ := hInner xU' hxU'
    linarith [sSup_gershgorinRptObj3_le_dualObj hXbar hPSD hZ2Nonempty hFeas,
      hopt xU' Y'S R'S Y''S lam'S theta'S hFeas'S]

end Papers.arxiv_2507_02120
