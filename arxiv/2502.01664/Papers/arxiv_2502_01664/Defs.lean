module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Ba Khiet Le, "New General
   Fixed-Point Approach to Compute the Resolvent of Composite Operators", arXiv:2502.01664v1,
   https://arxiv.org/abs/2502.01664v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.CoerciveResolvent
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Shared Definitions, Preliminaries, and Krasnosel'skiĭ–Mann Convergence Engine

Core definitions and preliminary results for `arXiv:2502.01664v1`:
- Adjoint composite set-valued operator $C^* \mathcal{M} C$ (`compAdjointOp`), its monotonicity
  for monotone $\mathcal{M}$, and at-most-single-valuedness of the resolvents
  $(\mathrm{Id} + \lambda C^* \mathcal{M} C)^{-1}$ and
  $(\mathrm{Id} + \lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C))^{-1}$.
- Two-parameter Yosida fixed-point operator $\mathcal{N}$ (`yosidaFixedPointOp`), its resolvent
  complement $\mathcal{Q}$ (`resolventFixedPointOp`), and the additive composite fixed-point
  operator $\mathcal{P}$ (`additiveCompositeFixedPointOp`), together with their definitional and
  pointwise evaluation APIs.
- Section 2 preliminaries: maximal monotonicity of the Yosida approximation $\mathcal{M}_\lambda$
  (Proposition 1(ii)(b)), unique solvability and Lipschitz continuity of the
  preconditioned resolvent $J_{\lambda E \mathcal{M}}$ for coercive $E$ (Proposition 2), and the
  generalized one-sided parallel-sum formula $(\mathcal{M}^{-1} + \lambda E)^{-1} =
  \lambda^{-1} E^{-1}(I - J_{\lambda E \mathcal{M}})$ (Proposition 3).
- General Hilbert-space weak convergence of Krasnosel'skiĭ–Mann iterations for nonexpansive
  self-maps with nonempty fixed-point sets.

## Main declarations

- `Papers.arxiv_2502_01664.compAdjointOp`,
  `Papers.arxiv_2502_01664.isSetMonotone_compAdjointOp`,
  `Papers.arxiv_2502_01664.subsingleton_setResolvent_compAdjointOp`,
  `Papers.arxiv_2502_01664.subsingleton_setResolvent_opAdd_compAdjointOp`
- `Papers.arxiv_2502_01664.yosidaFixedPointOp`,
  `Papers.arxiv_2502_01664.resolventFixedPointOp`,
  `Papers.arxiv_2502_01664.additiveCompositeFixedPointOp`
- `Papers.arxiv_2502_01664.IsCoerciveCLM`,
  `Papers.arxiv_2502_01664.compCLMLeft`,
  `Papers.arxiv_2502_01664.isMaximalMonotone_ofFun_yosidaApprox`,
  `Papers.arxiv_2502_01664.precondResolvent_existsUnique_and_lipschitz`,
  `Papers.arxiv_2502_01664.oneSidedParallelSum_eq_singleton`
- `Papers.arxiv_2502_01664.existsUnique_tendsto_toWeakSpace_krasnoselskiiMann`

## Source correspondence

- `Adly-Le_2025.tex:265` (Section 1): `compAdjointOp`, `isSetMonotone_compAdjointOp`.
- `Adly-Le_2025.tex:395-405` (Proposition 1):
  `isMaximalMonotone_ofFun_yosidaApprox` (complementing
  `IsMaximalMonotone.lipschitzWith_yosidaApprox` and `yosidaApprox_mem_resolvent` in
  `PaperLib.Optimization.MonotoneOperator.Yosida`).
- `Adly-Le_2025.tex:426-443` (Proposition 2): `precondResolvent_existsUnique_and_lipschitz`.
- `Adly-Le_2025.tex:446-465` (Proposition 3):
  `oneSidedParallelSum_eq_singleton`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_01664

/-! ### Adjoint Composite Operator and Resolvent Uniqueness -/

section AdjointCompositeDef

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Adjoint composite set-valued operator $(C^* \mathcal{M} C)(x) := \{C^* v \mid v \in
\mathcal{M}(C x)\}$ associated with a bounded linear operator $C : H_1 \to_L H_2$ and a
set-valued operator $\mathcal{M} : H_2 \to \mathcal{P}(H_2)$. -/
noncomputable def compAdjointOp (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂) (x : H₁) : Set H₁ :=
  C.adjoint '' M (C x)

/-- Definitional unfolding of `compAdjointOp`. -/
theorem compAdjointOp_def (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂) (x : H₁) :
    compAdjointOp C M x = C.adjoint '' M (C x) :=
  rfl

/-- Membership characterization for `compAdjointOp`. -/
@[simp, grind =]
theorem mem_compAdjointOp_iff {C : H₁ →L[ℝ] H₂} {M : H₂ → Set H₂} {x : H₁} {u : H₁} :
    u ∈ compAdjointOp C M x ↔ ∃ v ∈ M (C x), C.adjoint v = u :=
  Iff.rfl

/-- Monotonicity of $C^* \mathcal{M} C$ whenever $\mathcal{M}$ is monotone (Section 1). -/
theorem isSetMonotone_compAdjointOp (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsSetMonotone M) :
    MonotoneOperator.IsSetMonotone (compAdjointOp C M) := by
  rintro x y _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
  rw [← map_sub, C.adjoint_inner_right, map_sub]
  exact hM hv₁ hv₂

/-- For any monotone operator $\mathcal{M}$ and $\lambda > 0$, the set-valued resolvent
$(\mathrm{Id} + \lambda C^* \mathcal{M} C)^{-1}(y)$ is at most single-valued. -/
theorem subsingleton_setResolvent_compAdjointOp (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsSetMonotone M) {lam : ℝ} (hlam : 0 < lam) (y : H₁) :
    (MonotoneOperator.setResolvent (compAdjointOp C M) lam y).Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  rw [MonotoneOperator.mem_setResolvent_iff_mem hlam.ne', mem_compAdjointOp_iff] at hx₁ hx₂
  obtain ⟨v₁, hv₁, heq₁⟩ := hx₁
  obtain ⟨v₂, hv₂, heq₂⟩ := hx₂
  have hmono : 0 ≤ ⟪C x₁ - C x₂, v₁ - v₂⟫_ℝ := hM hv₁ hv₂
  rw [← map_sub, ← C.adjoint_inner_right, map_sub, heq₁, heq₂, ← smul_sub,
    real_inner_smul_right] at hmono
  have hsub_nn : 0 ≤ ⟪x₁ - x₂, (y - x₁) - (y - x₂)⟫_ℝ :=
    nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hlam)
  have hdiff : (y - x₁) - (y - x₂) = -(x₁ - x₂) := by abel
  rw [hdiff, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hsub_nn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hsub_nn (sq_nonneg _))))

/-- Whenever $x \in (\mathrm{Id} + \lambda C^* \mathcal{M} C)^{-1}(y)$ with $\mathcal{M}$ monotone
and $\lambda > 0$, the canonical selector `resolvent (compAdjointOp C M) lam y` equals $x$. -/
theorem resolvent_compAdjointOp_eq_of_mem (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsSetMonotone M) {lam : ℝ} (hlam : 0 < lam) {y x : H₁}
    (hx : x ∈ MonotoneOperator.setResolvent (compAdjointOp C M) lam y) :
    MonotoneOperator.resolvent (compAdjointOp C M) lam y = x := by
  have hex : ∃ w : H₁, ∃ u ∈ compAdjointOp C M w, w + lam • u = y :=
    ⟨x, MonotoneOperator.mem_setResolvent_iff.mp hx⟩
  have hres : MonotoneOperator.resolvent (compAdjointOp C M) lam y ∈
      MonotoneOperator.setResolvent (compAdjointOp C M) lam y :=
    MonotoneOperator.mem_setResolvent_iff.mpr (MonotoneOperator.resolvent_spec_of_exists hex)
  exact subsingleton_setResolvent_compAdjointOp C hM hlam y hres hx

/-- For monotone operators $\mathcal{M}_1, \mathcal{M}_2$ and $\lambda > 0$, the set-valued
resolvent $(\mathrm{Id} + \lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C))^{-1}(y)$ is at most
single-valued. -/
theorem subsingleton_setResolvent_opAdd_compAdjointOp (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₁ : MonotoneOperator.IsSetMonotone M₁) (hM₂ : MonotoneOperator.IsSetMonotone M₂)
    {lam : ℝ} (hlam : 0 < lam) (y : H₁) :
    (MonotoneOperator.setResolvent
      (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) lam y).Subsingleton := by
  have hsum : MonotoneOperator.IsSetMonotone
      (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) := by
    rintro x₁ x₂ _ _ ⟨u₁, hu₁, w₁, hw₁, rfl⟩ ⟨u₂, hu₂, w₂, hw₂, rfl⟩
    rw [show (u₁ + w₁) - (u₂ + w₂) = (u₁ - u₂) + (w₁ - w₂) by abel, inner_add_right]
    exact add_nonneg (hM₁ hu₁ hu₂) (isSetMonotone_compAdjointOp C hM₂ hw₁ hw₂)
  intro x₁ hx₁ x₂ hx₂
  rw [MonotoneOperator.mem_setResolvent_iff_mem hlam.ne'] at hx₁ hx₂
  have hmono := hsum hx₁ hx₂
  rw [← smul_sub, real_inner_smul_right] at hmono
  have hsub_nn : 0 ≤ ⟪x₁ - x₂, (y - x₁) - (y - x₂)⟫_ℝ :=
    nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hlam)
  have hdiff : (y - x₁) - (y - x₂) = -(x₁ - x₂) := by abel
  rw [hdiff, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hsub_nn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hsub_nn (sq_nonneg _))))

/-- Whenever $x \in (\mathrm{Id} + \lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C))^{-1}(y)$ with
$\mathcal{M}_1, \mathcal{M}_2$ monotone and $\lambda > 0$, the canonical selector
`resolvent (opAdd M₁ (compAdjointOp C M₂)) lam y` equals $x$. -/
theorem resolvent_opAdd_compAdjointOp_eq_of_mem (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₁ : MonotoneOperator.IsSetMonotone M₁) (hM₂ : MonotoneOperator.IsSetMonotone M₂)
    {lam : ℝ} (hlam : 0 < lam) {y x : H₁}
    (hx : x ∈ MonotoneOperator.setResolvent
      (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) lam y) :
    MonotoneOperator.resolvent (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) lam y = x := by
  have hex : ∃ w : H₁,
      ∃ u ∈ MonotoneOperator.opAdd M₁ (compAdjointOp C M₂) w, w + lam • u = y :=
    ⟨x, MonotoneOperator.mem_setResolvent_iff.mp hx⟩
  have hres : MonotoneOperator.resolvent (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) lam y ∈
      MonotoneOperator.setResolvent (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) lam y :=
    MonotoneOperator.mem_setResolvent_iff.mpr (MonotoneOperator.resolvent_spec_of_exists hex)
  exact subsingleton_setResolvent_opAdd_compAdjointOp C hM₁ hM₂ hlam y hres hx

/-! ### Fixed-Point Splitting Operators $\mathcal{N}$, $\mathcal{Q}$, and $\mathcal{P}$ -/

/-- Two-parameter Yosida fixed-point operator
$\mathcal{N}(v) := \mathcal{M}_{1/\mu}(C y + (\frac{1}{\mu} I - \lambda C C^*) v)$
for computing $J_{\lambda C^* \mathcal{M} C}(y)$. -/
noncomputable def yosidaFixedPointOp (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam mu : ℝ) (y : H₁) (v : H₂) : H₂ :=
  MonotoneOperator.yosidaApprox M mu⁻¹
    (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v)

/-- Definitional unfolding of `yosidaFixedPointOp`. -/
theorem yosidaFixedPointOp_def (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam mu : ℝ) (y : H₁) (v : H₂) :
    yosidaFixedPointOp C M lam mu y v =
      MonotoneOperator.yosidaApprox M mu⁻¹
        (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v) :=
  rfl

/-- Pointwise evaluation formula for `yosidaFixedPointOp`. -/
@[simp]
theorem yosidaFixedPointOp_apply (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam mu : ℝ) (y : H₁) (v : H₂) :
    yosidaFixedPointOp C M lam mu y v =
      MonotoneOperator.yosidaApprox M mu⁻¹
        (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v) :=
  rfl

/-- Two-parameter resolvent-complement fixed-point operator
$\mathcal{Q}(u) := (I - J_{(1/\mu)\mathcal{M}})(C y + (I - \lambda\mu C C^*) u)$
for computing $J_{\lambda C^* \mathcal{M} C}(y)$. -/
noncomputable def resolventFixedPointOp (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam mu : ℝ) (y : H₁) (u : H₂) : H₂ :=
  let z := C y + ((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) u
  z - MonotoneOperator.resolvent M mu⁻¹ z

/-- Definitional unfolding of `resolventFixedPointOp`. -/
theorem resolventFixedPointOp_def (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam mu : ℝ) (y : H₁) (u : H₂) :
    resolventFixedPointOp C M lam mu y u =
      (C y + ((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) u) -
        MonotoneOperator.resolvent M mu⁻¹
          (C y + ((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) u) :=
  rfl

/-- Pointwise evaluation formula for `resolventFixedPointOp`. -/
@[simp]
theorem resolventFixedPointOp_apply (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam mu : ℝ) (y : H₁) (u : H₂) :
    resolventFixedPointOp C M lam mu y u =
      (C y + ((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) u) -
        MonotoneOperator.resolvent M mu⁻¹
          (C y + ((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) u) :=
  rfl

/-- Scaling conjugacy between $\mathcal{Q}$ and $\mathcal{N}$: for $\mu \ne 0$,
$\mu \mathcal{Q}(u) = \mathcal{N}(\mu u)$. -/
theorem smul_resolventFixedPointOp_eq (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam : ℝ) {mu : ℝ} (hmu : mu ≠ 0) (y : H₁) (u : H₂) :
    mu • resolventFixedPointOp C M lam mu y u =
      yosidaFixedPointOp C M lam mu y (mu • u) := by
  rw [resolventFixedPointOp_apply, yosidaFixedPointOp_apply, MonotoneOperator.yosidaApprox_apply]
  have harg :
      C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) (mu • u) =
        C y + ((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) u := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, map_smul]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hmu, one_smul, smul_smul, mul_comm mu lam]
  rw [harg]
  have hinv : (mu⁻¹)⁻¹ = mu := inv_inv mu
  rw [hinv]

/-- Additive composite fixed-point operator
$\mathcal{P}(u) :=
(\mathcal{M}_2)_\kappa(C J_{\lambda \mathcal{M}_1}(y - \lambda C^* u) + \kappa u)$
for computing $J_{\lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C)}(y)$. -/
noncomputable def additiveCompositeFixedPointOp (C : H₁ →L[ℝ] H₂)
    (M₁ : H₁ → Set H₁) (M₂ : H₂ → Set H₂) (lam kappa : ℝ) (y : H₁) (u : H₂) : H₂ :=
  MonotoneOperator.yosidaApprox M₂ kappa
    (C (MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u)) + kappa • u)

/-- Definitional unfolding of `additiveCompositeFixedPointOp`. -/
theorem additiveCompositeFixedPointOp_def (C : H₁ →L[ℝ] H₂)
    (M₁ : H₁ → Set H₁) (M₂ : H₂ → Set H₂) (lam kappa : ℝ) (y : H₁) (u : H₂) :
    additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u =
      MonotoneOperator.yosidaApprox M₂ kappa
        (C (MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u)) + kappa • u) :=
  rfl

/-- Pointwise evaluation formula for `additiveCompositeFixedPointOp`. -/
@[simp]
theorem additiveCompositeFixedPointOp_apply (C : H₁ →L[ℝ] H₂)
    (M₁ : H₁ → Set H₁) (M₂ : H₂ → Set H₂) (lam kappa : ℝ) (y : H₁) (u : H₂) :
    additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u =
      MonotoneOperator.yosidaApprox M₂ kappa
        (C (MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u)) + kappa • u) :=
  rfl

end AdjointCompositeDef

/-! ### Section 2 Preliminaries and Krasnosel'skiĭ–Mann Convergence Engine -/

section Section2Preliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For any maximally monotone operator $\mathcal{M} : H \to \mathcal{P}(H)$ and $\lambda > 0$,
the Yosida approximation $\mathcal{M}_\lambda$ is maximally monotone as a single-valued
operator. -/
theorem isMaximalMonotone_ofFun_yosidaApprox [CompleteSpace H] {M : H → Set H}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam : ℝ} (hlam : 0 < lam) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.ofFun (MonotoneOperator.yosidaApprox M lam)) :=
  MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
    ((hM.isCocoercive_yosidaApprox hlam).isMonotoneOperator hlam.le)
    (hM.lipschitzWith_yosidaApprox hlam).continuous

/-- A bounded linear operator $E : H \to_L H$ on a real Hilbert space is coercive ($E \succ 0$)
if there exists $c > 0$ such that $\langle E x, x \rangle \ge c \|x\|^2$ for all $x \in H$. -/
def IsCoerciveCLM (E : H →L[ℝ] H) : Prop :=
  ∃ c > 0, ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ

/-- Left composition of a set-valued operator $\mathcal{M} : H \to \mathcal{P}(H)$ with a bounded
linear operator $E : H \to_L H$: $(E \mathcal{M})(x) := E(\mathcal{M}(x))$. -/
def compCLMLeft (E : H →L[ℝ] H) (M : H → Set H) (x : H) : Set H :=
  E '' M x

/-- Membership characterization for `compCLMLeft`. -/
@[simp]
theorem mem_compCLMLeft_iff {E : H →L[ℝ] H} {M : H → Set H} {x u : H} :
    u ∈ compCLMLeft E M x ↔ ∃ v ∈ M x, E v = u :=
  Iff.rfl

/-- Coercivity lower bound: if $c \|x\|^2 \le \langle E x, x \rangle$ for all $x$, then
$c \|x\| \le \|E x\|$. -/
theorem IsCoerciveCLM.norm_mul_le_norm_apply {E : H →L[ℝ] H} {c : ℝ}
    (hcoer : ∀ x : H, c * ‖x‖ ^ 2 ≤ ⟪E x, x⟫_ℝ) (x : H) :
    c * ‖x‖ ≤ ‖E x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : (c * ‖x‖) * ‖x‖ ≤ ‖E x‖ * ‖x‖ := by
      have h2 := (hcoer x).trans (real_inner_le_norm (E x) x)
      rwa [sq, ← mul_assoc] at h2
    exact le_of_mul_le_mul_right h1 hpos

/-- For any coercive $E : H \to_L H$ and $\lambda > 0$, there exists $\mu > 0$ such that
$\|I - \lambda \mu E\| < 1$. -/
theorem IsCoerciveCLM.exists_pos_norm_one_sub_smul_lt_one {E : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ mu > 0, ‖(1 : H →L[ℝ] H) - (lam * mu) • E‖ < 1 := by
  obtain ⟨c, hc_pos, hcoer⟩ := hE
  set t : ℝ := c / (‖E‖ ^ 2 + 1)
  have hden : 0 < ‖E‖ ^ 2 + 1 := by positivity
  have ht_pos : 0 < t := div_pos hc_pos hden
  refine ⟨t / lam, div_pos ht_pos hlam, ?_⟩
  rw [mul_div_cancel₀ _ hlam.ne']
  by_cases hsub : Subsingleton H
  · have hzero : (1 : H →L[ℝ] H) - t • E = 0 := by
      ext x
      exact hsub.elim _ _
    rw [hzero, norm_zero]
    exact zero_lt_one
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    have hc_le_E : c ≤ ‖E‖ := by
      have h1 : c * ‖x₀‖ ≤ ‖E x₀‖ := IsCoerciveCLM.norm_mul_le_norm_apply hcoer x₀
      have h2 : ‖E x₀‖ ≤ ‖E‖ * ‖x₀‖ := E.le_opNorm x₀
      exact le_of_mul_le_mul_right (h1.trans h2) (norm_pos_iff.mpr hx₀)
    have hq_sq_lt : 1 - c ^ 2 / (‖E‖ ^ 2 + 1) < 1 := by
      have : 0 < c ^ 2 / (‖E‖ ^ 2 + 1) := div_pos (sq_pos_of_pos hc_pos) hden
      linarith
    have hq_sq_nonneg : 0 ≤ 1 - c ^ 2 / (‖E‖ ^ 2 + 1) := by
      rw [sub_nonneg, div_le_one hden]
      have hcsq : c ^ 2 ≤ ‖E‖ ^ 2 := pow_le_pow_left₀ hc_pos.le hc_le_E 2
      linarith
    have hbound : ‖(1 : H →L[ℝ] H) - t • E‖ ≤ Real.sqrt (1 - c ^ 2 / (‖E‖ ^ 2 + 1)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)),
        mul_pow, Real.sq_sqrt hq_sq_nonneg]
      simp only [sub_apply, one_apply_eq_self, smul_apply]
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        real_inner_smul_right, real_inner_comm (E x) x]
      have hEx : ‖E x‖ ^ 2 ≤ ‖E‖ ^ 2 * ‖x‖ ^ 2 := by
        calc ‖E x‖ ^ 2 ≤ (‖E‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (E.le_opNorm x) 2
          _ = ‖E‖ ^ 2 * ‖x‖ ^ 2 := by ring
      have hterm1 : 2 * (t * (c * ‖x‖ ^ 2)) ≤ 2 * (t * ⟪E x, x⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcoer x) ht_pos.le) zero_le_two
      have hterm2 : t ^ 2 * ‖E x‖ ^ 2 ≤ t ^ 2 * (‖E‖ ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hEx (sq_nonneg t)
      have hstep :
          ‖x‖ ^ 2 - 2 * (t * (c * ‖x‖ ^ 2)) + t ^ 2 * (‖E‖ ^ 2 * ‖x‖ ^ 2) ≤
            ‖x‖ ^ 2 - 2 * (t * (c * ‖x‖ ^ 2)) + t ^ 2 * ((‖E‖ ^ 2 + 1) * ‖x‖ ^ 2) := by
        have h1 : ‖E‖ ^ 2 * ‖x‖ ^ 2 ≤ (‖E‖ ^ 2 + 1) * ‖x‖ ^ 2 := by
          rw [add_mul, one_mul]
          linarith [sq_nonneg ‖x‖]
        have h2 : t ^ 2 * (‖E‖ ^ 2 * ‖x‖ ^ 2) ≤ t ^ 2 * ((‖E‖ ^ 2 + 1) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
        linarith
      have heq :
          ‖x‖ ^ 2 - 2 * (t * (c * ‖x‖ ^ 2)) + t ^ 2 * ((‖E‖ ^ 2 + 1) * ‖x‖ ^ 2) =
            (1 - c ^ 2 / (‖E‖ ^ 2 + 1)) * ‖x‖ ^ 2 := by
        dsimp only [t]
        have h1 : (c / (‖E‖ ^ 2 + 1)) ^ 2 * (‖E‖ ^ 2 + 1) = c ^ 2 / (‖E‖ ^ 2 + 1) := by
          rw [div_pow, sq (‖E‖ ^ 2 + 1), div_mul_eq_mul_div, mul_div_mul_right _ _ hden.ne']
        calc ‖x‖ ^ 2 - 2 * (c / (‖E‖ ^ 2 + 1) * (c * ‖x‖ ^ 2)) +
              (c / (‖E‖ ^ 2 + 1)) ^ 2 * ((‖E‖ ^ 2 + 1) * ‖x‖ ^ 2)
            = ‖x‖ ^ 2 - 2 * (c ^ 2 / (‖E‖ ^ 2 + 1)) * ‖x‖ ^ 2 +
              ((c / (‖E‖ ^ 2 + 1)) ^ 2 * (‖E‖ ^ 2 + 1)) * ‖x‖ ^ 2 := by ring
          _ = ‖x‖ ^ 2 - 2 * (c ^ 2 / (‖E‖ ^ 2 + 1)) * ‖x‖ ^ 2 +
              (c ^ 2 / (‖E‖ ^ 2 + 1)) * ‖x‖ ^ 2 := by rw [h1]
          _ = (1 - c ^ 2 / (‖E‖ ^ 2 + 1)) * ‖x‖ ^ 2 := by ring
      linarith
    calc ‖(1 : H →L[ℝ] H) - t • E‖
        ≤ Real.sqrt (1 - c ^ 2 / (‖E‖ ^ 2 + 1)) := hbound
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hq_sq_nonneg hq_sq_lt
      _ = 1 := Real.sqrt_one

variable [CompleteSpace H]

/-- Every coercive bounded linear operator $E : H \to_L H$ on a real Hilbert space is bijective
(Lax–Milgram theorem). -/
theorem IsCoerciveCLM.bijective {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) :
    Function.Bijective E := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc_pos, hcoer⟩ := hE
    intro x₁ x₂ h
    have hdiff : E (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have hle := IsCoerciveCLM.norm_mul_le_norm_apply hcoer (x₁ - x₂)
    rw [hdiff, norm_zero] at hle
    have hle' : ‖x₁ - x₂‖ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have := mul_pos hc_pos hpos
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle' (norm_nonneg _)))
  · intro y
    obtain ⟨t, ht_pos, hlt⟩ := hE.exists_pos_norm_one_sub_smul_lt_one zero_lt_one
    rw [one_mul] at hlt
    let F : H → H := fun x ↦ x - t • (E x - y)
    let K : ℝ≥0 := Real.toNNReal ‖(1 : H →L[ℝ] H) - t • E‖
    have hK_lt : K < 1 := (Real.toNNReal_lt_iff_lt_coe (norm_nonneg _)).mpr hlt
    have hlip : LipschitzWith K F := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg _)]
      have hrew : F x₁ - F x₂ = ((1 : H →L[ℝ] H) - t • E) (x₁ - x₂) := by
        simp only [F, sub_apply, one_apply_eq_self, smul_apply, map_sub, smul_sub]
        abel
      rw [hrew]
      exact ContinuousLinearMap.le_opNorm _ _
    have hcontract : ContractingWith K F := ⟨hK_lt, hlip⟩
    obtain ⟨x, hx_fix, _, _⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨x, ?_⟩
    have hfix : x - t • (E x - y) = x := hx_fix.eq
    have hsmul0 : t • (E x - y) = 0 := by
      have : x - (x - t • (E x - y)) = x - x := congrArg (x - ·) hfix
      simpa only [sub_sub_cancel, sub_self] using this
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul0).resolve_left ht_pos.ne')

/-- Continuity of the inverse of a coercive bounded linear operator $E : H \to_L H$. -/
theorem IsCoerciveCLM.continuous_linearEquiv_symm {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) :
    Continuous (LinearEquiv.ofBijective E.toLinearMap hE.bijective).symm := by
  set e : H ≃ₗ[ℝ] H := LinearEquiv.ofBijective E.toLinearMap hE.bijective
  obtain ⟨c, hc_pos, hcoer⟩ := hE
  exact (e.symm.toLinearMap.mkContinuous c⁻¹ fun y ↦ by
    have h1 : c * ‖e.symm y‖ ≤ ‖E (e.symm y)‖ :=
      IsCoerciveCLM.norm_mul_le_norm_apply hcoer (e.symm y)
    have hEinv : E (e.symm y) = y := e.apply_symm_apply y
    rw [hEinv] at h1
    calc ‖e.symm y‖ = c⁻¹ * (c * ‖e.symm y‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)).continuous

/-- Continuous linear equivalence $E : H \simeq_L H$ associated with a coercive bounded linear
operator $E : H \to_L H$. -/
noncomputable def IsCoerciveCLM.equiv {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) : H ≃L[ℝ] H :=
  { toLinearEquiv := LinearEquiv.ofBijective E.toLinearMap hE.bijective
    continuous_toFun := E.continuous
    continuous_invFun := hE.continuous_linearEquiv_symm }

@[simp]
theorem IsCoerciveCLM.equiv_apply {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) (x : H) :
    hE.equiv x = E x :=
  rfl

@[simp]
theorem IsCoerciveCLM.apply_equiv_symm {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) (y : H) :
    E (hE.equiv.symm y) = y :=
  hE.equiv.apply_symm_apply y

@[simp]
theorem IsCoerciveCLM.equiv_symm_apply {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) (x : H) :
    hE.equiv.symm (E x) = x :=
  hE.equiv.symm_apply_apply x

/-- The inverse $E^{-1}$ of a coercive bounded linear operator $E : H \to_L H$ is coercive. -/
theorem IsCoerciveCLM.isCoerciveCLM_symm {E : H →L[ℝ] H} (hE : IsCoerciveCLM E) :
    IsCoerciveCLM hE.equiv.symm.toContinuousLinearMap := by
  have hE' := hE
  obtain ⟨c, hc_pos, hcoer⟩ := hE'
  refine ⟨c / (‖E‖ ^ 2 + 1), div_pos hc_pos (by positivity), fun w ↦ ?_⟩
  set y := hE.equiv.symm w
  have hEy : E y = w := hE.apply_equiv_symm w
  have hw_le : ‖w‖ ^ 2 ≤ (‖E‖ ^ 2 + 1) * ‖y‖ ^ 2 := by
    have h1 : ‖w‖ ^ 2 ≤ ‖E‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← hEy]
      calc ‖E y‖ ^ 2 ≤ (‖E‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (E.le_opNorm y) 2
        _ = ‖E‖ ^ 2 * ‖y‖ ^ 2 := by ring
    rw [add_mul, one_mul]
    linarith [sq_nonneg ‖y‖]
  have h1 : (c / (‖E‖ ^ 2 + 1)) * ‖w‖ ^ 2 ≤ c * ‖y‖ ^ 2 := by
    have hden : 0 < ‖E‖ ^ 2 + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    calc c * ‖w‖ ^ 2 ≤ c * ((‖E‖ ^ 2 + 1) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_le hc_pos.le
      _ = c * ‖y‖ ^ 2 * (‖E‖ ^ 2 + 1) := by ring
  have h2 : c * ‖y‖ ^ 2 ≤ ⟪hE.equiv.symm.toContinuousLinearMap w, w⟫_ℝ := by
    change c * ‖y‖ ^ 2 ≤ ⟪y, w⟫_ℝ
    calc c * ‖y‖ ^ 2 ≤ ⟪E y, y⟫_ℝ := hcoer y
      _ = ⟪w, y⟫_ℝ := by rw [hEy]
      _ = ⟪y, w⟫_ℝ := real_inner_comm _ _
  exact h1.trans h2

/-- For coercive $E : H \to_L H$, maximally monotone $\mathcal{M}$, and $\lambda > 0$, the
preconditioned resolvent $J_{\lambda E \mathcal{M}} := (I + \lambda E \mathcal{M})^{-1}$ is
single-valued on $H$ and globally Lipschitz continuous. -/
theorem precondResolvent_existsUnique_and_lipschitz {E : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) {M : H → Set H}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam : ℝ} (hlam : 0 < lam) :
    (∀ x : H, ∃! z : H,
        z ∈ MonotoneOperator.setResolvent (compCLMLeft E M) lam x) ∧
      ∃ K : ℝ≥0, LipschitzWith K
        (MonotoneOperator.resolvent (compCLMLeft E M) lam) := by
  set Einv : H →L[ℝ] H := hE.equiv.symm.toContinuousLinearMap
  have hEinv : IsCoerciveCLM Einv := hE.isCoerciveCLM_symm
  have hEinv' := hEinv
  obtain ⟨c', hc'_pos, hcoer'⟩ := hEinv'
  have hlip_rel : ∀ {x₁ x₂ z₁ z₂ : H},
      z₁ ∈ MonotoneOperator.setResolvent (compCLMLeft E M) lam x₁ →
      z₂ ∈ MonotoneOperator.setResolvent (compCLMLeft E M) lam x₂ →
      ‖z₁ - z₂‖ ≤ (‖Einv‖ / c') * ‖x₁ - x₂‖ := by
    intro x₁ x₂ z₁ z₂ hz₁ hz₂
    rw [MonotoneOperator.mem_setResolvent_iff_mem hlam.ne', mem_compCLMLeft_iff] at hz₁ hz₂
    obtain ⟨v₁, hv₁, hEv₁⟩ := hz₁
    obtain ⟨v₂, hv₂, hEv₂⟩ := hz₂
    have hv₁_eq : v₁ = lam⁻¹ • Einv (x₁ - z₁) := by
      calc v₁ = Einv (E v₁) := (hE.equiv_symm_apply v₁).symm
        _ = Einv (lam⁻¹ • (x₁ - z₁)) := by rw [hEv₁]
        _ = lam⁻¹ • Einv (x₁ - z₁) := map_smul Einv _ _
    have hv₂_eq : v₂ = lam⁻¹ • Einv (x₂ - z₂) := by
      calc v₂ = Einv (E v₂) := (hE.equiv_symm_apply v₂).symm
        _ = Einv (lam⁻¹ • (x₂ - z₂)) := by rw [hEv₂]
        _ = lam⁻¹ • Einv (x₂ - z₂) := map_smul Einv _ _
    have hmono : 0 ≤ ⟪z₁ - z₂, v₁ - v₂⟫_ℝ := hM.isSetMonotone hv₁ hv₂
    rw [hv₁_eq, hv₂_eq, ← smul_sub, real_inner_smul_right] at hmono
    have hnn : 0 ≤ ⟪z₁ - z₂, Einv (x₁ - z₁) - Einv (x₂ - z₂)⟫_ℝ :=
      nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hlam)
    have hrew : Einv (x₁ - z₁) - Einv (x₂ - z₂) = Einv (x₁ - x₂) - Einv (z₁ - z₂) := by
      rw [← map_sub, ← map_sub]
      congr 1
      abel
    rw [hrew, inner_sub_right, sub_nonneg] at hnn
    have hcs : c' * ‖z₁ - z₂‖ ^ 2 ≤ ‖Einv‖ * ‖x₁ - x₂‖ * ‖z₁ - z₂‖ := by
      calc c' * ‖z₁ - z₂‖ ^ 2
          ≤ ⟪Einv (z₁ - z₂), z₁ - z₂⟫_ℝ := hcoer' (z₁ - z₂)
        _ = ⟪z₁ - z₂, Einv (z₁ - z₂)⟫_ℝ := real_inner_comm _ _
        _ ≤ ⟪z₁ - z₂, Einv (x₁ - x₂)⟫_ℝ := hnn
        _ = ⟪Einv (x₁ - x₂), z₁ - z₂⟫_ℝ := real_inner_comm _ _
        _ ≤ ‖Einv (x₁ - x₂)‖ * ‖z₁ - z₂‖ := real_inner_le_norm _ _
        _ ≤ (‖Einv‖ * ‖x₁ - x₂‖) * ‖z₁ - z₂‖ :=
            mul_le_mul_of_nonneg_right (Einv.le_opNorm _) (norm_nonneg _)
    by_cases hdz : z₁ = z₂
    · subst hdz
      simp only [sub_self, norm_zero]
      positivity
    · have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdz)
      have h1 : (c' * ‖z₁ - z₂‖) * ‖z₁ - z₂‖ ≤ (‖Einv‖ * ‖x₁ - x₂‖) * ‖z₁ - z₂‖ := by
        rwa [sq, ← mul_assoc] at hcs
      have h2 : c' * ‖z₁ - z₂‖ ≤ ‖Einv‖ * ‖x₁ - x₂‖ := le_of_mul_le_mul_right h1 hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hc'_pos, mul_comm]
      exact h2
  have hex : ∀ x : H, ∃ z : H, z ∈ MonotoneOperator.setResolvent (compCLMLeft E M) lam x := by
    intro x
    obtain ⟨s, hs_pos, hlt⟩ := hEinv.exists_pos_norm_one_sub_smul_lt_one zero_lt_one
    rw [one_mul] at hlt
    set t : ℝ := lam * s
    have ht_pos : 0 < t := mul_pos hlam hs_pos
    let F : H → H := fun z ↦ MonotoneOperator.resolvent M t (z + s • Einv (x - z))
    let K : ℝ≥0 := Real.toNNReal ‖(1 : H →L[ℝ] H) - s • Einv‖
    have hK_lt : K < 1 := (Real.toNNReal_lt_iff_lt_coe (norm_nonneg _)).mpr hlt
    have hres_le : ∀ w₁ w₂ : H,
        ‖MonotoneOperator.resolvent M t w₁ - MonotoneOperator.resolvent M t w₂‖ ≤ ‖w₁ - w₂‖ := by
      intro w₁ w₂
      set r₁ := MonotoneOperator.resolvent M t w₁
      set r₂ := MonotoneOperator.resolvent M t w₂
      have hm := hM.isSetMonotone (hM.sub_resolvent_mem ht_pos w₁) (hM.sub_resolvent_mem ht_pos w₂)
      rw [← smul_sub, real_inner_smul_right] at hm
      have hnn := nonneg_of_mul_nonneg_right hm (inv_pos.mpr ht_pos)
      have hrew : (w₁ - r₁) - (w₂ - r₂) = (w₁ - w₂) - (r₁ - r₂) := by abel
      rw [hrew, inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg] at hnn
      have hcs : ‖r₁ - r₂‖ ^ 2 ≤ ‖w₁ - w₂‖ * ‖r₁ - r₂‖ := by
        calc ‖r₁ - r₂‖ ^ 2 ≤ ⟪r₁ - r₂, w₁ - w₂⟫_ℝ := hnn
          _ ≤ ‖r₁ - r₂‖ * ‖w₁ - w₂‖ := real_inner_le_norm _ _
          _ = ‖w₁ - w₂‖ * ‖r₁ - r₂‖ := mul_comm _ _
      by_cases hr : r₁ = r₂
      · simp [hr]
      · have hpos : 0 < ‖r₁ - r₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
        rw [sq] at hcs
        exact le_of_mul_le_mul_right hcs hpos
    have hlip : LipschitzWith K F := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg _)]
      have hrew : (z₁ + s • Einv (x - z₁)) - (z₂ + s • Einv (x - z₂)) =
          ((1 : H →L[ℝ] H) - s • Einv) (z₁ - z₂) := by
        simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, smul_sub]
        abel
      calc ‖F z₁ - F z₂‖
          ≤ ‖(z₁ + s • Einv (x - z₁)) - (z₂ + s • Einv (x - z₂))‖ := hres_le _ _
        _ = ‖((1 : H →L[ℝ] H) - s • Einv) (z₁ - z₂)‖ := by rw [hrew]
        _ ≤ ‖(1 : H →L[ℝ] H) - s • Einv‖ * ‖z₁ - z₂‖ := ContinuousLinearMap.le_opNorm _ _
    have hcontract : ContractingWith K F := ⟨hK_lt, hlip⟩
    obtain ⟨z, hz_fix, _, _⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨z, ?_⟩
    have hspec := hM.sub_resolvent_mem ht_pos (z + s • Einv (x - z))
    have hz_eq : MonotoneOperator.resolvent M t (z + s • Einv (x - z)) = z := hz_fix.eq
    rw [hz_eq, add_sub_cancel_left] at hspec
    have hcoeff : t⁻¹ • (s • Einv (x - z)) = lam⁻¹ • Einv (x - z) := by
      rw [smul_smul]
      congr 1
      dsimp only [t]
      rw [mul_inv_rev, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
    rw [hcoeff] at hspec
    rw [MonotoneOperator.mem_setResolvent_iff_mem hlam.ne', mem_compCLMLeft_iff]
    refine ⟨lam⁻¹ • Einv (x - z), hspec, ?_⟩
    rw [map_smul]
    exact congrArg (lam⁻¹ • ·) (hE.apply_equiv_symm (x - z))
  refine ⟨fun x ↦ ?_, ⟨Real.toNNReal (‖Einv‖ / c'), ?_⟩⟩
  · obtain ⟨z, hz⟩ := hex x
    refine ⟨z, hz, fun z' hz' ↦ ?_⟩
    have h0 := hlip_rel hz' hz
    rw [sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) hc'_pos.le)]
    have hmem : ∀ x : H, MonotoneOperator.resolvent (compCLMLeft E M) lam x ∈
        MonotoneOperator.setResolvent (compCLMLeft E M) lam x := fun x ↦ by
      obtain ⟨z, hz⟩ := hex x
      exact MonotoneOperator.mem_setResolvent_iff.mpr
        (MonotoneOperator.resolvent_spec_of_exists ⟨z, MonotoneOperator.mem_setResolvent_iff.mp hz⟩)
    exact hlip_rel (hmem x₁) (hmem x₂)

/-- Generalized one-sided parallel-sum identity: for coercive $E : H \to_L H$, maximally monotone
$\mathcal{M}$, and $\lambda > 0$,
$(\mathcal{M}^{-1} + \lambda E)^{-1}(x) =
\{\lambda^{-1} E^{-1}(x - J_{\lambda E \mathcal{M}}(x))\}$. -/
theorem oneSidedParallelSum_eq_singleton {E : H →L[ℝ] H}
    (hE : IsCoerciveCLM E) {M : H → Set H}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    MonotoneOperator.opInv
        (MonotoneOperator.opAdd (MonotoneOperator.opInv M)
          (MonotoneOperator.ofFun fun y ↦ lam • E y)) x =
      {lam⁻¹ • hE.equiv.symm
        (x - MonotoneOperator.resolvent (compCLMLeft E M) lam x)} := by
  obtain ⟨z₀, hz₀, hz₀_uniq⟩ := (precondResolvent_existsUnique_and_lipschitz hE hM hlam).1 x
  have hres_mem : MonotoneOperator.resolvent (compCLMLeft E M) lam x ∈
      MonotoneOperator.setResolvent (compCLMLeft E M) lam x :=
    MonotoneOperator.mem_setResolvent_iff.mpr
      (MonotoneOperator.resolvent_spec_of_exists ⟨z₀, MonotoneOperator.mem_setResolvent_iff.mp hz₀⟩)
  set r := MonotoneOperator.resolvent (compCLMLeft E M) lam x
  ext v
  simp only [Set.mem_singleton_iff]
  change x ∈ MonotoneOperator.opAdd (MonotoneOperator.opInv M)
      (MonotoneOperator.ofFun fun y ↦ lam • E y) v ↔ _
  rw [MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨w, hw, _, rfl, hwx⟩
    have hw_res : w ∈ MonotoneOperator.setResolvent (compCLMLeft E M) lam x := by
      rw [MonotoneOperator.mem_setResolvent_iff]
      exact ⟨E v, ⟨v, hw, rfl⟩, hwx⟩
    have hwr : w = r := (hz₀_uniq w hw_res).trans (hz₀_uniq r hres_mem).symm
    rw [hwr] at hwx
    have hEv : E v = lam⁻¹ • (x - r) := by
      have h1 : lam • E v = x - r := by rw [← hwx]; abel
      calc E v = lam⁻¹ • (lam • E v) := by
            rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
        _ = lam⁻¹ • (x - r) := by rw [h1]
    calc v = hE.equiv.symm (E v) := (hE.equiv_symm_apply v).symm
      _ = hE.equiv.symm (lam⁻¹ • (x - r)) := by rw [hEv]
      _ = lam⁻¹ • hE.equiv.symm (x - r) := map_smul hE.equiv.symm _ _
  · rintro rfl
    rw [MonotoneOperator.mem_setResolvent_iff_mem hlam.ne', mem_compCLMLeft_iff] at hres_mem
    obtain ⟨u, hu, hEu⟩ := hres_mem
    have hu_eq : u = lam⁻¹ • hE.equiv.symm (x - r) := by
      calc u = hE.equiv.symm (E u) := (hE.equiv_symm_apply u).symm
        _ = hE.equiv.symm (lam⁻¹ • (x - r)) := by rw [hEu]
        _ = lam⁻¹ • hE.equiv.symm (x - r) := map_smul hE.equiv.symm _ _
    rw [hu_eq] at hu
    refine ⟨r, hu, lam • E (lam⁻¹ • hE.equiv.symm (x - r)), rfl, ?_⟩
    rw [map_smul, hE.apply_equiv_symm, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
      add_sub_cancel]

/-- **Krasnosel'skiĭ–Mann weak convergence theorem** in real Hilbert spaces: for any
$1$-Lipschitz map $F : H \to H$ with $\mathrm{Fix}(F) \ne \emptyset$, weights
$\alpha_k \in [0, 1]$ satisfying $\sum_{k=0}^\infty \alpha_k(1 - \alpha_k) = \infty$, and any
initial point $z_0 \in H$, the Krasnosel'skiĭ–Mann iterates converge weakly to a unique fixed
point $z^* \in \mathrm{Fix}(F)$. -/
theorem existsUnique_tendsto_toWeakSpace_krasnoselskiiMann {F : H → H}
    (hF : LipschitzWith 1 F) (hfix : (Function.fixedPoints F).Nonempty)
    {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hdiv : ¬ Summable (fun k ↦ α k * (1 - α k))) (z₀ : H) :
    ∃! zStar : H, zStar ∈ Function.fixedPoints F ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (krasnoselskiiMann F α z₀ k))
        atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
  have hres := tendsto_norm_sub_krasnoselskiiMann_zero hF hα0 hα1 hdiv z₀ hfix
  refine Metric.IsFejerMonotone.existsUnique_mem_and_tendsto_toWeakSpace hfix
    (isFejerMonotone_fixedPoints_krasnoselskiiMann hF hα0 hα1 z₀) fun φ hφ z hweak ↦ ?_
  exact (isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero hF hweak
    (hres.comp hφ.tendsto_atTop)).eq

end Section2Preliminaries

end Papers.arxiv_2502_01664

end
