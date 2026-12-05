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

public import «Papers».arxiv_2502_01664.Defs

/-!
# Fixed-Point Splitting for the Resolvent of $\mathcal{M}_1 + C^* \mathcal{M}_2 C$

Formalization of Subsection 3.2 of `arXiv:2502.01664v1` (`Adly-Le_2025.tex:767-868`):
- Fixed-point representation
  $J_{\lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C)}(y) =
  J_{\lambda \mathcal{M}_1}(y - \lambda C^* u)$
  for fixed points $u \in \mathrm{Fix}(\mathcal{P})$ of
  $\mathcal{P}(u) :=
  (\mathcal{M}_2)_\kappa(C J_{\lambda \mathcal{M}_1}(y - \lambda C^* u) + \kappa u)$,
  quantitative contraction inequality, and nonexpansiveness under $\lambda / \kappa \le 2/\|C\|^2$
  (Theorem 10).
- Weak dual convergence of Algorithm 3 ($u_{k+1} = (1 - \alpha_k) u_k + \alpha_k \mathcal{P}(u_k)$)
  to a fixed point $u \in \mathrm{Fix}(\mathcal{P})$ and strong primal convergence of
  $J_{\lambda \mathcal{M}_1}(y - \lambda C^* u_k)$ to
  $J_{\lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C)}(y)$ when $\inf_k \alpha_k > 0$
  (Theorem 11).

## Main declarations

- `Papers.arxiv_2502_01664.mem_fixedPoints_additiveCompositeFixedPointOp_iff`,
  `Papers.arxiv_2502_01664.nonempty_fixedPoints_additiveCompositeFixedPointOp_iff`,
  `Papers.arxiv_2502_01664.resolvent_opAdd_compAdjointOp_eq_of_mem_fixedPoints`,
  `Papers.arxiv_2502_01664.norm_additiveCompositeFixedPointOp_sub_sq_le`,
  `Papers.arxiv_2502_01664.lipschitzWith_one_additiveCompositeFixedPointOp`
- `Papers.arxiv_2502_01664.algorithm3_weak_convergence`,
  `Papers.arxiv_2502_01664.algorithm3_strong_convergence`

## Source correspondence

- `Adly-Le_2025.tex:781-838` (Theorem 10):
  `mem_fixedPoints_additiveCompositeFixedPointOp_iff`,
  `nonempty_fixedPoints_additiveCompositeFixedPointOp_iff`,
  `resolvent_opAdd_compAdjointOp_eq_of_mem_fixedPoints`,
  `norm_additiveCompositeFixedPointOp_sub_sq_le`,
  `lipschitzWith_one_additiveCompositeFixedPointOp`.
- `Adly-Le_2025.tex:848-868` (Theorem 11):
  `algorithm3_weak_convergence`, `algorithm3_strong_convergence`.

## Notes

See `README.md#formalization-notes` for the domain/range existence condition
$y \in \mathrm{rge}(I + \lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C))$
(equivalently $\mathrm{Fix}(\mathcal{P}) \ne \emptyset$) in Theorems 10 and 11, and for the
$C = 0$ convention in the step-size bound `2 / ‖C‖ ^ 2`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_01664

section Subsection32

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-! ### Fixed-Point Characterization and Nonexpansiveness for $\mathcal{P}$ -/

/-- Fixed-point characterization for $\mathcal{P}$: for maximally monotone
$\mathcal{M}_1, \mathcal{M}_2$ and $\lambda, \kappa > 0$, $u \in \mathrm{Fix}(\mathcal{P})$ if
and only if $u \in \mathcal{M}_2(C J_{\lambda \mathcal{M}_1}(y - \lambda C^* u))$. -/
theorem mem_fixedPoints_additiveCompositeFixedPointOp_iff (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₂ : MonotoneOperator.IsMaximalMonotone M₂) {lam kappa : ℝ} (hkappa : 0 < kappa)
    (y : H₁) (u : H₂) :
    u ∈ Function.fixedPoints (additiveCompositeFixedPointOp C M₁ M₂ lam kappa y) ↔
      u ∈ M₂ (C (MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u))) := by
  change additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u = u ↔
    u ∈ M₂ (C (MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u)))
  rw [additiveCompositeFixedPointOp_apply, MonotoneOperator.yosidaApprox_apply]
  set p := C (MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u))
  set z := p + kappa • u
  have harg : z - kappa • u = p := add_sub_cancel_right p (kappa • u)
  constructor
  · intro hfix
    have hres : MonotoneOperator.resolvent M₂ kappa z = p := by
      have hsmul : kappa • (kappa⁻¹ • (z - MonotoneOperator.resolvent M₂ kappa z)) = kappa • u :=
        congrArg (kappa • ·) hfix
      rw [smul_smul, mul_inv_cancel₀ hkappa.ne', one_smul] at hsmul
      calc MonotoneOperator.resolvent M₂ kappa z
          = z - (z - MonotoneOperator.resolvent M₂ kappa z) := by abel
        _ = z - kappa • u := by rw [hsmul]
        _ = p := harg
    have hspec := hM₂.sub_resolvent_mem hkappa z
    rw [hres, ← harg] at hspec
    have hz_sub : z - (z - kappa • u) = kappa • u := by abel
    rw [hz_sub, smul_smul, inv_mul_cancel₀ hkappa.ne', one_smul] at hspec
    rwa [harg] at hspec
  · intro hu
    have heq : p = MonotoneOperator.resolvent M₂ kappa z := by
      rw [hM₂.eq_resolvent_iff hkappa]
      exact ⟨u, hu, rfl⟩
    rw [← heq]
    have hz_sub : z - p = kappa • u := by rw [← harg]; abel
    rw [hz_sub, smul_smul, inv_mul_cancel₀ hkappa.ne', one_smul]

/-- Existence equivalence for fixed points of $\mathcal{P}$:
$\mathrm{Fix}(\mathcal{P}) \ne \emptyset$ if and only if
$y \in \mathrm{rge}(\mathrm{Id} + \lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C))$. -/
theorem nonempty_fixedPoints_additiveCompositeFixedPointOp_iff (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₁ : MonotoneOperator.IsMaximalMonotone M₁) (hM₂ : MonotoneOperator.IsMaximalMonotone M₂)
    {lam kappa : ℝ} (hlam : 0 < lam) (hkappa : 0 < kappa) (y : H₁) :
    (Function.fixedPoints (additiveCompositeFixedPointOp C M₁ M₂ lam kappa y)).Nonempty ↔
      y ∈ MonotoneOperator.operatorRange
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
          (MonotoneOperator.opSmul lam
            (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)))) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [mem_fixedPoints_additiveCompositeFixedPointOp_iff C hM₂ hkappa y u] at hu
    set x := MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u)
    have hx₁ : lam⁻¹ • ((y - lam • C.adjoint u) - x) ∈ M₁ x :=
      hM₁.sub_resolvent_mem hlam (y - lam • C.adjoint u)
    refine ⟨x, ?_⟩
    rw [MonotoneOperator.mem_opAdd_iff]
    refine ⟨x, rfl, y - x, ?_, add_sub_cancel x y⟩
    rw [MonotoneOperator.mem_opSmul_iff]
    refine ⟨lam⁻¹ • ((y - lam • C.adjoint u) - x) + C.adjoint u, ?_, ?_⟩
    · rw [MonotoneOperator.mem_opAdd_iff]
      exact ⟨_, hx₁, C.adjoint u, ⟨u, hu, rfl⟩, rfl⟩
    · rw [smul_add, smul_inv_smul₀ hlam.ne']
      abel
  · rintro ⟨x, hx⟩
    rw [MonotoneOperator.mem_opAdd_iff] at hx
    obtain ⟨w, hw_id, _, hw_smul, hy_eq⟩ := hx
    subst hw_id
    obtain ⟨w, hw_sum, rfl⟩ := MonotoneOperator.mem_opSmul_iff.mp hw_smul
    rw [MonotoneOperator.mem_opAdd_iff] at hw_sum
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hw_sum
    obtain ⟨u, hu, rfl⟩ := mem_compAdjointOp_iff.mp hw₂
    have hw_res : w = MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u) := by
      rw [hM₁.eq_resolvent_iff hlam]
      refine ⟨w₁, hw₁, ?_⟩
      rw [← hy_eq, smul_add]
      abel
    rw [hw_res] at hu
    exact ⟨u, (mem_fixedPoints_additiveCompositeFixedPointOp_iff C hM₂ hkappa y u).mpr hu⟩

/-- Resolvent representation formula for $\mathcal{P}$: for any fixed point
$u \in \mathrm{Fix}(\mathcal{P})$,
$J_{\lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C)}(y) =
J_{\lambda \mathcal{M}_1}(y - \lambda C^* u)$. -/
theorem resolvent_opAdd_compAdjointOp_eq_of_mem_fixedPoints (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₁ : MonotoneOperator.IsMaximalMonotone M₁) (hM₂ : MonotoneOperator.IsMaximalMonotone M₂)
    {lam kappa : ℝ} (hlam : 0 < lam) (hkappa : 0 < kappa) {y : H₁} {u : H₂}
    (hu : u ∈ Function.fixedPoints (additiveCompositeFixedPointOp C M₁ M₂ lam kappa y)) :
    MonotoneOperator.resolvent (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) lam y =
      MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u) := by
  rw [mem_fixedPoints_additiveCompositeFixedPointOp_iff C hM₂ hkappa y u] at hu
  set x := MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u)
  have hx₁ : lam⁻¹ • ((y - lam • C.adjoint u) - x) ∈ M₁ x :=
    hM₁.sub_resolvent_mem hlam (y - lam • C.adjoint u)
  refine resolvent_opAdd_compAdjointOp_eq_of_mem C hM₁.isSetMonotone hM₂.isSetMonotone hlam ?_
  rw [MonotoneOperator.mem_setResolvent_iff]
  refine ⟨lam⁻¹ • ((y - lam • C.adjoint u) - x) + C.adjoint u, ?_, ?_⟩
  · rw [MonotoneOperator.mem_opAdd_iff]
    exact ⟨_, hx₁, C.adjoint u, ⟨u, hu, rfl⟩, rfl⟩
  · rw [smul_add, smul_inv_smul₀ hlam.ne']
    abel

/-- Quantitative squared-norm descent inequality for $\mathcal{P}$:
$$\|\mathcal{P}(u_1) - \mathcal{P}(u_2)\|^2 \le \|u_1 - u_2\|^2 -
\frac{1}{\kappa^2}\Bigl(\frac{2\kappa}{\lambda} - \|C\|^2\Bigr)
\|J_{\lambda \mathcal{M}_1}(y - \lambda C^* u_1) -
  J_{\lambda \mathcal{M}_1}(y - \lambda C^* u_2)\|^2.$$
-/
theorem norm_additiveCompositeFixedPointOp_sub_sq_le (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₁ : MonotoneOperator.IsMaximalMonotone M₁) (hM₂ : MonotoneOperator.IsMaximalMonotone M₂)
    {lam kappa : ℝ} (hlam : 0 < lam) (hkappa : 0 < kappa) (y : H₁) (u₁ u₂ : H₂) :
    ‖additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u₁ -
        additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u₂‖ ^ 2 ≤
      ‖u₁ - u₂‖ ^ 2 -
        (1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2) *
          ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u₁) -
            MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u₂)‖ ^ 2 := by
  set p₁ := MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u₁)
  set p₂ := MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u₂)
  have hyos := (hM₂.lipschitzWith_yosidaApprox hkappa).dist_le_mul (C p₁ + kappa • u₁)
    (C p₂ + kappa • u₂)
  rw [dist_eq_norm, dist_eq_norm] at hyos
  change _ ≤ kappa⁻¹ * _ at hyos
  have hinner_p : ⟪C (p₁ - p₂), u₁ - u₂⟫_ℝ ≤ -lam⁻¹ * ‖p₁ - p₂‖ ^ 2 := by
    have hmono := hM₁.isSetMonotone (hM₁.sub_resolvent_mem hlam (y - lam • C.adjoint u₁))
      (hM₁.sub_resolvent_mem hlam (y - lam • C.adjoint u₂))
    have hdiff : lam⁻¹ • ((y - lam • C.adjoint u₁) - p₁) -
        lam⁻¹ • ((y - lam • C.adjoint u₂) - p₂) =
        lam⁻¹ • (-(lam • C.adjoint (u₁ - u₂)) - (p₁ - p₂)) := by
      rw [← smul_sub]
      congr 1
      calc (y - lam • C.adjoint u₁) - p₁ - ((y - lam • C.adjoint u₂) - p₂)
          = (y - y) - (lam • C.adjoint u₁ - lam • C.adjoint u₂) - (p₁ - p₂) := by abel
        _ = -(lam • C.adjoint (u₁ - u₂)) - (p₁ - p₂) := by
          rw [sub_self, zero_sub, ← smul_sub, ← map_sub]
    rw [hdiff, real_inner_smul_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
      C.adjoint_inner_right, real_inner_self_eq_norm_sq] at hmono
    have hsub_nn := nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hlam)
    have hpos : lam * ⟪C (p₁ - p₂), u₁ - u₂⟫_ℝ ≤ -(‖p₁ - p₂‖ ^ 2) := by linarith
    calc ⟪C (p₁ - p₂), u₁ - u₂⟫_ℝ = lam⁻¹ * (lam * ⟪C (p₁ - p₂), u₁ - u₂⟫_ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
      _ ≤ lam⁻¹ * (-(‖p₁ - p₂‖ ^ 2)) := mul_le_mul_of_nonneg_left hpos (inv_nonneg.mpr hlam.le)
      _ = -lam⁻¹ * ‖p₁ - p₂‖ ^ 2 := by ring
  have hsum_sq : ‖(C p₁ + kappa • u₁) - (C p₂ + kappa • u₂)‖ ^ 2 ≤
      kappa ^ 2 * ‖u₁ - u₂‖ ^ 2 - (2 * kappa / lam - ‖C‖ ^ 2) * ‖p₁ - p₂‖ ^ 2 := by
    have hrew : (C p₁ + kappa • u₁) - (C p₂ + kappa • u₂) =
        kappa • (u₁ - u₂) + C (p₁ - p₂) := by
      rw [map_sub, smul_sub]
      abel
    rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hkappa.le, mul_pow,
      real_inner_smul_left, real_inner_comm (C (p₁ - p₂)) (u₁ - u₂)]
    have hCnorm : ‖C (p₁ - p₂)‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖p₁ - p₂‖ ^ 2 := by
      calc ‖C (p₁ - p₂)‖ ^ 2 ≤ (‖C‖ * ‖p₁ - p₂‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2
        _ = ‖C‖ ^ 2 * ‖p₁ - p₂‖ ^ 2 := by ring
    have h2k : 2 * (kappa * ⟪C (p₁ - p₂), u₁ - u₂⟫_ℝ) ≤
        2 * (kappa * (-lam⁻¹ * ‖p₁ - p₂‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner_p hkappa.le) zero_le_two
    have hident : 2 * (kappa * (-lam⁻¹ * ‖p₁ - p₂‖ ^ 2)) + ‖C‖ ^ 2 * ‖p₁ - p₂‖ ^ 2 =
        -((2 * kappa / lam - ‖C‖ ^ 2) * ‖p₁ - p₂‖ ^ 2) := by
      rw [div_eq_mul_inv]
      ring
    linarith
  have hP_sq : ‖additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u₁ -
      additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u₂‖ ^ 2 ≤
      (kappa⁻¹) ^ 2 * ‖(C p₁ + kappa • u₁) - (C p₂ + kappa • u₂)‖ ^ 2 := by
    rw [additiveCompositeFixedPointOp_apply, additiveCompositeFixedPointOp_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hyos 2
  calc ‖additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u₁ -
          additiveCompositeFixedPointOp C M₁ M₂ lam kappa y u₂‖ ^ 2
      ≤ (kappa⁻¹) ^ 2 *
          (kappa ^ 2 * ‖u₁ - u₂‖ ^ 2 - (2 * kappa / lam - ‖C‖ ^ 2) * ‖p₁ - p₂‖ ^ 2) :=
        hP_sq.trans (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _))
    _ = ‖u₁ - u₂‖ ^ 2 - (1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2) * ‖p₁ - p₂‖ ^ 2 := by
        rw [mul_sub, ← mul_assoc (kappa⁻¹ ^ 2) (kappa ^ 2), ← mul_pow,
          inv_mul_cancel₀ hkappa.ne', one_pow, one_mul, inv_pow, ← one_div, ← mul_assoc]

/-- Nonexpansiveness of $\mathcal{P}$: if $\lambda / \kappa \le 2 / \|C\|^2$, then
$\mathcal{P}$ is nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_additiveCompositeFixedPointOp (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₁ : MonotoneOperator.IsMaximalMonotone M₁) (hM₂ : MonotoneOperator.IsMaximalMonotone M₂)
    {lam kappa : ℝ} (hlam : 0 < lam) (hkappa : 0 < kappa)
    (hle : lam / kappa ≤ 2 / ‖C‖ ^ 2) (y : H₁) :
    LipschitzWith 1 (additiveCompositeFixedPointOp C M₁ M₂ lam kappa y) := by
  have hcoeff : 0 ≤ 2 * kappa / lam - ‖C‖ ^ 2 := by
    by_cases hC0 : C = 0
    · simp only [hC0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
      positivity
    · have hCpos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC0)
      have h1 : (lam / kappa) * ‖C‖ ^ 2 ≤ 2 := (le_div_iff₀ hCpos).mp hle
      rw [sub_nonneg, le_div_iff₀ hlam]
      nlinarith [div_mul_cancel₀ lam hkappa.ne']
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq := norm_additiveCompositeFixedPointOp_sub_sq_le C hM₁ hM₂ hlam hkappa y u₁ u₂
  have hnonneg : 0 ≤ (1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2) *
      ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u₁) -
        MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u₂)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hcoeff) (sq_nonneg _)
  linarith

/-! ### Weak and Strong Convergence of Algorithm 3 -/

/-- Weak dual convergence of Algorithm 3: for $\lambda, \kappa > 0$ with
$\lambda / \kappa \in (0, 2/\|C\|^2)$, relaxation weights $(\alpha_k) \subset (0, 1)$ with
$\sum_{k=0}^\infty \alpha_k(1 - \alpha_k) = \infty$, and
$y \in \mathrm{rge}(\mathrm{Id} + \lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C))$, Algorithm 3
($u_{k+1} = (1 - \alpha_k) u_k + \alpha_k \mathcal{P}(u_k)$) converges weakly to a unique fixed
point $u \in \mathrm{Fix}(\mathcal{P})$ with
$J_{\lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C)}(y) =
J_{\lambda \mathcal{M}_1}(y - \lambda C^* u)$. -/
theorem algorithm3_weak_convergence (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₁ : MonotoneOperator.IsMaximalMonotone M₁) (hM₂ : MonotoneOperator.IsMaximalMonotone M₂)
    {lam kappa : ℝ} (hlam : 0 < lam) (hkappa : 0 < kappa)
    (hstep : lam / kappa ∈ Set.Ioo 0 (2 / ‖C‖ ^ 2))
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioo 0 1)
    (hdiv : ¬ Summable (fun k ↦ α k * (1 - α k)))
    {y : H₁} (hy : y ∈ MonotoneOperator.operatorRange
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
        (MonotoneOperator.opSmul lam
          (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)))))
    (u₀ : H₂) :
    ∃! u : H₂, u ∈ Function.fixedPoints (additiveCompositeFixedPointOp C M₁ M₂ lam kappa y) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₂
        (krasnoselskiiMann
          (additiveCompositeFixedPointOp C M₁ M₂ lam kappa y) α u₀ k))
        atTop (𝓝 (toWeakSpace ℝ H₂ u)) ∧
      MonotoneOperator.resolvent (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) lam y =
        MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u) := by
  have hlip := lipschitzWith_one_additiveCompositeFixedPointOp C hM₁ hM₂ hlam hkappa hstep.2.le y
  have hfix :=
    (nonempty_fixedPoints_additiveCompositeFixedPointOp_iff C hM₁ hM₂ hlam hkappa y).mpr hy
  obtain ⟨u, ⟨hu_fix, hu_tend⟩, hu_uniq⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann hlip hfix
      (fun k ↦ (hα k).1.le) (fun k ↦ (hα k).2.le) hdiv u₀
  exact ⟨u, ⟨hu_fix, hu_tend,
      resolvent_opAdd_compAdjointOp_eq_of_mem_fixedPoints C hM₁ hM₂ hlam hkappa hu_fix⟩,
    fun u' ⟨hu'_fix, hu'_tend, _⟩ ↦ hu_uniq u' ⟨hu'_fix, hu'_tend⟩⟩

/-- Strong primal convergence of Algorithm 3: under the hypotheses of
`algorithm3_weak_convergence`, if moreover $\inf_{k \ge 0} \alpha_k > 0$, then
$J_{\lambda \mathcal{M}_1}(y - \lambda C^* u_k) \to
J_{\lambda(\mathcal{M}_1 + C^* \mathcal{M}_2 C)}(y)$ strongly in $H_1$. -/
theorem algorithm3_strong_convergence (C : H₁ →L[ℝ] H₂)
    {M₁ : H₁ → Set H₁} {M₂ : H₂ → Set H₂}
    (hM₁ : MonotoneOperator.IsMaximalMonotone M₁) (hM₂ : MonotoneOperator.IsMaximalMonotone M₂)
    {lam kappa : ℝ} (hlam : 0 < lam) (hkappa : 0 < kappa)
    (hstep : lam / kappa ∈ Set.Ioo 0 (2 / ‖C‖ ^ 2))
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioo 0 1)
    (hα_inf : ∃ α_min > 0, ∀ k, α_min ≤ α k)
    {y : H₁} (hy : y ∈ MonotoneOperator.operatorRange
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
        (MonotoneOperator.opSmul lam
          (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)))))
    (u₀ : H₂) :
    Tendsto (fun k ↦ MonotoneOperator.resolvent M₁ lam
      (y - lam • C.adjoint (krasnoselskiiMann
        (additiveCompositeFixedPointOp C M₁ M₂ lam kappa y) α u₀ k)))
      atTop (𝓝 (MonotoneOperator.resolvent
        (MonotoneOperator.opAdd M₁ (compAdjointOp C M₂)) lam y)) := by
  have hC_pos : 0 < ‖C‖ ^ 2 := by
    by_contra h0
    have h0' : ‖C‖ ^ 2 = 0 := le_antisymm (not_lt.mp h0) (sq_nonneg _)
    have hempty := hstep.1.trans hstep.2
    rw [h0', div_zero] at hempty
    exact lt_irrefl 0 hempty
  have hlt2 : (lam / kappa) * ‖C‖ ^ 2 < 2 := (lt_div_iff₀ hC_pos).mp hstep.2
  have hsub_pos : 0 < 2 * kappa / lam - ‖C‖ ^ 2 := by
    rw [sub_pos, lt_div_iff₀ hlam]
    nlinarith [div_mul_cancel₀ lam hkappa.ne']
  have hgap : 0 < (1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2) :=
    mul_pos (by positivity) hsub_pos
  obtain ⟨u, hu⟩ :=
    (nonempty_fixedPoints_additiveCompositeFixedPointOp_iff C hM₁ hM₂ hlam hkappa y).mpr hy
  have hres := resolvent_opAdd_compAdjointOp_eq_of_mem_fixedPoints C hM₁ hM₂ hlam hkappa hu
  rw [hres]
  obtain ⟨α_min, hα_min_pos, hα_min_le⟩ := hα_inf
  set P := additiveCompositeFixedPointOp C M₁ M₂ lam kappa y
  set uk := krasnoselskiiMann P α u₀
  set pStar := MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint u)
  have hstep_dec : ∀ k : ℕ,
      (α_min * ((1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2))) *
        ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2 ≤
        ‖uk k - u‖ ^ 2 - ‖uk (k + 1) - u‖ ^ 2 := by
    intro k
    have hsub : uk (k + 1) - u = (1 - α k) • (uk k - u) + α k • (P (uk k) - u) := by
      simp only [uk, krasnoselskiiMann_succ, smul_sub, sub_smul, one_smul]
      abel
    have hdiff : (uk k - u) - (P (uk k) - u) = uk k - P (uk k) := by abel
    have hP_sq : ‖P (uk k) - u‖ ^ 2 ≤
        ‖uk k - u‖ ^ 2 - (1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2) *
          ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2 := by
      simpa only [P, pStar, hu.eq] using
        norm_additiveCompositeFixedPointOp_sub_sq_le C hM₁ hM₂ hlam hkappa y (uk k) u
    have hmul1 : α k * ‖P (uk k) - u‖ ^ 2 ≤
        α k * (‖uk k - u‖ ^ 2 - (1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2) *
          ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hP_sq (hα k).1.le
    have hnonneg : 0 ≤ α k * (1 - α k) * ‖uk k - P (uk k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (hα k).1.le (sub_nonneg.mpr (hα k).2.le)) (sq_nonneg _)
    have hnorm_sq : ‖uk (k + 1) - u‖ ^ 2 ≤
        ‖uk k - u‖ ^ 2 - α k * ((1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2)) *
          ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2 := by
      rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff]
      linarith
    have hmin_le : (α_min * ((1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2))) *
        ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2 ≤
        α k * ((1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2)) *
          ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hα_min_le k) hgap.le) (sq_nonneg _)
    linarith
  have hsum : Summable (fun k ↦
      ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2) := by
    have hconst : 0 < α_min * ((1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2)) :=
      mul_pos hα_min_pos hgap
    have hsum_scaled : Summable (fun k ↦
        (α_min * ((1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2))) *
          ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2) := by
      refine summable_of_sum_range_le
        (fun k ↦ mul_nonneg hconst.le (sq_nonneg _)) (c := ‖u₀ - u‖ ^ 2) fun K ↦ ?_
      calc ∑ k ∈ Finset.range K,
            (α_min * ((1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2))) *
              ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2
          ≤ ∑ k ∈ Finset.range K, (‖uk k - u‖ ^ 2 - ‖uk (k + 1) - u‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hstep_dec k
        _ = ‖uk 0 - u‖ ^ 2 - ‖uk K - u‖ ^ 2 :=
            Finset.sum_range_sub' (fun k ↦ ‖uk k - u‖ ^ 2) K
        _ ≤ ‖u₀ - u‖ ^ 2 := by
            simp only [uk, krasnoselskiiMann_zero]
            linarith [sq_nonneg ‖krasnoselskiiMann P α u₀ K - u‖]
    have hmul := hsum_scaled.mul_left (α_min * ((1 / kappa ^ 2) * (2 * kappa / lam - ‖C‖ ^ 2)))⁻¹
    refine hmul.congr fun k ↦ ?_
    exact inv_mul_cancel_left₀ hconst.ne' _
  have hsq_lim : Tendsto (fun k ↦
      ‖MonotoneOperator.resolvent M₁ lam (y - lam • C.adjoint (uk k)) - pStar‖ ^ 2)
      atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end Subsection32

end Papers.arxiv_2502_01664

end
