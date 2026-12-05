module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2507_00399.ProductGroupLLT

import Mathlib.Tactic.FinCases

/-!
# Infinite-Group Random Walk Examples: Infinite Elevator and Spitzer's Walk

Formalizes Section 5, Examples 3 and 4 of Evan Randles and Yutong Yan, *"The predicable dance of
random walk: local limit theorems on finitely-generated abelian groups"*, `arXiv:2507.00399v1`,
under standard Lean axioms:

1. **Infinite elevator $\mathbb{Z}_4 \times \mathbb{Z}$, deterministic height $p_1$** (`lines
   1697–1765`): $p_1(\pm 1, 1) = 1/2$, infinite-order support, $G_{p_1} = 2\mathbb{Z}_4 \times
   \{0\}$ of cardinality $2$ and rank $0$, $\widehat{p_1}(\alpha, \gamma) = \cos(2\pi\alpha/4)
   e^{i\gamma}$, $\Omega(p_1) = \{0, 2\} \times \mathbb{T}$, $\Theta_{p_1}(n, a, c) =
   (1 + (-1)^{n-a})\delta_{c, n}$, zero spectral radius off $\Omega(q_A)$, and the exact identity
   $p_1^{(n)}(a, c) = \Theta_{p_1}(n, a, c) / 4$ for all $n \ge 1$.
2. **Infinite elevator $\mathbb{Z}_4 \times \mathbb{Z}$, diffusive height $p_2$** (`lines
   1767–1834`): $p_2(\pm 1, 0) = p_2(0, \pm 1) = 1/4$, $G_{p_2} = \langle(1, 1), (-1, 1)\rangle$ of
   rank $1$, $\widehat{p_2}(\alpha, \beta) = (\cos(2\pi\alpha/4) + \cos\beta)/2$, $\Omega(p_2) =
   \{(0, 0), (2, \pi)\}$ of cardinality $2$, $\Theta_{p_2}(n, a, b) = 1 + (-1)^{n-a-b}$, true
   vertical marginal $\varphi_*(p_2)(0) = 1/2$, $\varphi_*(p_2)(\pm 1) = 1/4$ with variance
   $\Gamma = 1/2$ (disproving line 1787), and the uniform Gaussian LLT on line 1785.
3. **Spitzer's one/two-dimensional walk on $\mathbb{Z}^2$** (`lines 1836–1893`): $p(1, 0) = p(0, 1)
   = 1/2$ is neither irreducible, aperiodic, symmetric, nor genuinely two-dimensional, has walk
   dimension $1$, $\Omega(p) = \{(t, t) : t \in \mathbb{T}\}$, $\Theta_p(n, x, y) = \delta_{n,
   x+y}$, twisting automorphism $T(x, y) = (x, x + y)$ with marginal
   mean $1/2$ and variance $1/4$, and both uniform LLTs (`line 1880`).

## Source correspondence
* `arXiv:2507.00399v1`, Section 5, Example 3 (`\label{fig:ElevatorUp}`, lines 1697–1834) and
  Example 4 (`\label{eq:SpitzerExample1}`, lines 1836–1893).

## Formalization Notes
* In `arXiv:2507.00399v1`, Section 5, Example 3(2) (line 1787), the prose remark states that
  $\varphi_*(p_2)(b) = \sum_{a \in \mathbb{Z}_4} p_2(a, b)$ equals $1/2$ when $b = \pm 1$ and $0$
  otherwise. In fact $\varphi_*(p_2)(0) = 1/2$, $\varphi_*(p_2)(\pm 1) = 1/4$, and $0$ elsewhere
  (`toReal_elevatorDiffusiveMarginalZ`, `not_elevatorDiffusiveMarginalZ_prose_claim`), with mean
  $0$ and variance $\Gamma = 1/2$ (`walkCovMatrix_elevatorDiffusiveMarginalB`), yielding heat
  kernel $\frac{1}{\sqrt{n\pi}} e^{-b^2/n}$ (`heatKernel_elevatorDiffusiveMarginalB`) and confirming
  the displayed local limit formula on line 1785 (`exists_convPow_elevatorDiffusivePMF_approx`).
-/

public section
noncomputable section
namespace Papers.arxiv_2507_00399
open Filter MeasureTheory Multiplicative ProbabilityTheory
open scoped BigOperators ENNReal Matrix MeasureTheory NNReal Pointwise Real Topology

/-! ### Internal Uniform-Finset PMF, Isomorphism & $\mathbb{Z}_4$ Helpers -/
private instance instAddGroupFGIntLocal : AddGroup.FG ℤ :=
  Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ ℤ)
private instance instAddGroupFGOfFiniteLocal (G : Type*) [AddCommGroup G] [Finite G] :
    AddGroup.FG G := AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
private instance instAddGroupFGProdLocal (G₁ G₂ : Type*) [AddCommGroup G₁] [AddCommGroup G₂]
    [AddGroup.FG G₁] [AddGroup.FG G₂] : AddGroup.FG (G₁ × G₂) := by
  have : Module.Finite ℤ G₁ := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have : Module.Finite ℤ G₂ := Module.Finite.iff_addGroup_fg.mpr ‹_›
  exact Module.Finite.iff_addGroup_fg.mp inferInstance
private def uniformFinsetPMF {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    PMF α :=
  ⟨fun x ↦ if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0, by
    have hsum : ∑ x ∈ S, (if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) = 1 := by
      rw [Finset.sum_congr rfl fun _ hx ↦ ite_eq_left_iff.mpr fun hc ↦ absurd hx hc,
        Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)]
    exact hsum ▸ hasSum_sum_of_ne_finset_zero fun _ hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hx⟩
private lemma uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (x : α) : uniformFinsetPMF S hS x = if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := rfl
private lemma toReal_uniformFinsetPMF {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (x : α) : (uniformFinsetPMF S hS x).toReal = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [uniformFinsetPMF_apply]; split_ifs <;> simp
private lemma support_uniformFinsetPMF {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) : (uniformFinsetPMF S hS).support = (S : Set α) := by
  ext x; by_cases hx : x ∈ S <;>
    simp [PMF.mem_support_iff, uniformFinsetPMF_apply, hx, ENNReal.natCast_ne_top]
private lemma hasFiniteSecondMoment_uniformFinsetPMF {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) : HasFiniteSecondMoment (uniformFinsetPMF S hS) :=
  HasFiniteSecondMoment.of_support_finite (by rw [support_uniformFinsetPMF]; exact S.finite_toSet)
private lemma fourierTransform_uniformFinsetPMF {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DecidableEq G] (S : Finset G) (hS : S.Nonempty) (ξ : PontryaginDual (Multiplicative G)) :
    fourierTransform (uniformFinsetPMF S hS) ξ = (S.card : ℂ)⁻¹ * ∑ x ∈ S, charEval ξ x := by
  rw [fourierTransform_def, tsum_eq_sum (s := S) fun x hx ↦ by
    simp [toReal_uniformFinsetPMF, hx], Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [toReal_uniformFinsetPMF, ite_eq_left_iff.mpr fun hc ↦ absurd hx hc]; push_cast; rfl
private lemma toReal_map_uniformFinsetPMF {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (hS : S.Nonempty) (f : α → β) (y : β) :
    ((uniformFinsetPMF S hS).map f y).toReal =
      ∑ x ∈ S, if y = f x then (S.card : ℝ)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_eq_sum (s := S) fun x hx ↦ by simp [uniformFinsetPMF_apply, hx],
    ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> [exact (uniformFinsetPMF S hS).apply_ne_top x; simp]]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [uniformFinsetPMF_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hx hc]; split_ifs <;> simp
private lemma convPow_map_addEquiv_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (T : G ≃+ H) (p : PMF G) (n : ℕ) (x : G) : convPow (p.map T) n (T x) = convPow p n x := by
  have hpmf : p.map T = p.map (T : G →+ H) := PMF.ext fun _ ↦ rfl
  have hm := congrArg (fun q : PMF H ↦ q (T x)) (map_addMonoidHom_convPow (T : G →+ H) p n)
  rw [← hpmf] at hm; rw [← hm, PMF.map_apply]
  refine (tsum_eq_single x fun y hy ↦ ?_).trans (by simp)
  split_ifs with h <;> [exact absurd (T.injective h.symm) hy; rfl]
private lemma one_add_neg_one_zpow (m : ℤ) [Decidable (Even m)] :
    1 + (-1 : ℝ) ^ m = if Even m then 2 else 0 := by
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm; rw [show k + k = 2 * k by ring, zpow_mul]; norm_num
  · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hm
    rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
private lemma zmod4_eq (α : ZMod 4) : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by revert α; decide
private lemma zmod4_toCircle_vals :
    (ZMod.toCircle (0 : ZMod 4) : ℂ) = 1 ∧ (ZMod.toCircle (1 : ZMod 4) : ℂ) = Complex.I ∧
      (ZMod.toCircle (2 : ZMod 4) : ℂ) = -1 ∧ (ZMod.toCircle (3 : ZMod 4) : ℂ) = -Complex.I := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · have h := ZMod.toCircle_intCast (N := 4) 1; simp only [Int.cast_one] at h
    rw [h, show (2 : ℂ) * ↑Real.pi * Complex.I * 1 / ↑(4 : ℕ) = ↑(Real.pi / 2) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp
  · have h := ZMod.toCircle_intCast (N := 4) 2; rw [show ((2 : ℤ) : ZMod 4) = 2 from rfl] at h
    rw [h, show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(2 : ℤ) / ↑(4 : ℕ) = ↑Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  · have h := ZMod.toCircle_intCast (N := 4) (-1); rw [show ((-1 : ℤ) : ZMod 4) = 3 by decide] at h
    rw [h, show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-1 : ℤ) / ↑(4 : ℕ) =
      ↑(-(Real.pi / 2)) * Complex.I by push_cast; ring, Complex.exp_mul_I]; simp
private lemma zmod4_cos_vals :
    Real.cos (2 * Real.pi * ((0 : ZMod 4).val : ℝ) / 4) = 1 ∧
      Real.cos (2 * Real.pi * ((1 : ZMod 4).val : ℝ) / 4) = 0 ∧
      Real.cos (2 * Real.pi * ((2 : ZMod 4).val : ℝ) / 4) = -1 ∧
      Real.cos (2 * Real.pi * ((3 : ZMod 4).val : ℝ) / 4) = 0 := by
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := rfl
  refine ⟨by simp,
    by rw [hv1, Nat.cast_one, show 2 * Real.pi * 1 / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two],
    by rw [hv2, Nat.cast_ofNat, show 2 * Real.pi * 2 / 4 = Real.pi by ring, Real.cos_pi],
    by rw [hv3, Nat.cast_ofNat, show 2 * Real.pi * 3 / 4 = Real.pi / 2 + Real.pi by ring,
         Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]⟩
private lemma zmod4_toCircle_avg (α : ZMod 4) :
    ((ZMod.toCircle α : ℂ) + (ZMod.toCircle (-α) : ℂ)) / 2 =
      Real.cos (2 * Real.pi * (α.val : ℝ) / 4) := by
  obtain ⟨_, h1, h2, h3⟩ := zmod4_toCircle_vals
  obtain ⟨_, c1, c2, c3⟩ := zmod4_cos_vals
  rcases zmod4_eq α with rfl | rfl | rfl | rfl
  · simp
  · rw [show -(1 : ZMod 4) = 3 by decide, h1, h3, c1]; push_cast; ring
  · rw [show -(2 : ZMod 4) = 2 by decide, h2, c2]; push_cast; ring
  · rw [show -(3 : ZMod 4) = 1 by decide, h3, h1, c3]; push_cast; ring

/-! ### 1. Pontryagin Dual Identification for $\mathbb{Z}_4 \times \mathbb{Z}$ -/
private def zmod4ToDual (α : Multiplicative (ZMod 4)) :
    PontryaginDual (Multiplicative (ZMod 4)) where
  toFun a := ZMod.toCircle (α.toAdd * a.toAdd)
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul, mul_add, ZMod.toCircle.map_add_eq_mul]
  continuous_toFun := continuous_of_discreteTopology
private lemma zmod4ToDual_bijective : Function.Bijective zmod4ToDual := by
  have hinj : Function.Injective zmod4ToDual := fun α₁ α₂ h ↦ toAdd.injective <| by
    have h1 : ZMod.toCircle (α₁.toAdd * 1) = ZMod.toCircle (α₂.toAdd * 1) :=
      congrArg (fun χ ↦ χ (ofAdd 1)) h
    rw [mul_one, mul_one] at h1; exact ZMod.injective_toCircle h1
  have : CompactSpace (Multiplicative (ZMod 4)) := Finite.compactSpace
  have hcard : Nat.card (Multiplicative (ZMod 4)) =
      Nat.card (PontryaginDual (Multiplicative (ZMod 4))) :=
    (Nat.card_congr toAdd).trans (card_pontryaginDual_eq (ZMod 4)).symm
  have : Finite (PontryaginDual (Multiplicative (ZMod 4))) :=
    Nat.finite_of_card_ne_zero (hcard ▸ (Nat.card_pos (α := Multiplicative (ZMod 4))).ne')
  cases nonempty_fintype (PontryaginDual (Multiplicative (ZMod 4)))
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hcard⟩
/-- Canonical topological group isomorphism $\mathbb{Z}_4 \simeq \widehat{\mathbb{Z}_4}$. -/
def zmod4DualMulEquiv :
    Multiplicative (ZMod 4) ≃ₜ* PontryaginDual (Multiplicative (ZMod 4)) := by
  have : CompactSpace (Multiplicative (ZMod 4)) := Finite.compactSpace
  let e : Multiplicative (ZMod 4) ≃ PontryaginDual (Multiplicative (ZMod 4)) :=
    Equiv.ofBijective zmod4ToDual zmod4ToDual_bijective
  exact { (continuous_of_discreteTopology (f := zmod4ToDual)).homeoOfEquivCompactToT2 (f := e) with
    map_mul' := fun α₁ α₂ ↦ PontryaginDual.ext fun a ↦ by
      change ZMod.toCircle ((α₁.toAdd + α₂.toAdd) * a.toAdd) = _
      rw [add_mul, ZMod.toCircle.map_add_eq_mul]; rfl }
@[simp] theorem charEval_zmod4DualMulEquiv (α a : ZMod 4) :
    charEval (zmod4DualMulEquiv (Multiplicative.ofAdd α)) a = (ZMod.toCircle (α * a) : ℂ) := by
  rw [charEval_def]; rfl
private def intFinOneEquiv : ℤ ≃+ (Fin 1 → ℤ) where
  toFun c _ := c
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i ↦ by rw [Subsingleton.elim i 0]
  map_add' _ _ := rfl
private def zmod4IntFinOneEquiv : ZMod 4 × ℤ ≃+ ZMod 4 × (Fin 1 → ℤ) :=
  (AddEquiv.refl (ZMod 4)).prodCongr intFinOneEquiv
private def zmod4AddCircleSplitEquiv :
    Multiplicative (ZMod 4 × AddCircle (2 * Real.pi)) ≃ₜ*
      PontryaginDual (Multiplicative (ZMod 4)) × Multiplicative (Torus 1) where
  toFun q := (zmod4DualMulEquiv (ofAdd q.toAdd.1), ofAdd (fun _ ↦ q.toAdd.2))
  invFun p := ofAdd ((zmod4DualMulEquiv.symm p.1).toAdd, p.2.toAdd 0)
  left_inv q := toAdd.injective (by simp)
  right_inv p := Prod.ext (by simp)
    (toAdd.injective <| funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
  map_mul' q₁ q₂ := Prod.ext (by simp [toAdd_mul, ofAdd_add, map_mul])
    (toAdd.injective <| funext fun _ ↦ rfl)
  continuous_toFun :=
    (zmod4DualMulEquiv.continuous.comp
      (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd))).prodMk
      (continuous_ofAdd.comp (continuous_pi fun _ ↦ continuous_snd.comp continuous_toAdd))
  continuous_invFun := continuous_ofAdd.comp <|
    (continuous_toAdd.comp (zmod4DualMulEquiv.symm.continuous.comp continuous_fst)).prodMk
      ((continuous_apply 0).comp (continuous_toAdd.comp continuous_snd))

/-- Canonical topological group isomorphism $\mathbb{Z}_4 \times \mathbb{T} \simeq
\widehat{\mathbb{Z}_4 \times \mathbb{Z}}$. -/
def zmod4IntDualEquiv :
    Multiplicative (ZMod 4 × AddCircle (2 * Real.pi)) ≃ₜ*
      PontryaginDual (Multiplicative (ZMod 4 × ℤ)) :=
  zmod4AddCircleSplitEquiv.trans ((abDualEquiv (ZMod 4) 1).trans (dualEquiv zmod4IntFinOneEquiv))

/-- Character evaluation formula for `zmod4IntDualEquiv` on $\mathbb{Z}_4 \times \mathbb{T}$. -/
@[simp] theorem charEval_zmod4IntDualEquiv (α : ZMod 4) (γ : AddCircle (2 * Real.pi))
    (a : ZMod 4) (c : ℤ) :
    charEval (zmod4IntDualEquiv (Multiplicative.ofAdd (α, γ))) (a, c) =
      (ZMod.toCircle (α * a) : ℂ) * ((AddCircle.homeomorphCircle' γ ^ c : Circle) : ℂ) := by
  rw [zmod4IntDualEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply,
    dualEquiv_apply, charEval_dualMap]
  change charEval (abDualEquiv (ZMod 4) 1 (zmod4DualMulEquiv (ofAdd α), ofAdd (fun _ ↦ γ)))
    (a, fun _ ↦ c) = _
  rw [charEval_abDualEquiv, charEval_zmod4DualMulEquiv, charEval_def, torusDualEquiv_apply,
    Fin.prod_univ_one]
  rfl

/-- Real-angle character evaluation formula for `zmod4IntDualEquiv` at `(α, (γ : AddCircle 2π))`. -/
theorem charEval_zmod4IntDualEquiv_real (α : ZMod 4) (γ : ℝ) (a : ZMod 4) (c : ℤ) :
    charEval (zmod4IntDualEquiv (Multiplicative.ofAdd (α, (γ : AddCircle (2 * Real.pi))))) (a, c) =
      (ZMod.toCircle (α * a) : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (γ : ℂ)) := by
  rw [charEval_zmod4IntDualEquiv]; congr 1
  have hexp : AddCircle.homeomorphCircle' (γ : AddCircle (2 * Real.pi)) ^ c =
      Circle.exp ((c : ℝ) * γ) := by
    rw [AddCircle.homeomorphCircle'_apply_mk]
    induction c using Int.induction_on with
    | zero => simp [Circle.exp_zero]
    | succ k ih => rw [zpow_add, zpow_one, ih, ← Circle.exp_add]; push_cast; ring_nf
    | pred k ih =>
      rw [zpow_sub, zpow_one, ih, ← Circle.exp_neg, ← Circle.exp_add]; push_cast; ring_nf
  rw [hexp, Circle.coe_exp]; congr 1; push_cast; ring

/-! ### 2. Section 5, Example 3(1): Deterministic-Height Elevator Walk $p_1$ (`lines 1699–1765`) -/
private def elevatorUpFinset : Finset (ZMod 4 × ℤ) := {(1, 1), (-1, 1)}
private lemma elevatorUpFinset_nonempty : elevatorUpFinset.Nonempty :=
  ⟨(1, 1), by simp [elevatorUpFinset]⟩
private lemma card_elevatorUpFinset : elevatorUpFinset.card = 2 := by decide

/-- Driving probability mass function $p_1$ on $\mathbb{Z}_4 \times \mathbb{Z}$ with
$p_1(\pm 1, 1) = 1/2$ and $0$ elsewhere (lines 1699–1705). -/
def elevatorUpPMF : PMF (ZMod 4 × ℤ) :=
  uniformFinsetPMF elevatorUpFinset elevatorUpFinset_nonempty

/-- Real probability mass formula for `elevatorUpPMF`. -/
theorem toReal_elevatorUpPMF (x : ZMod 4 × ℤ) :
    (elevatorUpPMF x).toReal = if x = (1, 1) ∨ x = (-1, 1) then 1 / 2 else 0 := by
  rw [elevatorUpPMF, toReal_uniformFinsetPMF, card_elevatorUpFinset]
  by_cases h : x = (1, 1) ∨ x = (-1, 1) <;> simp [elevatorUpFinset, h]

/-- Support `{(1, 1), (-1, 1)}` of `elevatorUpPMF`. -/
@[simp] theorem support_elevatorUpPMF : elevatorUpPMF.support = {(1, 1), (-1, 1)} := by
  rw [elevatorUpPMF, support_uniformFinsetPMF]; simp [elevatorUpFinset]

/-- Every support element of `elevatorUpPMF` has infinite additive order (line 1697). -/
theorem not_isOfFinAddOrder_of_mem_support_elevatorUpPMF {x : ZMod 4 × ℤ}
    (hx : x ∈ elevatorUpPMF.support) : ¬ IsOfFinAddOrder x := by
  rw [support_elevatorUpPMF] at hx; intro hfin
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  have h2 := congrArg Prod.snd h0; rcases hx with rfl | rfl <;> simp [hn.ne'] at h2

/-- `elevatorUpPMF` belongs to $\mathcal{M}_2(\mathbb{Z}_4 \times \mathbb{Z})$ (line 1699). -/
theorem hasFiniteSecondMoment_elevatorUpPMF : HasFiniteSecondMoment elevatorUpPMF :=
  hasFiniteSecondMoment_uniformFinsetPMF elevatorUpFinset elevatorUpFinset_nonempty

/-- Walk subgroup $G_{p_1} = 2\mathbb{Z}_4 \times \{0\}$ of `elevatorUpPMF` (line 1707). -/
theorem walkSubgroup_elevatorUpPMF :
    walkSubgroup elevatorUpPMF = (AddSubgroup.zmultiples (2 : ZMod 4)).prod ⊥ := by
  have hx₀ : ((-1, 1) : ZMod 4 × ℤ) ∈ elevatorUpPMF.support := by simp
  rw [walkSubgroup_eq_closure_sub hx₀, support_elevatorUpPMF]
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨x, rfl | rfl, rfl⟩
    · exact ⟨⟨1, by decide⟩, by simp⟩
    · simp
  · rintro ⟨a, c⟩ hprod
    obtain ⟨⟨k, rfl⟩, hc⟩ := AddSubgroup.mem_prod.mp hprod
    rw [show c = 0 from AddSubgroup.mem_bot.mp hc]
    have hmem : ((2 : ZMod 4), (0 : ℤ)) ∈ AddSubgroup.closure
        ((· - ((-1, 1) : ZMod 4 × ℤ)) '' ({(1, 1), (-1, 1)} : Set (ZMod 4 × ℤ))) :=
      AddSubgroup.subset_closure ⟨(1, 1), Or.inl rfl, by ext <;> decide⟩
    simpa [Prod.smul_mk] using zsmul_mem hmem k

/-- Membership criterion `(a, c) ∈ walkSubgroup elevatorUpPMF ↔ (a = 0 ∨ a = 2) ∧ c = 0`. -/
theorem mem_walkSubgroup_elevatorUpPMF_iff (a : ZMod 4) (c : ℤ) :
    (a, c) ∈ walkSubgroup elevatorUpPMF ↔ (a = 0 ∨ a = 2) ∧ c = 0 := by
  rw [walkSubgroup_elevatorUpPMF, AddSubgroup.mem_prod, AddSubgroup.mem_bot]
  refine and_congr_left fun _ ↦ ?_; dsimp only
  rcases zmod4_eq a with rfl | rfl | rfl | rfl
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, zero_zsmul _⟩⟩
  · refine ⟨fun ⟨k, hk⟩ ↦ ?_, by decide⟩
    have h0 := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) hk
    rw [map_zsmul, show ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 by decide, smul_zero] at h0
    exact absurd h0 (by decide)
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, one_zsmul _⟩⟩
  · refine ⟨fun ⟨k, hk⟩ ↦ ?_, by decide⟩
    have h0 := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) hk
    rw [map_zsmul, show ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 by decide, smul_zero] at h0
    exact absurd h0 (by decide)

/-- `walkSubgroup elevatorUpPMF` has cardinality `2`. -/
theorem card_walkSubgroup_elevatorUpPMF : Nat.card (walkSubgroup elevatorUpPMF) = 2 := by
  let f : Bool → walkSubgroup elevatorUpPMF := fun b ↦
    if b then ⟨(2, 0), (mem_walkSubgroup_elevatorUpPMF_iff 2 0).mpr ⟨Or.inr rfl, rfl⟩⟩
    else ⟨(0, 0), (mem_walkSubgroup_elevatorUpPMF_iff 0 0).mpr ⟨Or.inl rfl, rfl⟩⟩
  have hbij : Function.Bijective f := ⟨fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> first | rfl |
      exact absurd (congrArg (fun u : walkSubgroup elevatorUpPMF ↦ u.1.1) h) (by decide),
    fun ⟨⟨a, c⟩, hm⟩ ↦ by
      obtain ⟨rfl | rfl, rfl⟩ := (mem_walkSubgroup_elevatorUpPMF_iff a c).mp hm
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij).symm).trans (by simp)

/-- `walkSubgroup elevatorUpPMF` is finite. -/
theorem finite_walkSubgroup_elevatorUpPMF : Finite (walkSubgroup elevatorUpPMF) :=
  Nat.finite_of_card_ne_zero (by rw [card_walkSubgroup_elevatorUpPMF]; decide)
/-- `walkSubgroup elevatorUpPMF` is rank-free: $\mathrm{rank}(G_{p_1}) = 0$ (line 1707). -/
theorem finrank_walkSubgroup_elevatorUpPMF :
    Module.finrank ℤ (walkSubgroup elevatorUpPMF) = 0 :=
  (finrank_eq_zero_iff_finite (walkSubgroup elevatorUpPMF)).mpr finite_walkSubgroup_elevatorUpPMF
/-- Fourier transform $\widehat{p_1}(\alpha, \gamma) = \cos(2\pi\alpha/4) e^{i\gamma}$
(line 1709). -/
theorem fourierTransform_elevatorUpPMF (α : ZMod 4) (γ : ℝ) :
    fourierTransform elevatorUpPMF
        (zmod4IntDualEquiv (Multiplicative.ofAdd (α, (γ : AddCircle (2 * Real.pi))))) =
      (Real.cos (2 * Real.pi * (α.val : ℝ) / 4) : ℂ) * Complex.exp (Complex.I * (γ : ℂ)) := by
  rw [elevatorUpPMF, fourierTransform_uniformFinsetPMF, card_elevatorUpFinset]
  dsimp only [elevatorUpFinset]
  rw [Finset.sum_pair (by decide : ((1, 1) : ZMod 4 × ℤ) ≠ (-1, 1)),
    charEval_zmod4IntDualEquiv_real, charEval_zmod4IntDualEquiv_real]
  simp only [mul_one, mul_neg, Int.cast_one, ← zmod4_toCircle_avg α]; push_cast; ring
/-- Phase subgroup characterization $\Omega(p_1) = \{0, 2\} \times \mathbb{T}$ (line 1711). -/
theorem mem_omegaSubgroup_elevatorUpPMF_iff (α : ZMod 4) (γ : AddCircle (2 * Real.pi)) :
    zmod4IntDualEquiv (Multiplicative.ofAdd (α, γ)) ∈ omegaSubgroup elevatorUpPMF ↔
      α = 0 ∨ α = 2 := by
  rw [mem_omegaSubgroup_iff_forall_walkSubgroup]
  refine ⟨fun h ↦ ?_, fun ha ⟨a, c⟩ hm ↦ ?_⟩
  · have h20 := h (2, 0) ((mem_walkSubgroup_elevatorUpPMF_iff 2 0).mpr ⟨Or.inr rfl, rfl⟩)
    rw [charEval_zmod4IntDualEquiv, zpow_zero, Circle.coe_one, mul_one] at h20
    have hz : α * 2 = 0 := ZMod.injective_toCircle
      (Circle.ext (h20.trans Circle.coe_one.symm) |>.trans ZMod.toCircle.map_zero_eq_one.symm)
    rcases zmod4_eq α with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hz (by decide)
  · obtain ⟨rfl | rfl, rfl⟩ := (mem_walkSubgroup_elevatorUpPMF_iff a c).mp hm
    · simp
    · rcases ha with rfl | rfl <;> simp [show ((2 : ZMod 4) * 2 : ZMod 4) = 0 by decide]
private def elevatorToModelZero : ZMod 4 × ℤ ≃+ ModelGroup (ZMod 4) 0 1 where
  toFun x := (x.1, 0, fun _ ↦ x.2)
  invFun h := (h.1, h.2.2 0)
  left_inv _ := rfl
  right_inv := fun ⟨_, _b, _c⟩ ↦ Prod.ext rfl (Prod.ext (funext fun i ↦ Fin.elim0 i)
    (funext fun j ↦ by rw [Subsingleton.elim j 0]))
  map_add' _ _ := Prod.ext rfl (Prod.ext (funext fun i ↦ Fin.elim0 i) rfl)
private lemma hasConstThirdFactor_elevatorUpModel :
    HasConstThirdFactor (elevatorUpPMF.map elevatorToModelZero) (fun _ ↦ 1) := by
  rw [hasConstThirdFactor_iff]; intro h hh
  rw [PMF.support_map, support_elevatorUpPMF] at hh; rcases hh with ⟨_, rfl | rfl, rfl⟩ <;> rfl
/-- Horizontal $\mathbb{Z}_4$-marginal $q_A(a) = \sum_{c \in \mathbb{Z}} p_1(a, c)$ (line 1707). -/
def elevatorUpMarginalA : PMF (ZMod 4) :=
  elevatorUpPMF.map (AddMonoidHom.fst (ZMod 4) ℤ)
private def zmod4ProdFin0Equiv : ZMod 4 × (Fin 0 → ℤ) ≃+ ZMod 4 where
  toFun := Prod.fst
  invFun a := (a, 0)
  left_inv := fun ⟨_, _b⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
  right_inv _ := rfl
  map_add' _ _ := rfl
private lemma projAB_elevatorUpModel_map :
    (projAB (elevatorUpPMF.map elevatorToModelZero)).map zmod4ProdFin0Equiv =
      elevatorUpMarginalA := by
  rw [projAB_def, PMF.map_comp, PMF.map_comp, elevatorUpMarginalA]
  exact congrArg (PMF.map · elevatorUpPMF)
    (funext fun ⟨_, _⟩ ↦ by simp [zmod4ProdFin0Equiv, elevatorToModelZero])
/-- Real probability mass formula for `elevatorUpMarginalA`. -/
theorem toReal_elevatorUpMarginalA (a : ZMod 4) :
    (elevatorUpMarginalA a).toReal = if a = 1 ∨ a = -1 then 1 / 2 else 0 := by
  have heq : elevatorUpMarginalA a = elevatorUpPMF (a, 1) := by
    rw [elevatorUpMarginalA, PMF.map_apply]
    refine (tsum_eq_single (a, 1) fun x hx ↦ ?_).trans ?_
    · split_ifs with h
      · refine not_not.mp ((elevatorUpPMF.mem_support_iff x).not.mp fun hm ↦ hx ?_)
        rcases (support_elevatorUpPMF ▸ hm) with rfl | rfl <;> simp_all
      · rfl
    · split_ifs with h <;> [rfl; exact absurd rfl h]
  rw [heq, toReal_elevatorUpPMF]; simp
/-- Fourier transform $\widehat{q_A}(\alpha) = \cos(2\pi\alpha/4)$ on $\mathbb{Z}_4$ (line 1721). -/
theorem fourierTransform_elevatorUpMarginalA (α : ZMod 4) :
    fourierTransform elevatorUpMarginalA (zmod4DualMulEquiv (Multiplicative.ofAdd α)) =
      Real.cos (2 * Real.pi * (α.val : ℝ) / 4) := by
  rw [elevatorUpMarginalA, fourierTransform_map_addMonoidHom]
  have hdual : dualMap (AddMonoidHom.fst (ZMod 4) ℤ) (zmod4DualMulEquiv (Multiplicative.ofAdd α)) =
      zmod4IntDualEquiv (Multiplicative.ofAdd (α, ((0 : ℝ) : AddCircle (2 * Real.pi)))) := by
    refine PontryaginDual.ext fun x ↦ ?_
    rw [← ofAdd_toAdd x, dualMap_apply]; apply Circle.ext
    rw [← charEval_def, ← charEval_def, charEval_zmod4DualMulEquiv, charEval_zmod4IntDualEquiv_real]
    simp
  rw [hdual, fourierTransform_elevatorUpPMF]; simp
/-- Phase subgroup of `elevatorUpMarginalA` consists of `0` and `2` in `ZMod 4`. -/
theorem mem_omegaSubgroup_elevatorUpMarginalA_iff (α : ZMod 4) :
    zmod4DualMulEquiv (Multiplicative.ofAdd α) ∈ omegaSubgroup elevatorUpMarginalA ↔
      α = 0 ∨ α = 2 := by
  rw [mem_omegaSubgroup, fourierTransform_elevatorUpMarginalA, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨c0, c1, c2, c3⟩ := zmod4_cos_vals
  rcases zmod4_eq α with rfl | rfl | rfl | rfl
  · rw [c0, abs_one]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  · rw [c1, abs_zero]; exact ⟨fun h ↦ absurd h one_ne_zero.symm, by decide⟩
  · rw [c2, abs_neg, abs_one]; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
  · rw [c3, abs_zero]; exact ⟨fun h ↦ absurd h one_ne_zero.symm, by decide⟩
private lemma fourierTransform_elevatorUpMarginalA_eq_zero_of_notMem
    {ξ : PontryaginDual (Multiplicative (ZMod 4))}
    (hξ : ξ ∉ omegaSubgroup elevatorUpMarginalA) :
    fourierTransform elevatorUpMarginalA ξ = 0 := by
  obtain ⟨α, rfl⟩ : ∃ α : ZMod 4, zmod4DualMulEquiv (Multiplicative.ofAdd α) = ξ :=
    ⟨(zmod4DualMulEquiv.symm ξ).toAdd, by simp⟩
  have hnot := (mem_omegaSubgroup_elevatorUpMarginalA_iff α).not.mp hξ
  rw [fourierTransform_elevatorUpMarginalA]
  obtain ⟨_, c1, _, c3⟩ := zmod4_cos_vals
  rcases zmod4_eq α with rfl | rfl | rfl | rfl
  · exact absurd (Or.inl rfl) hnot
  · rw [c1, Complex.ofReal_zero]
  · exact absurd (Or.inr rfl) hnot
  · rw [c3, Complex.ofReal_zero]
/-- Spectral radius $\rho = \max\{|\widehat{q_A}(\alpha)| : \alpha \notin \Omega(q_A)\} = 0$
(line 1721). -/
theorem sSup_norm_fourierTransform_compl_elevatorUpMarginalA :
    sSup ((fun ξ : PontryaginDual (Multiplicative (ZMod 4)) ↦
      ‖fourierTransform elevatorUpMarginalA ξ‖) ''
        (omegaSubgroup elevatorUpMarginalA : Set _)ᶜ) = 0 := by
  have h1 : zmod4DualMulEquiv (Multiplicative.ofAdd (1 : ZMod 4)) ∉
      omegaSubgroup elevatorUpMarginalA := by
    rw [mem_omegaSubgroup_elevatorUpMarginalA_iff]; decide
  have himg : ((fun ξ ↦ ‖fourierTransform elevatorUpMarginalA ξ‖) ''
      (omegaSubgroup elevatorUpMarginalA : Set _)ᶜ) = {0} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨_, h1, by
      dsimp only; rw [fourierTransform_elevatorUpMarginalA_eq_zero_of_notMem h1, norm_zero]⟩)
    rintro _ ⟨ξ, hξ, rfl⟩; dsimp only
    rw [Set.mem_singleton_iff, fourierTransform_elevatorUpMarginalA_eq_zero_of_notMem hξ, norm_zero]
  rw [himg, csSup_singleton]
/-- `finiteSpectralRadius elevatorUpMarginalA = 0` (line 1721). -/
theorem finiteSpectralRadius_elevatorUpMarginalA :
    finiteSpectralRadius elevatorUpMarginalA = 0 := by
  rw [finiteSpectralRadius_def]; exact sSup_norm_fourierTransform_compl_elevatorUpMarginalA
private lemma card_omega_elevatorUpMarginalA :
    Nat.card (omegaSubgroup elevatorUpMarginalA) = 2 := by
  let f : Bool → omegaSubgroup elevatorUpMarginalA := fun b ↦
    if b then ⟨zmod4DualMulEquiv (ofAdd 2),
      (mem_omegaSubgroup_elevatorUpMarginalA_iff 2).mpr (Or.inr rfl)⟩
    else ⟨zmod4DualMulEquiv (ofAdd 0),
      (mem_omegaSubgroup_elevatorUpMarginalA_iff 0).mpr (Or.inl rfl)⟩
  have hbij : Function.Bijective f := ⟨fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · have hv : (0 : ZMod 4) = 2 :=
        toAdd.injective (zmod4DualMulEquiv.injective (Subtype.ext_iff.mp h))
      exact absurd hv (by decide)
    · have hv : (2 : ZMod 4) = 0 :=
        toAdd.injective (zmod4DualMulEquiv.injective (Subtype.ext_iff.mp h))
      exact absurd hv (by decide)
    · rfl,
    fun ⟨ξ, hξ⟩ ↦ by
      obtain ⟨α, rfl⟩ : ∃ α : ZMod 4, zmod4DualMulEquiv (ofAdd α) = ξ :=
        ⟨(zmod4DualMulEquiv.symm ξ).toAdd, by simp⟩
      rcases (mem_omegaSubgroup_elevatorUpMarginalA_iff α).mp hξ with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij).symm).trans (by simp)
private lemma card_torsion_quotient_elevatorUpPMF :
    Nat.card (AddCommGroup.torsion ((ZMod 4 × ℤ) ⧸ walkSubgroup elevatorUpPMF)) = 2 := by
  let q := elevatorUpPMF.map elevatorToModelZero
  have hcard_qAB : Nat.card (omegaSubgroup (projAB q)) = 2 :=
    (Nat.card_congr (omegaEquiv zmod4ProdFin0Equiv (projAB q)).toEquiv.symm).trans
      (projAB_elevatorUpModel_map ▸ card_omega_elevatorUpMarginalA)
  have : Finite (omegaSubgroup (projAB q)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_qAB]; decide)
  have htor_q :=
    natCard_torsion_quotient_walkSubgroup_eq_card_omega_projAB hasConstThirdFactor_elevatorUpModel
  rw [hcard_qAB] at htor_q
  have hd0 := danceFn_map_addEquiv elevatorToModelZero elevatorUpPMF 0 0
  rw [map_zero, danceFn_zero_zero, danceFn_zero_zero] at hd0
  exact Nat.cast_injective (R := ℝ) (hd0.symm.trans (by exact_mod_cast htor_q))
/-- Canonical Haar measure total mass $\omega_{p_1}(\Omega(p_1)) = 2$ (line 1712). -/
theorem canonicalOmegaMeasure_elevatorUpPMF_real_univ :
    (canonicalOmegaMeasure elevatorUpPMF).real Set.univ = 2 := by
  rw [canonicalOmegaMeasure_real_univ, card_torsion_quotient_elevatorUpPMF]; norm_num
/-- Dance function $\Theta_{p_1}(n, a, c)$ in parity-indicator form (lines 1713–1716). -/
theorem danceFn_elevatorUpPMF (n : ℕ) (a : ZMod 4) (c : ℤ) :
    danceFn elevatorUpPMF n (a, c) =
      if c = (n : ℤ) then (if Even (n + a.val) then 2 else 0) else 0 := by
  have hx₀ : ((-1, 1) : ZMod 4 × ℤ) ∈ elevatorUpPMF.support := by simp
  rw [danceFn_eq_indicator hx₀, card_torsion_quotient_elevatorUpPMF]
  have hmem : (a, c) - n • ((-1, 1) : ZMod 4 × ℤ) ∈ walkSubgroup elevatorUpPMF ↔
      c = (n : ℤ) ∧ Even (n + a.val) := by
    have hpt : (a, c) - n • ((-1, 1) : ZMod 4 × ℤ) = (a - n • (-1 : ZMod 4), c - (n : ℤ)) := by
      ext <;> simp
    rw [hpt, mem_walkSubgroup_elevatorUpPMF_iff, sub_eq_zero (a := c), and_comm]
    refine and_congr_right fun _ ↦ ?_
    have ha : a - n • (-1 : ZMod 4) = ((n + a.val : ℕ) : ZMod 4) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      simp [nsmul_eq_mul, sub_neg_eq_add, add_comm]
    rw [ha, ← ZMod.natCast_mod (n + a.val) 4, Nat.even_iff]
    set r := (n + a.val) % 4
    have hr4 : r < 4 := Nat.mod_lt _ (by decide)
    have hr2 : (n + a.val) % 2 = r % 2 := (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)).symm
    rw [hr2]; interval_cases r <;> decide
  by_cases hc : c = (n : ℤ)
  · by_cases he : Even (n + a.val)
    · rw [Set.indicator_of_mem (hmem.mpr ⟨hc, he⟩)]; simp [hc, he]
    · rw [Set.indicator_of_notMem (fun h ↦ he (hmem.mp h).2)]; simp [hc, he]
  · rw [Set.indicator_of_notMem (fun h ↦ hc (hmem.mp h).1)]; simp [hc]
/-- Dance function $\Theta_{p_1}(n, a, c) = (1 + (-1)^{n - a}) \delta_{c, n}$ matching line 1715. -/
theorem danceFn_elevatorUpPMF_eq_pow (n : ℕ) (a : ZMod 4) (c : ℤ) :
    danceFn elevatorUpPMF n (a, c) =
      if c = (n : ℤ) then 1 + (-1 : ℝ) ^ ((n : ℤ) - (a.val : ℤ)) else 0 := by
  rw [danceFn_elevatorUpPMF, one_add_neg_one_zpow]
  have hpar : Even ((n : ℤ) - (a.val : ℤ)) ↔ Even (n + a.val) := by
    rw [show (n : ℤ) - (a.val : ℤ) = ((n + a.val : ℕ) : ℤ) - 2 * (a.val : ℤ) by push_cast; ring,
      Int.even_sub, iff_true_intro (even_two_mul _), iff_true, Int.even_natCast]
  exact if_congr Iff.rfl (if_congr hpar.symm rfl rfl) rfl
/-- Exact zero-error local limit identity $p_1^{(n)}(a, c) = \Theta_{p_1}(n, a, c) / 4$ for all
$n \ge 1$ and $(a, c) \in \mathbb{Z}_4 \times \mathbb{Z}$ (lines 1719–1721). -/
theorem convPow_elevatorUpPMF_toReal_eq {n : ℕ} (hn : 1 ≤ n) (a : ZMod 4) (c : ℤ) :
    (convPow elevatorUpPMF n (a, c)).toReal = danceFn elevatorUpPMF n (a, c) / 4 := by
  classical
  have hmarginal (x : ZMod 4) :
      (convPow elevatorUpMarginalA n x).toReal = danceFn elevatorUpMarginalA n x / 4 := by
    have : CompactSpace (Multiplicative (ZMod 4)) := Finite.compactSpace
    let f : PontryaginDual (Multiplicative (ZMod 4)) → ℂ :=
      fun ξ ↦ fourierTransform elevatorUpMarginalA ξ ^ n * charEval ξ (-x)
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (· ∈ omegaSubgroup elevatorUpMarginalA) f).symm
    have homega : ∑ ξ ∈ Finset.univ.filter (· ∈ omegaSubgroup elevatorUpMarginalA), f ξ =
        (danceFn elevatorUpMarginalA n x : ℂ) :=
      (Finset.sum_subtype _ (fun ξ ↦ Finset.mem_filter_univ ξ) f).trans
        (ofReal_danceFn_eq_sum elevatorUpMarginalA n x).symm
    have hcompl : ∑ ξ ∈ Finset.univ.filter (· ∉ omegaSubgroup elevatorUpMarginalA), f ξ = 0 :=
      Finset.sum_eq_zero fun ξ hξ ↦ by
        dsimp [f]
        rw [fourierTransform_elevatorUpMarginalA_eq_zero_of_notMem (Finset.mem_filter.mp hξ).2,
          zero_pow (by omega : n ≠ 0), zero_mul]
    have eqC := convPow_toReal_eq_sum_pontryaginDual elevatorUpMarginalA n x
    rw [hsplit, homega, hcompl, add_zero, show Nat.card (ZMod 4) = 4 by simp] at eqC
    exact Complex.ofReal_injective (eqC.trans (by push_cast; ring))
  let q := elevatorUpPMF.map elevatorToModelZero
  have hc₀ := hasConstThirdFactor_elevatorUpModel
  rw [(convPow_map_addEquiv_apply elevatorToModelZero elevatorUpPMF n (a, c)).symm.trans
      (convPow_modelGroup_eq hc₀ n a 0 (fun _ ↦ c)),
    (danceFn_map_addEquiv elevatorToModelZero elevatorUpPMF n (a, c)).symm.trans
      (danceFn_modelGroup_eq hc₀ n a 0 (fun _ ↦ c))]
  split_ifs with hc
  · have h1 : convPow (projAB q) n (a, 0) = convPow elevatorUpMarginalA n a := by
      rw [← projAB_elevatorUpModel_map]
      exact (convPow_map_addEquiv_apply zmod4ProdFin0Equiv (projAB q) n (a, 0)).symm
    have h2 : danceFn (projAB q) n (a, 0) = danceFn elevatorUpMarginalA n a := by
      rw [← projAB_elevatorUpModel_map]
      exact (danceFn_map_addEquiv zmod4ProdFin0Equiv (projAB q) n (a, 0)).symm
    rw [h1, h2, hmarginal a]
  · simp
/-- For every $n \ge 1$, $\mathrm{supp}(p_1^{(n)}) = \mathrm{supp}(\Theta_{p_1}(n, \cdot))$
(Figure 7, lines 1721 and 1764). -/
theorem support_convPow_elevatorUpPMF_eq {n : ℕ} (hn : 1 ≤ n) :
    (convPow elevatorUpPMF n).support = Function.support (danceFn elevatorUpPMF n) := by
  ext ⟨a, c⟩
  have hnt := (convPow elevatorUpPMF n).apply_ne_top (a, c)
  have hiff : convPow elevatorUpPMF n (a, c) ≠ 0 ↔ (convPow elevatorUpPMF n (a, c)).toReal ≠ 0 :=
    ⟨fun h0 ↦ ENNReal.toReal_ne_zero.mpr ⟨h0, hnt⟩, fun hr ↦ (ENNReal.toReal_ne_zero.mp hr).1⟩
  rw [PMF.mem_support_iff, Function.mem_support, hiff, convPow_elevatorUpPMF_toReal_eq hn]
  exact ⟨fun h h0 ↦ h (by rw [h0, zero_div]), fun h h0 ↦ h (by linarith)⟩

/-! ### 3. Section 5, Example 3(2): Diffusive Elevator Walk $p_2$ (`lines 1767–1834`) -/
private def elevatorDiffusiveFinset : Finset (ZMod 4 × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
private lemma elevatorDiffusiveFinset_nonempty : elevatorDiffusiveFinset.Nonempty :=
  ⟨(1, 0), by simp [elevatorDiffusiveFinset]⟩
private lemma card_elevatorDiffusiveFinset : elevatorDiffusiveFinset.card = 4 := by decide
/-- Driving probability mass function $p_2$ on $\mathbb{Z}_4 \times \mathbb{Z}$ with
$p_2(\pm 1, 0) = p_2(0, \pm 1) = 1/4$ and $0$ elsewhere (lines 1767–1774). -/
def elevatorDiffusivePMF : PMF (ZMod 4 × ℤ) :=
  uniformFinsetPMF elevatorDiffusiveFinset elevatorDiffusiveFinset_nonempty
/-- Real probability mass formula for `elevatorDiffusivePMF`. -/
theorem toReal_elevatorDiffusivePMF (x : ZMod 4 × ℤ) :
    (elevatorDiffusivePMF x).toReal =
      if x = (1, 0) ∨ x = (-1, 0) ∨ x = (0, 1) ∨ x = (0, -1) then 1 / 4 else 0 := by
  rw [elevatorDiffusivePMF, toReal_uniformFinsetPMF, card_elevatorDiffusiveFinset]
  by_cases h : x = (1, 0) ∨ x = (-1, 0) ∨ x = (0, 1) ∨ x = (0, -1) <;>
    simp [elevatorDiffusiveFinset, h]
/-- Support `{(1, 0), (-1, 0), (0, 1), (0, -1)}` of `elevatorDiffusivePMF`. -/
@[simp] theorem support_elevatorDiffusivePMF :
    elevatorDiffusivePMF.support = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  rw [elevatorDiffusivePMF, support_uniformFinsetPMF]; simp [elevatorDiffusiveFinset]
/-- `elevatorDiffusivePMF` is symmetric: $p_2(-x) = p_2(x)$. -/
theorem isSymmetricWalk_elevatorDiffusivePMF : IsSymmetricWalk elevatorDiffusivePMF := by
  rw [isSymmetricWalk_iff]; rintro ⟨a, b⟩
  rw [elevatorDiffusivePMF, uniformFinsetPMF_apply, uniformFinsetPMF_apply]
  have hmem : ((-a, -b) : ZMod 4 × ℤ) ∈ elevatorDiffusiveFinset ↔
      (a, b) ∈ elevatorDiffusiveFinset := by
    simp only [elevatorDiffusiveFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨neg_eq_iff_eq_neg.mp h1, neg_eq_zero.mp h2⟩)
    · exact Or.inl ⟨neg_inj.mp h1, neg_eq_zero.mp h2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨neg_eq_zero.mp h1, neg_eq_iff_eq_neg.mp h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨neg_eq_zero.mp h1, neg_inj.mp h2⟩))
    · subst h1 h2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · subst h1 h2; exact Or.inl ⟨by simp, rfl⟩
    · subst h1 h2; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · subst h1 h2; exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp⟩))
  exact if_congr hmem rfl rfl
/-- `elevatorDiffusivePMF` is in $\mathcal{M}_2(\mathbb{Z}_4 \times \mathbb{Z})$ (line 1767). -/
theorem hasFiniteSecondMoment_elevatorDiffusivePMF : HasFiniteSecondMoment elevatorDiffusivePMF :=
  hasFiniteSecondMoment_uniformFinsetPMF elevatorDiffusiveFinset elevatorDiffusiveFinset_nonempty

private def elevatorParityHom : ZMod 4 × ℤ →+ ZMod 2 where
  toFun x := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.1 + (x.2 : ZMod 2)
  map_zero' := by simp
  map_add' x y := by simp [map_add, Int.cast_add]; ring
private lemma elevatorParityHom_eq_zero_iff (a : ZMod 4) (b : ℤ) :
    elevatorParityHom (a, b) = 0 ↔ Even (a.val + b.natAbs) := by
  have ha : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = (a.val : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]; rw [map_natCast]
  have hb : (b : ZMod 2) = (b.natAbs : ZMod 2) := by
    rcases Int.natAbs_eq b with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, CharTwo.neg_eq]
  change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a + (b : ZMod 2) = 0 ↔ _
  rw [ha, hb, ← Nat.cast_add, ZMod.natCast_eq_zero_iff_even]

private lemma walkSubgroup_elevatorDiffusive_eq_ker :
    walkSubgroup elevatorDiffusivePMF = elevatorParityHom.ker ∧
      AddSubgroup.closure ({(1, 1), (-1, 1)} : Set (ZMod 4 × ℤ)) = elevatorParityHom.ker := by
  let H := AddSubgroup.closure ({(1, 1), (-1, 1)} : Set (ZMod 4 × ℤ))
  have h11_W : ((1, 1) : ZMod 4 × ℤ) ∈ walkSubgroup elevatorDiffusivePMF := by
    simpa using sub_mem_walkSubgroup (p := elevatorDiffusivePMF)
      (by simp : ((1, 0) : ZMod 4 × ℤ) ∈ _) (by simp : ((0, -1) : ZMod 4 × ℤ) ∈ _)
  have hm11_W : ((-1, 1) : ZMod 4 × ℤ) ∈ walkSubgroup elevatorDiffusivePMF := by
    simpa using sub_mem_walkSubgroup (p := elevatorDiffusivePMF)
      (by simp : ((-1, 0) : ZMod 4 × ℤ) ∈ _) (by simp : ((0, -1) : ZMod 4 × ℤ) ∈ _)
  have hH_le_W : H ≤ walkSubgroup elevatorDiffusivePMF := (AddSubgroup.closure_le _).mpr <| by
    rintro _ (rfl | rfl) <;> assumption
  have hW_le_ker : walkSubgroup elevatorDiffusivePMF ≤ elevatorParityHom.ker := by
    rw [walkSubgroup_def]; refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩; rw [support_elevatorDiffusivePMF] at hx hy
    have hx1 : elevatorParityHom x = 1 := by rcases hx with rfl | rfl | rfl | rfl <;> decide
    have hy1 : elevatorParityHom y = 1 := by rcases hy with rfl | rfl | rfl | rfl <;> decide
    change elevatorParityHom (x - y) = 0; rw [map_sub, hx1, hy1, sub_self]
  have hker_le_H : elevatorParityHom.ker ≤ H := by
    rintro ⟨a, b⟩ hker
    have h11 : ((1, 1) : ZMod 4 × ℤ) ∈ H := AddSubgroup.subset_closure (Or.inl rfl)
    have hm11 : ((-1, 1) : ZMod 4 × ℤ) ∈ H := AddSubgroup.subset_closure (Or.inr rfl)
    have h20 : ((2, 0) : ZMod 4 × ℤ) ∈ H := by
      convert sub_mem h11 hm11 using 1; ext <;> decide
    have hrem_ker : elevatorParityHom (a - (b : ZMod 4), (0 : ℤ)) = 0 := by
      have hb11 : b • ((1, 1) : ZMod 4 × ℤ) ∈ elevatorParityHom.ker :=
        zsmul_mem (hW_le_ker h11_W) b
      change (a - (b : ZMod 4), (0 : ℤ)) ∈ elevatorParityHom.ker
      convert sub_mem hker hb11 using 1; simp [zsmul_eq_mul]
    have hu : (a - (b : ZMod 4), (0 : ℤ)) ∈ H := by
      rcases zmod4_eq (a - (b : ZMod 4)) with h0 | h1 | h2 | h3
      · rw [h0]; exact zero_mem H
      · rw [h1] at hrem_ker; exact absurd hrem_ker (by decide)
      · rw [h2]; exact h20
      · rw [h3] at hrem_ker; exact absurd hrem_ker (by decide)
    convert add_mem hu (zsmul_mem h11 b) using 1; simp [zsmul_eq_mul]
  exact ⟨le_antisymm hW_le_ker (hker_le_H.trans hH_le_W),
    le_antisymm (hH_le_W.trans hW_le_ker) hker_le_H⟩

/-- Walk subgroup $G_{p_2} = \langle (1, 1), (-1, 1) \rangle$ (line 1783). -/
theorem walkSubgroup_elevatorDiffusivePMF :
    walkSubgroup elevatorDiffusivePMF = AddSubgroup.closure {(1, 1), (-1, 1)} :=
  walkSubgroup_elevatorDiffusive_eq_ker.1.trans walkSubgroup_elevatorDiffusive_eq_ker.2.symm

/-- Parity criterion `(a, b) ∈ walkSubgroup elevatorDiffusivePMF ↔ Even (a.val + b.natAbs)`. -/
theorem mem_walkSubgroup_elevatorDiffusivePMF_iff (a : ZMod 4) (b : ℤ) :
    (a, b) ∈ walkSubgroup elevatorDiffusivePMF ↔ Even (a.val + b.natAbs) := by
  rw [walkSubgroup_elevatorDiffusive_eq_ker.1]; exact elevatorParityHom_eq_zero_iff a b

private lemma card_quotient_elevatorDiffusivePMF :
    Nat.card ((ZMod 4 × ℤ) ⧸ walkSubgroup elevatorDiffusivePMF) = 2 ∧
      Finite ((ZMod 4 × ℤ) ⧸ walkSubgroup elevatorDiffusivePMF) := by
  have hsurj : Function.Surjective elevatorParityHom := fun z ↦ by
    fin_cases z <;> [exact ⟨(0, 0), rfl⟩; exact ⟨(1, 0), rfl⟩]
  let e := QuotientAddGroup.quotientKerEquivOfSurjective elevatorParityHom hsurj
  rw [walkSubgroup_elevatorDiffusive_eq_ker.1]
  exact ⟨(Nat.card_congr e.toEquiv).trans (by simp), Finite.of_equiv _ e.toEquiv.symm⟩

/-- `walkSubgroup elevatorDiffusivePMF` has rank $d = 1$ (line 1783). -/
theorem finrank_walkSubgroup_elevatorDiffusivePMF :
    Module.finrank ℤ (walkSubgroup elevatorDiffusivePMF) = 1 := by
  let K : AddSubgroup (ZMod 4 × ℤ) := (AddMonoidHom.fst (ZMod 4) ℤ).ker
  have hqK : Finite ((ZMod 4 × ℤ) ⧸ K) := Finite.of_equiv _
    (QuotientAddGroup.quotientKerEquivOfSurjective (AddMonoidHom.fst (ZMod 4) ℤ)
      fun a ↦ ⟨(a, 0), rfl⟩).toEquiv.symm
  let eK : ℤ ≃ₗ[ℤ] K :=
    { toFun := fun m ↦ ⟨(0, m), rfl⟩, invFun := fun x ↦ x.1.2
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) rfl)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, m⟩, ha⟩ ↦ Subtype.ext (Prod.ext (Eq.symm ha) rfl) }
  rw [finrank_eq_of_finite_quotient _ card_quotient_elevatorDiffusivePMF.2,
    ← finrank_eq_of_finite_quotient K hqK, ← eK.finrank_eq, Module.finrank_self]

/-- Fourier transform $\widehat{p_2}(\alpha, \beta) = \frac{1}{2}(\cos(2\pi\alpha/4) + \cos\beta)$
(line 1777). -/
theorem fourierTransform_elevatorDiffusivePMF (α : ZMod 4) (β : ℝ) :
    fourierTransform elevatorDiffusivePMF
        (zmod4IntDualEquiv (Multiplicative.ofAdd (α, (β : AddCircle (2 * Real.pi))))) =
      (((Real.cos (2 * Real.pi * (α.val : ℝ) / 4) + Real.cos β) / 2 : ℝ) : ℂ) := by
  rw [elevatorDiffusivePMF, fourierTransform_uniformFinsetPMF, card_elevatorDiffusiveFinset]
  dsimp only [elevatorDiffusiveFinset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [charEval_zmod4IntDualEquiv_real, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, mul_neg, ZMod.toCircle.map_zero_eq_one, Circle.coe_one, one_mul, Int.cast_one,
    Int.cast_neg, neg_mul]
  have hcosβ : (Complex.exp (Complex.I * (β : ℂ)) + Complex.exp (-(Complex.I * (β : ℂ)))) / 2 =
      (Real.cos β : ℂ) := by rw [Complex.ofReal_cos, Complex.cos, mul_comm Complex.I, ← neg_mul]
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination (zmod4_toCircle_avg α + hcosβ) / 2

/-- Phase subgroup characterization $\Omega(p_2) = \{(0, 0), (2, \pi)\}$ (line 1779). -/
theorem mem_omegaSubgroup_elevatorDiffusivePMF_iff (α : ZMod 4) (β : AddCircle (2 * Real.pi)) :
    zmod4IntDualEquiv (Multiplicative.ofAdd (α, β)) ∈ omegaSubgroup elevatorDiffusivePMF ↔
      (α = 0 ∧ β = 0) ∨ (α = 2 ∧ β = (Real.pi : AddCircle (2 * Real.pi))) := by
  rw [mem_omegaSubgroup_iff_forall_walkSubgroup, walkSubgroup_elevatorDiffusivePMF]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := zmod4_toCircle_vals
  have hpi : (AddCircle.homeomorphCircle' (Real.pi : AddCircle (2 * Real.pi)) : ℂ) = -1 := by
    rw [AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hzero : AddCircle.homeomorphCircle' (0 : AddCircle (2 * Real.pi)) = 1 := by
    rw [← QuotientAddGroup.mk_zero, AddCircle.homeomorphCircle'_apply_mk, Circle.exp_zero]
  constructor
  · intro hall
    have h1 := hall (1, 1) (AddSubgroup.subset_closure (Or.inl rfl))
    have h2 := hall (-1, 1) (AddSubgroup.subset_closure (Or.inr rfl))
    rw [charEval_zmod4IntDualEquiv, mul_one, zpow_one] at h1
    rw [charEval_zmod4IntDualEquiv, mul_neg, mul_one, zpow_one] at h2
    rcases zmod4_eq α with rfl | rfl | rfl | rfl
    · rw [hc0, one_mul] at h1
      exact Or.inl ⟨rfl, AddCircle.homeomorphCircle'.injective
        (Circle.ext (h1.trans Circle.coe_one.symm) |>.trans hzero.symm)⟩
    · rw [hc1] at h1; rw [show -(1 : ZMod 4) = 3 by decide, hc3] at h2
      have h02 : (0 : ℂ) = 2 := by linear_combination h1 + h2
      norm_num at h02
    · rw [hc2] at h1
      have hv : (AddCircle.homeomorphCircle' β : ℂ) = -1 := by linear_combination -h1
      exact Or.inr ⟨rfl, AddCircle.homeomorphCircle'.injective (Circle.ext (hv.trans hpi.symm))⟩
    · rw [hc3] at h1; rw [show -(3 : ZMod 4) = 1 by decide, hc1] at h2
      have h02 : (0 : ℂ) = 2 := by linear_combination h1 + h2
      norm_num at h02
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · intro y _
      rw [show zmod4IntDualEquiv (ofAdd ((0 : ZMod 4), (0 : AddCircle (2 * Real.pi)))) = 1 from
        map_one zmod4IntDualEquiv, charEval_one]
    · let K : AddSubgroup (ZMod 4 × ℤ) :=
        { carrier := {y | charEval (zmod4IntDualEquiv (ofAdd (2, ↑Real.pi))) y = 1}
          zero_mem' := charEval_zero _
          add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, charEval_add, ha, hb, mul_one]
          neg_mem' := fun ha ↦ by rw [Set.mem_ofPred_eq, charEval_neg, ha, star_one] }
      refine fun y hy ↦ ((AddSubgroup.closure_le K).mpr ?_) hy
      rintro _ (rfl | rfl)
      · change charEval (zmod4IntDualEquiv (ofAdd (2, ↑Real.pi))) (1, 1) = 1
        rw [charEval_zmod4IntDualEquiv, mul_one, zpow_one, hc2, hpi]; ring
      · change charEval (zmod4IntDualEquiv (ofAdd (2, ↑Real.pi))) (-1, 1) = 1
        rw [charEval_zmod4IntDualEquiv, show (2 : ZMod 4) * -1 = 2 by decide, zpow_one, hc2, hpi]
        ring

/-- $\Omega(p_2)$ is finite of cardinality $2$ (line 1779). -/
theorem card_omegaSubgroup_elevatorDiffusivePMF :
    Nat.card (omegaSubgroup elevatorDiffusivePMF) = 2 := by
  have := card_quotient_elevatorDiffusivePMF.2
  rw [card_omegaSubgroup_eq_quotient_card, card_quotient_elevatorDiffusivePMF.1]

/-- `canonicalOmegaMeasure elevatorDiffusivePMF` is counting measure on $\Omega(p_2)$. -/
theorem canonicalOmegaMeasure_elevatorDiffusivePMF_eq_count :
    canonicalOmegaMeasure elevatorDiffusivePMF = Measure.count := by
  have : Finite (omegaSubgroup elevatorDiffusivePMF) :=
    (finite_omegaSubgroup_iff_finite_quotient _).mpr card_quotient_elevatorDiffusivePMF.2
  exact canonicalOmegaMeasure_eq_count_of_finite elevatorDiffusivePMF

/-- Dance function $\Theta_{p_2}(n, a, b)$ in parity-indicator form (line 1781). -/
theorem danceFn_elevatorDiffusivePMF (n : ℕ) (a : ZMod 4) (b : ℤ) :
    danceFn elevatorDiffusivePMF n (a, b) =
      if Even ((n : ℤ) - (a.val : ℤ) - b) then 2 else 0 := by
  have hx₀ : ((1, 0) : ZMod 4 × ℤ) ∈ elevatorDiffusivePMF.support := by simp
  have := card_quotient_elevatorDiffusivePMF.2
  have htor : Nat.card (AddCommGroup.torsion ((ZMod 4 × ℤ) ⧸ walkSubgroup elevatorDiffusivePMF)) =
      2 := by
    rw [show AddCommGroup.torsion ((ZMod 4 × ℤ) ⧸ walkSubgroup elevatorDiffusivePMF) = ⊤ from
      eq_top_iff.mpr fun q _ ↦ isOfFinAddOrder_of_finite q,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, card_quotient_elevatorDiffusivePMF.1]
  rw [danceFn_eq_indicator hx₀, htor]
  have hmem : (a, b) - n • ((1, 0) : ZMod 4 × ℤ) ∈ walkSubgroup elevatorDiffusivePMF ↔
      Even ((n : ℤ) - (a.val : ℤ) - b) := by
    rw [walkSubgroup_elevatorDiffusive_eq_ker.1, AddMonoidHom.mem_ker, map_sub, map_nsmul]
    have ha : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = (a.val : ZMod 2) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]; rw [map_natCast]
    change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a + (b : ZMod 2)) -
      n • elevatorParityHom (1, 0) = 0 ↔ _
    rw [show elevatorParityHom (1, 0) = 1 from rfl, nsmul_one, ha]
    have hcast : ((a.val : ZMod 2) + (b : ZMod 2)) - (n : ZMod 2) =
        (((a.val : ℤ) + b - (n : ℤ) : ℤ) : ZMod 2) := by push_cast; rfl
    rw [hcast, ZMod.intCast_eq_zero_iff_even,
      show (a.val : ℤ) + b - (n : ℤ) = -((n : ℤ) - (a.val : ℤ) - b) by ring, even_neg]
  by_cases he : Even ((n : ℤ) - (a.val : ℤ) - b)
  · rw [Set.indicator_of_mem (hmem.mpr he), ite_eq_left_iff.mpr fun hc ↦ absurd he hc]; norm_num
  · rw [Set.indicator_of_notMem (fun h ↦ he (hmem.mp h)),
      ite_eq_right_iff.mpr fun hc ↦ absurd hc he]

/-- Dance function $\Theta_{p_2}(n, a, b) = 1 + (-1)^{n - a - b}$ matching line 1781. -/
theorem danceFn_elevatorDiffusivePMF_eq_pow (n : ℕ) (a : ZMod 4) (b : ℤ) :
    danceFn elevatorDiffusivePMF n (a, b) = 1 + (-1 : ℝ) ^ ((n : ℤ) - (a.val : ℤ) - b) := by
  rw [danceFn_elevatorDiffusivePMF, one_add_neg_one_zpow]

/-- Vertical $\mathbb{Z}$-marginal $\varphi_*(p_2)$ of `elevatorDiffusivePMF` (line 1787). -/
def elevatorDiffusiveMarginalZ : PMF ℤ :=
  elevatorDiffusivePMF.map (AddMonoidHom.snd (ZMod 4) ℤ)

/-- Exact real probability mass formula for `elevatorDiffusiveMarginalZ`:
$\varphi_*(p_2)(0) = 1/2$, $\varphi_*(p_2)(\pm 1) = 1/4$, and $0$ otherwise. -/
theorem toReal_elevatorDiffusiveMarginalZ (b : ℤ) :
    (elevatorDiffusiveMarginalZ b).toReal =
      if b = 0 then 1 / 2 else if b = 1 ∨ b = -1 then 1 / 4 else 0 := by
  rw [elevatorDiffusiveMarginalZ, elevatorDiffusivePMF, toReal_map_uniformFinsetPMF,
    card_elevatorDiffusiveFinset]
  dsimp only [elevatorDiffusiveFinset, AddMonoidHom.coe_snd]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  by_cases h0 : b = 0
  · subst h0; norm_num
  · by_cases h1 : b = 1
    · subst h1; norm_num
    · by_cases hm1 : b = -1
      · subst hm1; norm_num
      · simp [h0, h1, hm1]
@[simp] theorem toReal_elevatorDiffusiveMarginalZ_zero :
    (elevatorDiffusiveMarginalZ 0).toReal = 1 / 2 := by rw [toReal_elevatorDiffusiveMarginalZ]; simp
@[simp] theorem toReal_elevatorDiffusiveMarginalZ_one :
    (elevatorDiffusiveMarginalZ 1).toReal = 1 / 4 := by
  rw [toReal_elevatorDiffusiveMarginalZ]; norm_num
@[simp] theorem toReal_elevatorDiffusiveMarginalZ_neg_one :
    (elevatorDiffusiveMarginalZ (-1)).toReal = 1 / 4 := by
  rw [toReal_elevatorDiffusiveMarginalZ]; norm_num

/-- Disproof of the prose marginal statement on line 1787: $\varphi_*(p_2)$ does not assign $1/2$
to $\pm 1$ and $0$ to $0$. -/
theorem not_elevatorDiffusiveMarginalZ_prose_claim :
    ¬ ((elevatorDiffusiveMarginalZ 1).toReal = 1 / 2 ∧
        (elevatorDiffusiveMarginalZ (-1)).toReal = 1 / 2 ∧
        (elevatorDiffusiveMarginalZ 0).toReal = 0) := by simp

private def elevatorToModelOne : ZMod 4 × ℤ ≃+ ModelGroup (ZMod 4) 1 0 where
  toFun x := (x.1, fun _ ↦ x.2, 0)
  invFun h := (h.1, h.2.1 0)
  left_inv _ := rfl
  right_inv := fun ⟨_, b, _c⟩ ↦ Prod.ext rfl
    (Prod.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]) (funext fun j ↦ Fin.elim0 j))
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (funext fun j ↦ Fin.elim0 j))
/-- Vector-indexed vertical marginal $p_{2, B}$ on $\mathbb{Z}^1$ via `ModelGroup (ZMod 4) 1 0`. -/
def elevatorDiffusiveMarginalB : PMF (Fin 1 → ℤ) :=
  projB (elevatorDiffusivePMF.map elevatorToModelOne)
private lemma elevatorDiffusiveMarginalB_eq_map :
    elevatorDiffusiveMarginalB = elevatorDiffusiveMarginalZ.map intFinOneEquiv := by
  rw [elevatorDiffusiveMarginalB, projB_def, PMF.map_comp, elevatorDiffusiveMarginalZ, PMF.map_comp]
  exact congrArg (PMF.map · elevatorDiffusivePMF)
    (funext fun ⟨_, _⟩ ↦ funext fun _ ↦ by simp [elevatorToModelOne, intFinOneEquiv])
private lemma elevatorDiffusiveMarginalB_apply (v : Fin 1 → ℤ) :
    elevatorDiffusiveMarginalB v = elevatorDiffusiveMarginalZ (v 0) := by
  rw [elevatorDiffusiveMarginalB_eq_map, PMF.map_apply]
  refine (tsum_eq_single (v 0) fun z hz ↦ ?_).trans ?_
  · split_ifs with h <;> [exact absurd (congrFun h 0).symm hz; rfl]
  · split_ifs with h <;> [rfl; exact absurd (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl) h]
private lemma hasFullDimSecondProj_elevatorDiffusiveModel :
    HasFullDimSecondProj (elevatorDiffusivePMF.map elevatorToModelOne) := by
  rw [hasFullDimSecondProj_iff]; refine ⟨le_rfl, ?_⟩
  have himg : ((fun h : ModelGroup (ZMod 4) 1 0 ↦ h.2.1) ''
      (elevatorDiffusivePMF.map elevatorToModelOne).support) = {0, fun _ ↦ 1, fun _ ↦ -1} := by
    ext v; simp only [PMF.support_map, support_elevatorDiffusivePMF, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl | rfl | rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨(1, 0, 0), ⟨(1, 0), Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨(0, fun _ ↦ 1, 0), ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
      · exact ⟨(0, fun _ ↦ -1, 0), ⟨(0, -1), Or.inr (Or.inr (Or.inr rfl)), rfl⟩, rfl⟩
  rw [himg, isIntSetOfDim_self_iff_forall_dotProduct_ne_const]
  refine ⟨⟨0, Or.inl rfl⟩, fun η hη c hall ↦ hη ?_⟩
  have h0 := hall 0 (Or.inl rfl); have h1 := hall (fun _ ↦ 1) (Or.inr (Or.inl rfl))
  simp only [dotProduct, Fin.sum_univ_one, intCastVec_apply, Pi.zero_apply, Int.cast_zero,
    Int.cast_one, mul_zero, mul_one] at h0 h1
  ext i; rw [Subsingleton.elim i 0, Pi.zero_apply]; linarith
/-- `elevatorDiffusiveMarginalB` has zero mean: $\mu = 0$. -/
@[simp] theorem walkMean_elevatorDiffusiveMarginalB : walkMean elevatorDiffusiveMarginalB = 0 := by
  have hp2 : HasFiniteSecondMoment elevatorDiffusiveMarginalB :=
    hasFiniteSecondMoment_projB
      ((hasFiniteSecondMoment_map_addEquiv_iff elevatorToModelOne _).mpr
        hasFiniteSecondMoment_elevatorDiffusivePMF)
  have hsym : IsSymmetricWalk elevatorDiffusiveMarginalB := by
    rw [elevatorDiffusiveMarginalB_eq_map,
      show elevatorDiffusiveMarginalZ.map intFinOneEquiv =
        elevatorDiffusiveMarginalZ.map intFinOneEquiv.toAddMonoidHom from PMF.ext fun _ ↦ rfl]
    exact (isSymmetricWalk_elevatorDiffusivePMF.map _).map _
  exact walkMean_eq_zero_of_isSymmetricWalk hp2 hsym
/-- `elevatorDiffusiveMarginalB` has variance $\Gamma = 1/2$ (`1/4 + 1/4 = 1/2`, not `1`). -/
theorem walkCovMatrix_elevatorDiffusiveMarginalB :
    walkCovMatrix elevatorDiffusiveMarginalB 0 0 = 1 / 2 := by
  rw [walkCovMatrix_apply, walkMean_elevatorDiffusiveMarginalB]; simp only [Pi.zero_apply, sub_zero]
  rw [tsum_eq_sum (s := {0, fun _ ↦ 1, fun _ ↦ -1}) fun v hv ↦ by
    have hv_eq : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    have hv0 : v 0 ≠ 0 ∧ v 0 ≠ 1 ∧ v 0 ≠ -1 :=
      ⟨fun h ↦ hv (by rw [hv_eq, h]; exact Finset.mem_insert_self _ _),
       fun h ↦ hv (by rw [hv_eq, h]; simp), fun h ↦ hv (by rw [hv_eq, h]; simp)⟩
    rw [elevatorDiffusiveMarginalB_apply, toReal_elevatorDiffusiveMarginalZ]
    simp [hv0.1, hv0.2.1, hv0.2.2]]
  have h01 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ 1 := fun h ↦ by simpa using congrFun h 0
  have h0m1 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ -1 := fun h ↦ by simpa using congrFun h 0
  have h1m1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ fun _ ↦ -1 := fun h ↦ by have := congrFun h 0; omega
  rw [Finset.sum_insert (by simp [h01, h0m1]), Finset.sum_pair h1m1]
  simp only [Pi.zero_apply, Int.cast_zero, Int.cast_one, Int.cast_neg,
    elevatorDiffusiveMarginalB_apply, toReal_elevatorDiffusiveMarginalZ_zero,
    toReal_elevatorDiffusiveMarginalZ_one, toReal_elevatorDiffusiveMarginalZ_neg_one]
  norm_num
/-- Explicit Gaussian heat kernel $K_{p_{2, B}}^n(b) = \frac{1}{\sqrt{n\pi}} e^{-b^2/n}$
($n \ge 1$). -/
theorem heatKernel_elevatorDiffusiveMarginalB {n : ℕ} (hn : 1 ≤ n) (b : ℤ) :
    heatKernel elevatorDiffusiveMarginalB n (intCastVec (fun _ : Fin 1 ↦ b)) =
      (Real.sqrt ((n : ℝ) * Real.pi))⁻¹ * Real.exp (-(b : ℝ) ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hΓ : walkCovMatrix elevatorDiffusiveMarginalB = Matrix.diagonal (fun _ : Fin 1 ↦ 1 / 2) := by
    ext i j; fin_cases i; fin_cases j; exact walkCovMatrix_elevatorDiffusiveMarginalB
  have hΓ_inv : (Matrix.diagonal fun _ : Fin 1 ↦ (1 / 2 : ℝ))⁻¹ =
      Matrix.diagonal fun _ : Fin 1 ↦ 2 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
  rw [heatKernel_def, Nat.cast_one, hΓ, Matrix.det_diagonal, Fin.prod_univ_one, hΓ_inv]
  have hpre : (2 * Real.pi * (n : ℝ)) ^ (-(1 : ℝ) / 2) * (Real.sqrt (1 / 2))⁻¹ =
      (Real.sqrt ((n : ℝ) * Real.pi))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  rw [hpre]; congr 2
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one, intCastVec_apply]; ring
/-- Uniform Gaussian local limit theorem for the diffusive elevator walk $p_2$ (line 1785). -/
theorem exists_convPow_elevatorDiffusivePMF_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (a : ZMod 4) (b : ℤ),
      |(convPow elevatorDiffusivePMF n (a, b)).toReal -
        danceFn elevatorDiffusivePMF n (a, b) / (4 * Real.sqrt ((n : ℝ) * Real.pi)) *
          Real.exp (-(b : ℝ) ^ 2 / (n : ℝ))| < ε / Real.sqrt n := by
  let q := elevatorDiffusivePMF.map elevatorToModelOne
  have hq2 : HasFiniteSecondMoment q :=
    (hasFiniteSecondMoment_map_addEquiv_iff elevatorToModelOne _).mpr
      hasFiniteSecondMoment_elevatorDiffusivePMF
  obtain ⟨N₀, hN₀⟩ := exists_convPow_modelGroup_approx_heatKernel hq2 (hasConstThirdFactor_zero q)
    hasFullDimSecondProj_elevatorDiffusiveModel hε
  refine ⟨max 1 N₀, fun n hn a b ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have h := hN₀ n ((le_max_right _ _).trans hn) (elevatorToModelOne (a, b))
  rw [convPow_map_addEquiv_apply, danceFn_map_addEquiv,
    show projB q = elevatorDiffusiveMarginalB from rfl, walkMean_elevatorDiffusiveMarginalB,
    smul_zero, sub_zero, show (elevatorToModelOne (a, b)).2.1 = fun _ ↦ b from rfl,
    heatKernel_elevatorDiffusiveMarginalB hn1 b, show (Nat.card (ZMod 4) : ℝ) = 4 by simp,
    Nat.cast_one, ← Real.sqrt_eq_rpow] at h
  refine h.trans_eq' ?_; congr 1
  rw [div_eq_mul_inv (danceFn _ _ _), div_eq_mul_inv (danceFn _ _ _), mul_inv]; ring

/-! ### 4. Section 5, Example 4: Spitzer's 1D/2D Walk on $\mathbb{Z}^2$ (`lines 1836–1893`) -/
private def spitzerFinset : Finset (Fin 2 → ℤ) := {![1, 0], ![0, 1]}
private lemma spitzerFinset_nonempty : spitzerFinset.Nonempty :=
  ⟨![1, 0], by simp [spitzerFinset]⟩
private lemma card_spitzerFinset : spitzerFinset.card = 2 :=
  Finset.card_pair fun h ↦ by simpa using congrFun h 0
/-- Spitzer's driving probability mass function $p$ on $\mathbb{Z}^2$ with $p(1, 0) = p(0, 1) =
1/2$ and $0$ elsewhere (lines 1837–1844). -/
def spitzerWalkPMF : PMF (Fin 2 → ℤ) :=
  uniformFinsetPMF spitzerFinset spitzerFinset_nonempty
/-- Real probability mass formula for `spitzerWalkPMF`. -/
theorem toReal_spitzerWalkPMF (v : Fin 2 → ℤ) :
    (spitzerWalkPMF v).toReal = if v = ![1, 0] ∨ v = ![0, 1] then 1 / 2 else 0 := by
  rw [spitzerWalkPMF, toReal_uniformFinsetPMF, card_spitzerFinset]
  by_cases h : v = ![1, 0] ∨ v = ![0, 1] <;> simp [spitzerFinset, h]
/-- Support `{![1, 0], ![0, 1]}` of `spitzerWalkPMF`. -/
@[simp] theorem support_spitzerWalkPMF : spitzerWalkPMF.support = {![1, 0], ![0, 1]} := by
  rw [spitzerWalkPMF, support_uniformFinsetPMF]; simp [spitzerFinset]
/-- `spitzerWalkPMF` has finite second moments. -/
theorem hasFiniteSecondMoment_spitzerWalkPMF : HasFiniteSecondMoment spitzerWalkPMF :=
  hasFiniteSecondMoment_uniformFinsetPMF spitzerFinset spitzerFinset_nonempty
/-- Wavefront support invariant: if $v \in \mathrm{supp}(p^{(n)})$, then $n = v_0 + v_1$
(line 1856). -/
theorem coord_sum_eq_of_mem_support_convPow_spitzerWalkPMF {n : ℕ} {v : Fin 2 → ℤ}
    (hv : v ∈ (convPow spitzerWalkPMF n).support) : (n : ℤ) = v 0 + v 1 := by
  induction n generalizing v with
  | zero => rw [convPow_zero, PMF.support_pure, Set.mem_singleton_iff] at hv; subst hv; simp
  | succ n ih =>
    rw [convPow_succ, support_conv, support_spitzerWalkPMF] at hv
    obtain ⟨u, hu, w, rfl | rfl, rfl⟩ := Set.mem_add.mp hv <;>
      (have := ih hu; simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
/-- Coordinate parity invariant on $\mathrm{supp}(p^{(n)})$ (line 1856). -/
theorem even_sub_iff_even_of_mem_support_convPow_spitzerWalkPMF {n : ℕ} {v : Fin 2 → ℤ}
    (hv : v ∈ (convPow spitzerWalkPMF n).support) : Even (v 0 - v 1) ↔ Even n := by
  have hsum := coord_sum_eq_of_mem_support_convPow_spitzerWalkPMF hv
  rw [show v 0 - v 1 = (n : ℤ) - 2 * v 1 by omega, Int.even_sub,
    iff_true_intro (even_two_mul _), iff_true, Int.even_natCast]
/-- `spitzerWalkPMF` has no positive return times to `0`. -/
@[simp] theorem returnTimes_spitzerWalkPMF : returnTimes spitzerWalkPMF = ∅ := by
  ext n; simp only [mem_returnTimes, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hpos
  have hsum := coord_sum_eq_of_mem_support_convPow_spitzerWalkPMF
    ((convPow spitzerWalkPMF n).mem_support_iff 0 |>.mpr hpos.ne')
  simp at hsum; omega
/-- `walkPeriod spitzerWalkPMF = 0`. -/
@[simp] theorem walkPeriod_spitzerWalkPMF : walkPeriod spitzerWalkPMF = 0 :=
  Nat.eq_zero_of_zero_dvd ((dvd_walkPeriod_iff spitzerWalkPMF 0).mpr (by simp))
/-- Spitzer's walk is not irreducible (line 1845). -/
theorem not_isIrreducible_spitzerWalkPMF : ¬ IsIrreducible spitzerWalkPMF := fun hirr ↦ by
  obtain ⟨n, hn, hpos⟩ := (isIrreducible_iff spitzerWalkPMF).mp hirr 0
  have hmem : n ∈ returnTimes spitzerWalkPMF := (mem_returnTimes _ _).mpr ⟨hn, hpos⟩
  simp at hmem
/-- Spitzer's walk is not aperiodic (line 1845). -/
theorem not_isAperiodic_spitzerWalkPMF : ¬ IsAperiodic spitzerWalkPMF := by
  rw [isAperiodic_iff, walkPeriod_spitzerWalkPMF]; decide
/-- Spitzer's walk is not symmetric (line 1845). -/
theorem not_isSymmetricWalk_spitzerWalkPMF : ¬ IsSymmetricWalk spitzerWalkPMF := fun hsym ↦ by
  have h := congrArg ENNReal.toReal ((isSymmetricWalk_iff spitzerWalkPMF).mp hsym ![1, 0])
  have hneg : ¬ ((-![1, 0] : Fin 2 → ℤ) = ![1, 0] ∨ (-![1, 0] : Fin 2 → ℤ) = ![0, 1]) :=
    not_or.mpr ⟨fun hc ↦ by have := congrFun hc 0; simp at this,
      fun hc ↦ by have := congrFun hc 0; simp at this⟩
  rw [toReal_spitzerWalkPMF, ite_eq_right_iff.mpr fun hc ↦ absurd hc hneg, toReal_spitzerWalkPMF,
    ite_eq_left_iff.mpr fun hc ↦ absurd (Or.inl rfl) hc] at h
  norm_num at h
/-- Walk subgroup $G_p = \mathbb{Z}(1, -1)$ of `spitzerWalkPMF`. -/
theorem walkSubgroup_spitzerWalkPMF :
    walkSubgroup spitzerWalkPMF = AddSubgroup.zmultiples ![1, -1] := by
  have hx₀ : (![0, 1] : Fin 2 → ℤ) ∈ spitzerWalkPMF.support := by simp
  rw [walkSubgroup_eq_closure_sub hx₀, support_spitzerWalkPMF]
  have hdiff : (![1, 0] - ![0, 1] : Fin 2 → ℤ) = ![1, -1] := by ext i; fin_cases i <;> simp
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_)
    (AddSubgroup.zmultiples_le.mpr (hdiff ▸ AddSubgroup.subset_closure ⟨![1, 0], Or.inl rfl, rfl⟩))
  rintro _ ⟨x, rfl | rfl, rfl⟩
  · dsimp only; rw [hdiff]; exact AddSubgroup.mem_zmultiples _
  · simp
/-- Membership characterization `v ∈ walkSubgroup spitzerWalkPMF ↔ v 0 + v 1 = 0`. -/
theorem mem_walkSubgroup_spitzerWalkPMF_iff (v : Fin 2 → ℤ) :
    v ∈ walkSubgroup spitzerWalkPMF ↔ v 0 + v 1 = 0 := by
  rw [walkSubgroup_spitzerWalkPMF, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ by subst hm; simp, fun h ↦ ⟨v 0, ?_⟩⟩
  ext i; fin_cases i <;> [simp; (simp; omega)]
/-- `walkSubgroup spitzerWalkPMF` has rank $1$. -/
theorem finrank_walkSubgroup_spitzerWalkPMF :
    Module.finrank ℤ (walkSubgroup spitzerWalkPMF) = 1 := by
  let e : ℤ ≃ₗ[ℤ] walkSubgroup spitzerWalkPMF :=
    { toFun := fun m ↦ ⟨m • ![1, -1], (walkSubgroup_spitzerWalkPMF ▸ AddSubgroup.mem_zmultiples_iff)
        |>.mpr ⟨m, rfl⟩⟩
      invFun := fun u ↦ u.1 0
      map_add' := fun a b ↦ Subtype.ext (add_zsmul ![1, -1] a b)
      map_smul' := fun c m ↦ Subtype.ext (mul_zsmul ![1, -1] c m)
      left_inv := fun m ↦ by simp
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        have hv0 := (mem_walkSubgroup_spitzerWalkPMF_iff v).mp hv
        ext i; fin_cases i <;> [simp; (simp; omega)] }
  rw [← e.finrank_eq, Module.finrank_self]
/-- Spitzer's walk is $1$-dimensional (`IsWalkOfDim spitzerWalkPMF 1`, line 1846). -/
theorem isWalkOfDim_spitzerWalkPMF : IsWalkOfDim spitzerWalkPMF 1 := by
  rw [isWalkOfDim_iff, support_spitzerWalkPMF]
  have hset : ({![1, 0], ![0, 1]} : Set (Fin 2 → ℤ)) = {Pi.single 0 1, Pi.single 1 1} := by
    congr 1
    · ext i; fin_cases i <;> simp
    · congr 1; ext i; fin_cases i <;> simp
  rw [hset]; exact isIntSetOfDim_pair_std_basis_fin_two
/-- Spitzer's walk is not genuinely $2$-dimensional (line 1846). -/
theorem not_isGenuinelyFullDimWalk_spitzerWalkPMF : ¬ IsGenuinelyFullDimWalk spitzerWalkPMF :=
  fun h2 ↦ by
    have heq := IsIntSetOfDim.eq ((isWalkOfDim_iff _ _).mp isWalkOfDim_spitzerWalkPMF)
      ((isGenuinelyFullDimWalk_iff _).mp h2)
    omega
/-- Fourier transform $\widehat{p}(\eta, \zeta) = (e^{i\eta} + e^{i\zeta}) / 2$ (line 1846). -/
theorem fourierTransform_spitzerWalkPMF (η ζ : ℝ) :
    fourierTransform spitzerWalkPMF
        (torusDualEquiv 2 (Multiplicative.ofAdd (realToTorus ![η, ζ]))) =
      (Complex.exp (Complex.I * (η : ℂ)) + Complex.exp (Complex.I * (ζ : ℂ))) / 2 := by
  rw [spitzerWalkPMF, fourierTransform_uniformFinsetPMF, card_spitzerFinset]
  dsimp only [spitzerFinset]
  rw [Finset.sum_pair (fun h ↦ by simpa using congrFun h 0),
    charEval_torusDualEquiv_realToTorus, charEval_torusDualEquiv_realToTorus]
  simp only [dotProduct, Fin.sum_univ_two, intCastVec_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add]
  push_cast; ring
/-- Phase subgroup $\Omega(p) = \{(\eta, \zeta) \in \mathbb{T}^2 : \eta = \zeta\}$ (line 1850). -/
theorem mem_omegaSubgroup_spitzerWalkPMF_iff (ω : Torus 2) :
    torusDualEquiv 2 (Multiplicative.ofAdd ω) ∈ omegaSubgroup spitzerWalkPMF ↔ ω 0 = ω 1 := by
  rw [mem_omegaSubgroup_iff_forall_walkSubgroup]
  refine ⟨fun hall ↦ ?_, fun hω v hv ↦ ?_⟩
  · have h := hall ![1, -1] ((mem_walkSubgroup_spitzerWalkPMF_iff ![1, -1]).mpr (by simp))
    rw [charEval_def, torusDualEquiv_apply, Fin.prod_univ_two] at h
    simp only [toAdd_ofAdd, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg] at h
    exact AddCircle.homeomorphCircle'.injective
      (mul_inv_eq_one.mp (Circle.ext (h.trans Circle.coe_one.symm)))
  · have hv0 := (mem_walkSubgroup_spitzerWalkPMF_iff v).mp hv
    rw [charEval_def, torusDualEquiv_apply, Fin.prod_univ_two]
    simp only [toAdd_ofAdd, hω, ← zpow_add, hv0, zpow_zero, Circle.coe_one]
private lemma card_torsion_quotient_spitzerWalkPMF :
    Nat.card (AddCommGroup.torsion ((Fin 2 → ℤ) ⧸ walkSubgroup spitzerWalkPMF)) = 1 := by
  let sumHom : (Fin 2 → ℤ) →+ ℤ :=
    { toFun := fun v ↦ v 0 + v 1, map_zero' := by simp, map_add' := fun _ _ ↦ by simp; ring }
  let φ : ((Fin 2 → ℤ) ⧸ walkSubgroup spitzerWalkPMF) →+ ℤ :=
    QuotientAddGroup.lift (walkSubgroup spitzerWalkPMF) sumHom
      fun v hv ↦ (mem_walkSubgroup_spitzerWalkPMF_iff v).mp hv
  have hφ_inj : Function.Injective φ := fun q₁ q₂ h ↦ by
    obtain ⟨v₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₁
    obtain ⟨v₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ q₂
    have hsub : v₁ - v₂ ∈ walkSubgroup spitzerWalkPMF :=
      (mem_walkSubgroup_spitzerWalkPMF_iff _).mpr <| by
        have h' : (v₁ 0 + v₁ 1) - (v₂ 0 + v₂ 1) = 0 := sub_eq_zero.mpr h
        simp only [Pi.sub_apply]; omega
    exact QuotientAddGroup.eq.mpr (by simpa [sub_eq_add_neg, add_comm] using neg_mem hsub)
  have h0_of_tor (q : (Fin 2 → ℤ) ⧸ walkSubgroup spitzerWalkPMF) (hq : IsOfFinAddOrder q) :
      q = 0 := by
    obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hq
    have hm : (n : ℤ) * φ q = 0 := by simpa [nsmul_eq_mul] using congrArg φ h0
    exact hφ_inj (((mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')).trans
      (map_zero φ).symm)
  have : Subsingleton (AddCommGroup.torsion ((Fin 2 → ℤ) ⧸ walkSubgroup spitzerWalkPMF)) :=
    ⟨fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ Subtype.ext ((h0_of_tor q₁ h₁).trans (h0_of_tor q₂ h₂).symm)⟩
  exact Nat.card_unique
/-- Canonical Haar measure total mass $\omega_p(\Omega(p)) = 1$ (lines 1852 & 1877). -/
theorem canonicalOmegaMeasure_spitzerWalkPMF_real_univ :
    (canonicalOmegaMeasure spitzerWalkPMF).real Set.univ = 1 := by
  rw [canonicalOmegaMeasure_real_univ, card_torsion_quotient_spitzerWalkPMF]; norm_num
/-- Dance function $\Theta_p(n, v) = \delta_{n, v_0 + v_1}$. -/
theorem danceFn_spitzerWalkPMF (n : ℕ) (v : Fin 2 → ℤ) :
    danceFn spitzerWalkPMF n v = if (n : ℤ) = v 0 + v 1 then 1 else 0 := by
  have hx₀ : (![1, 0] : Fin 2 → ℤ) ∈ spitzerWalkPMF.support := by simp
  rw [danceFn_eq_indicator hx₀, card_torsion_quotient_spitzerWalkPMF, Nat.cast_one]
  have hmem : v - n • (![1, 0] : Fin 2 → ℤ) ∈ walkSubgroup spitzerWalkPMF ↔
      (n : ℤ) = v 0 + v 1 := by
    rw [mem_walkSubgroup_spitzerWalkPMF_iff]
    have h0 : (v - n • (![1, 0] : Fin 2 → ℤ)) 0 = v 0 - (n : ℤ) := by simp
    have h1 : (v - n • (![1, 0] : Fin 2 → ℤ)) 1 = v 1 := by simp
    rw [h0, h1]; omega
  by_cases h : (n : ℤ) = v 0 + v 1
  · rw [Set.indicator_of_mem (hmem.mpr h)]; simp [h]
  · rw [Set.indicator_of_notMem (fun hm ↦ h (hmem.mp hm))]; simp [h]
/-- Coordinate-pair form $\Theta_p(n, (x, y)) = \delta_{n, x + y}$. -/
theorem danceFn_spitzerWalkPMF_pair (n : ℕ) (x y : ℤ) :
    danceFn spitzerWalkPMF n ![x, y] = if (n : ℤ) = x + y then 1 else 0 :=
  danceFn_spitzerWalkPMF n ![x, y]
/-- Space-twisting automorphism $T : \mathbb{Z}^2 \simeq_+ \mathbb{Z}^2$ sending $(x, y) \mapsto
(x, x + y)$ (line 1860). -/
def spitzerTwist : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) where
  toFun v := ![v 0, v 0 + v 1]
  invFun w := ![w 0, w 1 - w 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> [simp; (simp; ring)]
@[simp] theorem spitzerTwist_apply (v : Fin 2 → ℤ) : spitzerTwist v = ![v 0, v 0 + v 1] := by rfl
theorem spitzerTwist_pair (x y : ℤ) : spitzerTwist ![x, y] = ![x, x + y] := by rfl
@[simp] theorem spitzerTwist_symm_pair (b c : ℤ) : spitzerTwist.symm ![b, c] = ![b, c - b] := by
  rfl
/-- Twisted driving distribution $q = T_*(p)$ on $\mathbb{Z}^2$ (line 1862). -/
def spitzerTwistedPMF : PMF (Fin 2 → ℤ) :=
  spitzerWalkPMF.map spitzerTwist
/-- Support `{![0, 1], ![1, 1]}` of `spitzerTwistedPMF` (line 1862). -/
@[simp] theorem support_spitzerTwistedPMF : spitzerTwistedPMF.support = {![0, 1], ![1, 1]} := by
  rw [spitzerTwistedPMF, PMF.support_map, support_spitzerWalkPMF, Set.image_pair]
  simp [Set.pair_comm]
/-- Real probability mass formula for `spitzerTwistedPMF` (line 1862). -/
theorem toReal_spitzerTwistedPMF (w : Fin 2 → ℤ) :
    (spitzerTwistedPMF w).toReal = if w = ![0, 1] ∨ w = ![1, 1] then 1 / 2 else 0 := by
  have heq : spitzerTwistedPMF w = spitzerWalkPMF (spitzerTwist.symm w) := by
    rw [spitzerTwistedPMF, PMF.map_apply]
    refine (tsum_eq_single (spitzerTwist.symm w) fun v hv ↦ ?_).trans (by simp)
    split_ifs with h <;> [exact absurd (spitzerTwist.symm_apply_eq.mpr h).symm hv; rfl]
  rw [heq, toReal_spitzerWalkPMF]
  have hiff : (spitzerTwist.symm w = ![1, 0] ∨ spitzerTwist.symm w = ![0, 1]) ↔
      (w = ![0, 1] ∨ w = ![1, 1]) := by
    rw [spitzerTwist.symm_apply_eq, spitzerTwist.symm_apply_eq]; simp [or_comm]
  exact if_congr hiff rfl rfl
/-- Fourier transform $\widehat{q}(\beta, \gamma) = \frac{1}{2}(1 + e^{i\beta}) e^{i\gamma}$
(line 1864). -/
theorem fourierTransform_spitzerTwistedPMF (β γ : ℝ) :
    fourierTransform spitzerTwistedPMF
        (torusDualEquiv 2 (Multiplicative.ofAdd (realToTorus ![β, γ]))) =
      (1 + Complex.exp (Complex.I * (β : ℂ))) / 2 * Complex.exp (Complex.I * (γ : ℂ)) := by
  have hpmf : spitzerTwistedPMF = spitzerWalkPMF.map spitzerTwist.toAddMonoidHom :=
    PMF.ext fun _ ↦ rfl
  rw [hpmf, fourierTransform_map_addMonoidHom]
  have hdual : dualMap spitzerTwist.toAddMonoidHom
      (torusDualEquiv 2 (Multiplicative.ofAdd (realToTorus ![β, γ]))) =
      torusDualEquiv 2 (Multiplicative.ofAdd (realToTorus ![β + γ, γ])) := by
    refine PontryaginDual.ext fun v ↦ ?_
    rw [← ofAdd_toAdd v, dualMap_apply]; apply Circle.ext
    rw [← charEval_def, ← charEval_def, charEval_torusDualEquiv_realToTorus,
      charEval_torusDualEquiv_realToTorus]
    congr 1; congr 1; congr 1
    change ![β, γ] ⬝ᵥ intCastVec (spitzerTwist v.toAdd) = ![β + γ, γ] ⬝ᵥ intCastVec v.toAdd
    simp only [spitzerTwist_apply, dotProduct, Fin.sum_univ_two, intCastVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
  rw [hdual, fourierTransform_spitzerWalkPMF,
    show Complex.I * ((β + γ : ℝ) : ℂ) = Complex.I * (β : ℂ) + Complex.I * (γ : ℂ) by
      push_cast; ring, Complex.exp_add]
  ring
/-- Phase subgroup $\Omega(q) = \{0\} \times \mathbb{T}$ of `spitzerTwistedPMF` (line 1866). -/
theorem mem_omegaSubgroup_spitzerTwistedPMF_iff (ω : Torus 2) :
    torusDualEquiv 2 (Multiplicative.ofAdd ω) ∈ omegaSubgroup spitzerTwistedPMF ↔ ω 0 = 0 := by
  have hpmf : spitzerTwistedPMF = spitzerWalkPMF.map spitzerTwist.toAddMonoidHom :=
    PMF.ext fun _ ↦ rfl
  rw [mem_omegaSubgroup, hpmf, fourierTransform_map_addMonoidHom, ← mem_omegaSubgroup]
  have hdual : dualMap spitzerTwist.toAddMonoidHom (torusDualEquiv 2 (Multiplicative.ofAdd ω)) =
      torusDualEquiv 2 (Multiplicative.ofAdd ![ω 0 + ω 1, ω 1]) := by
    obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (ω 0)
    obtain ⟨r₁, hr₁⟩ := QuotientAddGroup.mk_surjective (ω 1)
    refine PontryaginDual.ext fun v ↦ ?_
    rw [← ofAdd_toAdd v, dualMap_apply, torusDualEquiv_apply, torusDualEquiv_apply,
      Fin.prod_univ_two, Fin.prod_univ_two]
    change AddCircle.homeomorphCircle' (ω 0) ^ (v.toAdd 0) *
        AddCircle.homeomorphCircle' (ω 1) ^ (v.toAdd 0 + v.toAdd 1) =
      AddCircle.homeomorphCircle' (ω 0 + ω 1) ^ (v.toAdd 0) *
        AddCircle.homeomorphCircle' (ω 1) ^ (v.toAdd 1)
    rw [← hr₀, ← hr₁, ← QuotientAddGroup.mk_add, AddCircle.homeomorphCircle'_apply_mk,
      AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk, Circle.exp_add,
      mul_zpow, zpow_add, mul_assoc]
  rw [hdual, mem_omegaSubgroup_spitzerWalkPMF_iff]; simp
/-- Dance function $\Theta_q(n, (b, c)) = \delta_{n, c}$ of `spitzerTwistedPMF` (line 1868). -/
theorem danceFn_spitzerTwistedPMF (n : ℕ) (b c : ℤ) :
    danceFn spitzerTwistedPMF n ![b, c] = if (n : ℤ) = c then 1 else 0 := by
  have h := danceFn_map_addEquiv spitzerTwist spitzerWalkPMF n (spitzerTwist.symm ![b, c])
  rw [spitzerTwist.apply_symm_apply] at h
  rw [show spitzerTwistedPMF = spitzerWalkPMF.map spitzerTwist from rfl, h, spitzerTwist_symm_pair,
    danceFn_spitzerWalkPMF_pair, add_sub_cancel]
/-- Isomorphism relation $\Theta_p(n, (x, y)) = \Theta_q(n, T(x, y))$ (line 1876). -/
theorem danceFn_spitzerWalkPMF_eq_twisted (n : ℕ) (x y : ℤ) :
    danceFn spitzerWalkPMF n ![x, y] = danceFn spitzerTwistedPMF n (spitzerTwist ![x, y]) :=
  (danceFn_map_addEquiv spitzerTwist spitzerWalkPMF n ![x, y]).symm
/-- Convolution-power relation $p^{(n)}(x, y) = q^{(n)}(T(x, y))$ (line 1880). -/
theorem convPow_spitzerWalkPMF_eq_twisted (n : ℕ) (x y : ℤ) :
    convPow spitzerWalkPMF n ![x, y] = convPow spitzerTwistedPMF n (spitzerTwist ![x, y]) :=
  (convPow_map_addEquiv_apply spitzerTwist spitzerWalkPMF n ![x, y]).symm
private def finTwoToModelEquiv : (Fin 2 → ℤ) ≃+ ModelGroup Unit 1 1 where
  toFun w := ((), fun _ ↦ w 0, fun _ ↦ w 1)
  invFun h := ![h.2.1 0, h.2.2 0]
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv := fun ⟨_, b, c⟩ ↦ Prod.ext rfl
    (Prod.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
      (funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl))
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl rfl)
private lemma hasConstThirdFactor_spitzerModel :
    HasConstThirdFactor (spitzerTwistedPMF.map finTwoToModelEquiv) (fun _ ↦ 1) := by
  rw [hasConstThirdFactor_iff]; intro h hh
  rw [PMF.support_map, support_spitzerTwistedPMF] at hh; rcases hh with ⟨_, rfl | rfl, rfl⟩ <;> rfl
/-- First-factor marginal $q_B$ on $\mathbb{Z}^1$ assigning $1/2$ to $0$ and $1$ (line 1866). -/
def spitzerMarginalB : PMF (Fin 1 → ℤ) :=
  projB (spitzerTwistedPMF.map finTwoToModelEquiv)
/-- Real probability mass formula for `spitzerMarginalB`. -/
theorem toReal_spitzerMarginalB (b : Fin 1 → ℤ) :
    (spitzerMarginalB b).toReal = if b 0 = 0 ∨ b 0 = 1 then 1 / 2 else 0 := by
  rw [spitzerMarginalB, projB_apply_of_hasConstThirdFactor hasConstThirdFactor_spitzerModel,
    tsum_fintype, Fintype.univ_punit, Finset.sum_singleton]
  have heq : (spitzerTwistedPMF.map finTwoToModelEquiv) ((), b, fun _ ↦ 1) =
      spitzerTwistedPMF ![b 0, 1] := by
    rw [PMF.map_apply]
    refine (tsum_eq_single ![b 0, 1] fun w hw ↦ ?_).trans ?_
    · split_ifs with h
      · refine absurd ?_ hw
        have h1 := congrFun (congrArg (fun x : ModelGroup Unit 1 1 ↦ x.2.1) h) 0
        have h2 := congrFun (congrArg (fun x : ModelGroup Unit 1 1 ↦ x.2.2) h) 0
        ext i; fin_cases i <;> [exact h1.symm; exact h2.symm]
      · rfl
    · split_ifs with h
      · rfl
      · exfalso; apply h; dsimp [finTwoToModelEquiv]
        exact Prod.ext rfl (Prod.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]) rfl)
  rw [heq, toReal_spitzerTwistedPMF]; simp
/-- Support `{0, 1} ⊆ ℤ¹` of `spitzerMarginalB` (line 1862). -/
@[simp] theorem support_spitzerMarginalB : spitzerMarginalB.support = {0, fun _ ↦ 1} := by
  ext b
  have hnt := spitzerMarginalB.apply_ne_top b
  have hiff : spitzerMarginalB b ≠ 0 ↔ (spitzerMarginalB b).toReal ≠ 0 :=
    ⟨fun h0 ↦ ENNReal.toReal_ne_zero.mpr ⟨h0, hnt⟩, fun hr ↦ (ENNReal.toReal_ne_zero.mp hr).1⟩
  rw [PMF.mem_support_iff, hiff, toReal_spitzerMarginalB]
  by_cases h : b 0 = 0 ∨ b 0 = 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    refine ⟨fun _ ↦ ?_, fun _ ↦ by norm_num⟩
    rcases h with h0 | h1
    · exact Or.inl (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
    · exact Or.inr (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h1)
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    refine ⟨fun hc ↦ absurd rfl hc, fun hm ↦ absurd ?_ h⟩
    rcases hm with rfl | rfl <;> simp
private lemma hasFullDimSecondProj_spitzerModel :
    HasFullDimSecondProj (spitzerTwistedPMF.map finTwoToModelEquiv) := by
  rw [hasFullDimSecondProj_iff]; refine ⟨le_rfl, ?_⟩
  have himg : ((fun h : ModelGroup Unit 1 1 ↦ h.2.1) ''
      (spitzerTwistedPMF.map finTwoToModelEquiv).support) = spitzerMarginalB.support := by
    rw [spitzerMarginalB, projB_def, PMF.support_map projBHom]
    exact congrArg (· '' (spitzerTwistedPMF.map finTwoToModelEquiv).support)
      (funext fun (h : ModelGroup Unit 1 1) ↦ (projBHom_apply h).symm)
  rw [himg, support_spitzerMarginalB, isIntSetOfDim_self_iff_forall_dotProduct_ne_const]
  refine ⟨⟨0, Or.inl rfl⟩, fun η hη c hall ↦ hη ?_⟩
  have h0 := hall 0 (Or.inl rfl); have h1 := hall (fun _ ↦ 1) (Or.inr rfl)
  simp only [dotProduct, Fin.sum_univ_one, intCastVec_apply, Pi.zero_apply, Int.cast_zero,
    Int.cast_one, mul_zero, mul_one] at h0 h1
  ext i; rw [Subsingleton.elim i 0, Pi.zero_apply]; linarith
/-- `spitzerMarginalB` drives a genuinely $1$-dimensional walk on $\mathbb{Z}^1$ (line 1862). -/
theorem isGenuinelyFullDimWalk_spitzerMarginalB : IsGenuinelyFullDimWalk spitzerMarginalB :=
  isGenuinelyFullDimWalk_projB hasFullDimSecondProj_spitzerModel
/-- $\Omega(q_B) = \{0\}$ (trivial subgroup, line 1866). -/
@[simp] theorem omegaSubgroup_spitzerMarginalB : omegaSubgroup spitzerMarginalB = ⊥ := by
  rw [eq_bot_iff]; intro ξ hξ; rw [Subgroup.mem_bot]
  have h0 : (0 : Fin 1 → ℤ) ∈ spitzerMarginalB.support := by simp
  have h1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ spitzerMarginalB.support := by simp
  have hsub : charEval ξ (fun _ : Fin 1 ↦ (1 : ℤ)) = 1 := by
    simpa using (mem_omegaSubgroup_iff_forall_walkSubgroup spitzerMarginalB ξ).mp hξ _
      (sub_mem_walkSubgroup h1 h0)
  refine PontryaginDual.ext fun g ↦ ?_
  have hg : g.toAdd = g.toAdd 0 • (fun _ : Fin 1 ↦ (1 : ℤ)) :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; simp
  rw [← ofAdd_toAdd g, hg]
  have hc := charEval_zsmul ξ (g.toAdd 0) (fun _ ↦ 1)
  rw [hsub, one_zpow, charEval_def] at hc; exact Subtype.ext hc
private lemma toReal_spitzerMarginalB_eq_zero_of_notMem {b : Fin 1 → ℤ}
    (hb : b ∉ ({0, fun _ ↦ 1} : Finset (Fin 1 → ℤ))) : (spitzerMarginalB b).toReal = 0 := by
  have hb0 : ¬ (b 0 = 0 ∨ b 0 = 1) := fun h ↦ hb <| by
    have hbeq : b = fun _ ↦ b 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    rcases h with h0 | h1
    · exact Finset.mem_insert.mpr (Or.inl (hbeq.trans (by rw [h0]; rfl)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hbeq.trans (by rw [h1]))))
  rw [toReal_spitzerMarginalB, ite_eq_right_iff.mpr fun hc ↦ absurd hc hb0]
/-- Mean $\mu = \mathrm{E}[q_B] = 1/2$ of `spitzerMarginalB` (line 1870). -/
theorem walkMean_spitzerMarginalB : walkMean spitzerMarginalB 0 = 1 / 2 := by
  rw [walkMean_apply, tsum_eq_sum (s := {0, fun _ ↦ 1}) fun b hb ↦ by
    rw [toReal_spitzerMarginalB_eq_zero_of_notMem hb, mul_zero]]
  rw [Finset.sum_pair (fun h ↦ by simpa using congrFun h 0 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ 1),
    toReal_spitzerMarginalB, toReal_spitzerMarginalB]
  norm_num
/-- Variance $\Gamma = \mathrm{Var}(q_B) = 1/4$ of `spitzerMarginalB` (line 1870). -/
theorem walkCovMatrix_spitzerMarginalB : walkCovMatrix spitzerMarginalB 0 0 = 1 / 4 := by
  rw [walkCovMatrix_apply, walkMean_spitzerMarginalB,
    tsum_eq_sum (s := {0, fun _ ↦ 1}) fun b hb ↦ by
      rw [toReal_spitzerMarginalB_eq_zero_of_notMem hb, mul_zero]]
  rw [Finset.sum_pair (fun h ↦ by simpa using congrFun h 0 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ 1),
    toReal_spitzerMarginalB, toReal_spitzerMarginalB]
  norm_num

/-- Explicit Gaussian heat kernel $K_{q_B}^n(b - n/2) = \sqrt{\frac{2}{\pi n}}
\exp\left(-\frac{2}{n}(b - \frac{n}{2})^2\right)$ for $n \ge 1$ (line 1873). -/
theorem heatKernel_spitzerMarginalB {n : ℕ} (hn : 1 ≤ n) (b : ℤ) :
    heatKernel spitzerMarginalB n
        (intCastVec (fun _ : Fin 1 ↦ b) - (n : ℝ) • walkMean spitzerMarginalB) =
      Real.sqrt (2 / (Real.pi * (n : ℝ))) *
        Real.exp (-2 / (n : ℝ) * ((b : ℝ) - (n : ℝ) / 2) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hΓ : walkCovMatrix spitzerMarginalB = Matrix.diagonal (fun _ : Fin 1 ↦ 1 / 4) := by
    ext i j; fin_cases i; fin_cases j; exact walkCovMatrix_spitzerMarginalB
  have hΓ_inv : (Matrix.diagonal fun _ : Fin 1 ↦ (1 / 4 : ℝ))⁻¹ =
      Matrix.diagonal fun _ : Fin 1 ↦ 4 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
  rw [heatKernel_def, Nat.cast_one, hΓ, Matrix.det_diagonal, Fin.prod_univ_one, hΓ_inv]
  have hpre : (2 * Real.pi * (n : ℝ)) ^ (-(1 : ℝ) / 2) * (Real.sqrt (1 / 4))⁻¹ =
      Real.sqrt (2 / (Real.pi * (n : ℝ))) := by
    have hs4 : (Real.sqrt (1 / 4))⁻¹ = Real.sqrt 4 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, hs4, inv_mul_eq_div, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; field_simp; ring
  rw [hpre]; congr 2
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_one, Pi.sub_apply, Pi.smul_apply,
    intCastVec_apply, walkMean_spitzerMarginalB, smul_eq_mul]
  ring

/-- Uniform local limit theorem for the twisted walk $q^{(n)}(b, c)$ (lines 1872–1874). -/
theorem exists_convPow_spitzerTwistedPMF_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b c : ℤ,
      |(convPow spitzerTwistedPMF n ![b, c]).toReal -
        (if (n : ℤ) = c then
          Real.sqrt (2 / (Real.pi * (n : ℝ))) *
            Real.exp (-2 / (n : ℝ) * ((b : ℝ) - (n : ℝ) / 2) ^ 2)
        else 0)| < ε / Real.sqrt n := by
  let qM := spitzerTwistedPMF.map finTwoToModelEquiv
  have hqM2 : HasFiniteSecondMoment qM :=
    (hasFiniteSecondMoment_map_addEquiv_iff finTwoToModelEquiv _).mpr
      ((hasFiniteSecondMoment_map_addEquiv_iff spitzerTwist _).mpr
        hasFiniteSecondMoment_spitzerWalkPMF)
  obtain ⟨N₀, hN₀⟩ := exists_convPow_modelGroup_approx_heatKernel hqM2
    hasConstThirdFactor_spitzerModel hasFullDimSecondProj_spitzerModel hε
  refine ⟨max 1 N₀, fun n hn b c ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have h := hN₀ n ((le_max_right _ _).trans hn) (finTwoToModelEquiv ![b, c])
  rw [convPow_map_addEquiv_apply, danceFn_map_addEquiv, danceFn_spitzerTwistedPMF,
    show projB qM = spitzerMarginalB from rfl,
    show (finTwoToModelEquiv ![b, c]).2.1 = fun _ ↦ b from rfl,
    heatKernel_spitzerMarginalB hn1 b, show (Nat.card Unit : ℝ) = 1 by simp, div_one,
    Nat.cast_one, ← Real.sqrt_eq_rpow] at h
  refine h.trans_eq' ?_; congr 2; split_ifs <;> ring

/-- Uniform local limit theorem for Spitzer's walk $p^{(n)}(x, y)$ (line 1880). -/
theorem exists_convPow_spitzerWalkPMF_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x y : ℤ,
      |(convPow spitzerWalkPMF n ![x, y]).toReal -
        (if (n : ℤ) = x + y then
          Real.sqrt (2 / (Real.pi * (n : ℝ))) *
            Real.exp (-2 / (n : ℝ) * ((x : ℝ) - (n : ℝ) / 2) ^ 2)
        else 0)| < ε / Real.sqrt n := by
  obtain ⟨N, hN⟩ := exists_convPow_spitzerTwistedPMF_approx hε
  exact ⟨N, fun n hn x y ↦ by
    simpa [convPow_spitzerWalkPMF_eq_twisted, spitzerTwist_pair] using hN n hn x (x + y)⟩

/-- Wavefront uniform local limit theorem for Spitzer's walk (`\label{eq:SpitzerExample2}`,
line 1884). -/
theorem exists_convPow_spitzerWalkPMF_wavefront_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x y : ℤ,
      |(convPow spitzerWalkPMF n ![x, y]).toReal -
        (if (n : ℤ) = x + y then
          Real.sqrt (2 / (Real.pi * (n : ℝ))) *
            Real.exp (-((x : ℝ) - (y : ℝ)) ^ 2 / (2 * (n : ℝ)))
        else 0)| ≤
        if (n : ℤ) = x + y then ε / Real.sqrt n else 0 := by
  obtain ⟨N, hN⟩ := exists_convPow_spitzerWalkPMF_approx hε
  refine ⟨N, fun n hn x y ↦ ?_⟩
  split_ifs with hsum
  · have hn_eq : (n : ℝ) = (x : ℝ) + (y : ℝ) := by exact_mod_cast hsum
    have hexp : -2 / (n : ℝ) * ((x : ℝ) - (n : ℝ) / 2) ^ 2 =
        -((x : ℝ) - (y : ℝ)) ^ 2 / (2 * (n : ℝ)) := by
      by_cases hn0 : (n : ℝ) = 0
      · simp [hn0]
      · field_simp [hn0]; rw [hn_eq]; ring
    have hlt := hN n hn x y
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hsum hc, hexp] at hlt
    exact hlt.le
  · have hp0 : convPow spitzerWalkPMF n ![x, y] = 0 :=
      not_not.mp <| ((convPow spitzerWalkPMF n).mem_support_iff ![x, y]).not.mp fun hmem ↦
        hsum (coord_sum_eq_of_mem_support_convPow_spitzerWalkPMF hmem)
    simp [hp0]

end Papers.arxiv_2507_00399
end
end
