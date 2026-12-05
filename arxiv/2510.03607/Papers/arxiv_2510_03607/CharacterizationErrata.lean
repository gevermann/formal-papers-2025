module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobi David Olabiyi, "Multiplication
   Operator Semigroups on Banach lattice valued continuous function spaces", arXiv:2510.03607,
   https://arxiv.org/abs/2510.03607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03607.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Characterization Counterexample and Notes for `arXiv:2510.03607`

This module formalizes the standing and local hypotheses of the characterization theorem and lemma
in Olabiyi (2025), *Multiplication Operator Semigroups on Banach lattice valued continuous function
spaces* (`arXiv:2510.03607`), proves non-vacuity of those hypotheses on a non-degenerate compact
Hausdorff space and infinite-dimensional complex Banach lattice, and establishes refutations of
both Lemma 1 and Theorem 1 under standard Lean axioms.

Specifically, taking $\Omega_0 = \mathbb{N} \cup \{\infty\}$ (`OnePoint ℕ`) and
$E_0 = C_0(\mathbb{N}, \mathbb{C})$, and defining $m_t(n) = I + (e^{itn} - 1) P_n$ for
$n \in \mathbb{N}$ (where $P_n$ is the $n$-th coordinate projection) and $m_t(\infty) = I$,
we show:

1. $m_t \in C_b(\Omega_0, \mathcal{Z}(E_0)_{\mathbf{s}})$ for every $t \ge 0$.
2. The induced multiplication operators $\mathcal{T}(t)s(x) = m_t(x)s(x)$ form a strongly
   continuous semigroup on $C_0(\Omega_0, E_0)$.
3. For each $x \in \Omega_0$, the pointwise semigroup $T_x(t) = m_t(x)$ is operator-norm continuous
   on $E_0$.
4. Nevertheless, no continuous map $\phi : \Omega_0 \to \mathcal{Z}(E_0)_{\mathbf{s}}$ satisfies
   $m_t(x) = e^{t\phi(x)}$ for all $t \ge 0$ and $x \in \Omega_0$, since differentiating at $t = 0$
   forces $\phi(n) = in P_n$ with $\|\phi(n)\| = n \to \infty$, contradicting the Banach–Steinhaus
   uniform norm boundedness of an SOT-continuous map on the compact space $\Omega_0$.

## Main declarations

- `Papers.arxiv_2510_03607.IsMultSemigroupWithUniformPointwise`
- `Papers.arxiv_2510_03607.IsMultSemigroupWithUniformPointwise.toStronglyContinuousSemigroup`
- `Papers.arxiv_2510_03607.ceSpace`, `Papers.arxiv_2510_03607.ceLattice`
- `Papers.arxiv_2510_03607.coordProj`, `Papers.arxiv_2510_03607.ceCentreOp`,
  `Papers.arxiv_2510_03607.ceCbMap`
- `Papers.arxiv_2510_03607.exists_standing_hypotheses_inhabited`
- `Papers.arxiv_2510_03607.not_exists_continuous_generator_ce`
- `Papers.arxiv_2510_03607.lem_msg2_disproof`
- `Papers.arxiv_2510_03607.thm1_disproof`

## Source correspondence

- `main.tex`:
  - Theorem 1 (`main.tex:204-223`): refuted by `thm1_disproof`.
  - Lemma 1 (`main.tex:433-442`): refuted by `lem_msg2_disproof`.

In `main.tex`, the proof of Lemma 1 (`main.tex:458`)
passes to a uniform parameter $t_1 \in (0, 1]$ across all $n \in \mathbb{N}$ when taking
$t \downarrow 0$ in the pointwise limits
$\phi(x_n)z_0 = \lim_{t \downarrow 0} t^{-1}(T_{x_n}(t)z_0 - z_0)$, even though convergence at
$x_n$ need not be uniform in $n$. Because Theorem 1 (`main.tex:469`) relies directly on Lemma 1,
both Lemma 1 and Theorem 1 fail under all standing and local hypotheses, as demonstrated by
`lem_msg2_disproof` and `thm1_disproof`.
-/

public section

noncomputable section

open ComplexBanachLattice Filter Set Topology
open scoped ZeroAtInfty NNReal OnePoint

universe u v

namespace Papers.arxiv_2510_03607

/-! ### Standing and Local Hypotheses (Lemma 1 and Theorem 1) -/

/-- The standing and local hypotheses of the characterization lemma and main theorem: `m` is a
family in $C_b(\Omega, \mathcal{Z}(E)_{\mathbf{s}})$ whose induced multiplication operators form a
$C_0$-semigroup on $C_0(\Omega, E)$ and whose pointwise operators $t \mapsto m_t(x)$ form a
uniformly (operator-norm) continuous semigroup on $E$ for every $x \in \Omega$. -/
structure IsMultSemigroupWithUniformPointwise
    (Ω : Type v) (E : Type u)
    [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
    (m : ℝ≥0 → CbCentreSOT Ω E) : Prop where
  /-- The induced multiplication operator at `t = 0` is the identity on `C₀(Ω, E)`. -/
  map_zero : multOpCLM (m 0) = ContinuousLinearMap.id ℂ C₀(Ω, E)
  /-- The induced multiplication operators on `C₀(Ω, E)` satisfy the semigroup law. -/
  map_add : ∀ s t : ℝ≥0,
    multOpCLM (m (s + t)) = (multOpCLM (m s)).comp (multOpCLM (m t))
  /-- Strong continuity at `0` of the induced multiplication semigroup on `C₀(Ω, E)`. -/
  continuousAt_zero : ∀ f : C₀(Ω, E),
    ContinuousAt (fun t : ℝ≥0 ↦ multOpCLM (m t) f) 0
  /-- At each point `x : Ω`, the pointwise operator at `t = 0` is the identity on `E`. -/
  pointwise_zero : ∀ x : Ω,
    (m 0 x : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E
  /-- At each point `x : Ω`, the pointwise operators satisfy the semigroup law. -/
  pointwise_add : ∀ x : Ω, ∀ s t : ℝ≥0,
    (m (s + t) x : E →L[ℂ] E) =
      (m s x : E →L[ℂ] E).comp (m t x : E →L[ℂ] E)
  /-- At each point `x : Ω`, the pointwise semigroup is operator-norm continuous in `t`. -/
  pointwise_continuous : ∀ x : Ω,
    Continuous fun t : ℝ≥0 ↦ (m t x : E →L[ℂ] E)

section InducedSemigroup

variable {Ω : Type v} {E : Type u}
  [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
  {m : ℝ≥0 → CbCentreSOT Ω E}

/-- The strongly continuous multiplication semigroup on `C₀(Ω, E)` induced by a family `m`
satisfying `IsMultSemigroupWithUniformPointwise`. -/
def IsMultSemigroupWithUniformPointwise.toStronglyContinuousSemigroup
    (hm : IsMultSemigroupWithUniformPointwise Ω E m) :
    TauCeti.Semigroups.StronglyContinuousSemigroup C₀(Ω, E) where
  toFun t := (multOpCLM (m t)).restrictScalars ℝ
  map_zero' := by
    ext f x
    simp [hm.map_zero]
  map_add' s t := by
    ext f x
    simp [hm.map_add s t]
  continuousAt_zero' f := hm.continuousAt_zero f

@[simp]
theorem IsMultSemigroupWithUniformPointwise.toStronglyContinuousSemigroup_apply
    (hm : IsMultSemigroupWithUniformPointwise Ω E m) (t : ℝ≥0) :
    hm.toStronglyContinuousSemigroup t = (multOpCLM (m t)).restrictScalars ℝ :=
  (rfl)

/-- The induced multiplication semigroup on `C₀(Ω, E)` is complex-linear at every time `t`. -/
theorem IsMultSemigroupWithUniformPointwise.isComplexLinear
    (hm : IsMultSemigroupWithUniformPointwise Ω E m) :
    hm.toStronglyContinuousSemigroup.IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c f
  exact (multOpCLM (m t)).map_smul c f

end InducedSemigroup

/-! ### Counterexample Construction on `OnePoint ℕ × C₀(ℕ, ℂ)` -/

/-- The compact Hausdorff base space $\Omega_0 = \mathbb{N} \cup \{\infty\}$ (`OnePoint ℕ`). -/
abbrev ceSpace : Type := OnePoint ℕ

/-- The infinite-dimensional complex Banach lattice $E_0 = C_0(\mathbb{N}, \mathbb{C})$. -/
abbrev ceLattice : Type := C₀(ℕ, ℂ)

/-- The `n`-th coordinate projection on $C_0(\mathbb{N}, \mathbb{C})$, sending `f` to the
sequence equal to `f n` at `n` and `0` elsewhere. -/
def coordProj (n : ℕ) : ceLattice →L[ℂ] ceLattice :=
  (ZeroAtInftyContinuousMap.singleCLM ℂ n).comp (ZeroAtInftyContinuousMap.evalCLM ℂ n)

lemma coordProj_def (n : ℕ) :
    coordProj n =
      (ZeroAtInftyContinuousMap.singleCLM ℂ n).comp (ZeroAtInftyContinuousMap.evalCLM ℂ n) :=
  (rfl)

@[simp]
theorem coordProj_apply (n : ℕ) (f : ceLattice) (k : ℕ) :
    coordProj n f k = if k = n then f n else 0 := by
  rw [coordProj_def, ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
    ZeroAtInftyContinuousMap.singleCLM_apply, ZeroAtInftyContinuousMap.single_apply]

/-- `coordProj n f` equals the coordinate vector `ZeroAtInftyContinuousMap.single n (f n)`. -/
theorem coordProj_eq_single (n : ℕ) (f : ceLattice) :
    coordProj n f = ZeroAtInftyContinuousMap.single n (f n) := by
  ext k
  rw [coordProj_apply, ZeroAtInftyContinuousMap.single_apply]

/-- Every coordinate projection `coordProj n` lies in the centre `Centre ceLattice`. -/
theorem coordProj_mem_centre (n : ℕ) : coordProj n ∈ Centre ceLattice := by
  rw [mem_centre_iff, isCentralOperator_def]
  refine ⟨1, zero_le_one, fun f ↦ ?_⟩
  rw [ZeroAtInftyContinuousMap.le_def]
  intro k
  rw [ZeroAtInftyContinuousMap.complex_modulus_apply, one_smul,
    ZeroAtInftyContinuousMap.complex_modulus_apply, coordProj_apply]
  change ‖if k = n then f n else 0‖ ≤ ‖f k‖
  split_ifs with hk
  · subst hk; exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

/-- `coordProj n` bundled as an element of `Centre ceLattice`. -/
def coordProjCentre (n : ℕ) : Centre ceLattice :=
  ⟨coordProj n, coordProj_mem_centre n⟩

@[simp]
theorem coe_coordProjCentre (n : ℕ) :
    (coordProjCentre n : ceLattice →L[ℂ] ceLattice) = coordProj n :=
  (rfl)

/-- Each coordinate projection `coordProj n` is idempotent. -/
theorem coordProj_idem (n : ℕ) : (coordProj n).comp (coordProj n) = coordProj n := by
  ext f k
  rw [ContinuousLinearMap.comp_apply, coordProj_apply, coordProj_apply]
  by_cases h : k = n <;> simp [h]

/-- `coordProj n` fixes the `n`-th standard unit vector `single n 1`. -/
theorem coordProj_single (n : ℕ) :
    coordProj n (ZeroAtInftyContinuousMap.single n (1 : ℂ)) =
      ZeroAtInftyContinuousMap.single n 1 := by
  rw [coordProj_eq_single, ZeroAtInftyContinuousMap.single_eq_same]

/-- Pointwise central operator $m_t(x) \in \mathcal{Z}(E_0)$ defined by $m_t(\infty) = I$ and
$m_t(n) = I + (e^{itn} - 1) P_n$ for $n \in \mathbb{N}$. -/
def ceCentreOp (t : ℝ≥0) (x : ceSpace) : Centre ceLattice :=
  x.elim 1 fun n ↦
    1 + (Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1) • coordProjCentre n

@[simp]
theorem ceCentreOp_infty (t : ℝ≥0) : ceCentreOp t ∞ = 1 :=
  (rfl)

@[simp]
theorem ceCentreOp_nat (t : ℝ≥0) (n : ℕ) :
    ceCentreOp t (n : ceSpace) =
      1 + (Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1) • coordProjCentre n :=
  (rfl)

private lemma exp_smul_idem {P : ceLattice →L[ℂ] ceLattice} (hP : P.comp P = P) (z : ℂ) :
    NormedSpace.exp (z • P) = 1 + (Complex.exp z - 1) • P := by
  let : CompleteSpace ceLattice := ComplexBanachLattice.completeSpace ceLattice
  have hpow : ∀ k : ℕ, (z • P) ^ (k + 1) = z ^ (k + 1) • P := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [mul_apply_eq_comp, smul_apply, smul_apply, map_smul, smul_smul, smul_apply]
      have hPP : P (P f) = P f := DFunLike.congr_fun hP f
      rw [hPP, ← pow_succ]
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  have hsum : Summable fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ • (z • P) ^ k :=
    NormedSpace.expSeries_summable' (z • P)
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  have hterm :
      (fun k : ℕ ↦ (Nat.factorial (k + 1) : ℂ)⁻¹ • (z • P) ^ (k + 1)) =
        fun k : ℕ ↦ (((Nat.factorial (k + 1) : ℂ)⁻¹ * z ^ (k + 1)) • P) := by
    ext k
    rw [hpow k, smul_smul]
  rw [hterm]
  have hcsum : Summable fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ • z ^ k :=
    NormedSpace.expSeries_summable' z
  have hcsum_tail : Summable fun k : ℕ ↦ (Nat.factorial (k + 1) : ℂ)⁻¹ * z ^ (k + 1) := by
    simpa only [smul_eq_mul] using (summable_nat_add_iff 1).mpr hcsum
  have htsum_smul :
      (∑' k : ℕ, ((Nat.factorial (k + 1) : ℂ)⁻¹ * z ^ (k + 1)) • P) =
        (∑' k : ℕ, (Nat.factorial (k + 1) : ℂ)⁻¹ * z ^ (k + 1)) • P :=
    hcsum_tail.tsum_smul_const P
  rw [htsum_smul]
  have hcexp :
      (∑' k : ℕ, (Nat.factorial (k + 1) : ℂ)⁻¹ * z ^ (k + 1)) = Complex.exp z - 1 := by
    have h1 : Complex.exp z = ∑' k : ℕ, (Nat.factorial k : ℂ)⁻¹ • z ^ k := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    rw [hcsum.tsum_eq_zero_add] at h1
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, smul_eq_mul, mul_one] at h1
    exact eq_sub_of_add_eq' h1.symm
  rw [hcexp]

/-- At every `n : ℕ`, `ceCentreOp t n` equals the operator exponential
`NormedSpace.exp ((t : ℝ) • ((Complex.I * n) • coordProj n))`. -/
theorem ceCentreOp_eq_exp (t : ℝ≥0) (n : ℕ) :
    (ceCentreOp t (n : ceSpace) : ceLattice →L[ℂ] ceLattice) =
      NormedSpace.exp ((t : ℝ) • ((Complex.I * (n : ℂ)) • coordProj n)) := by
  have hsmul :
      (t : ℝ) • ((Complex.I * (n : ℂ)) • coordProj n) =
        ((((t : ℝ) * (n : ℝ) : ℝ) : ℂ) * Complex.I) • coordProj n := by
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [hsmul, exp_smul_idem (coordProj_idem n)]
  simp only [ceCentreOp_nat, Centre.coe_add, Centre.coe_one, Centre.coe_smul, coe_coordProjCentre]

private lemma ceCentreOp_nat_sub_one_apply (t : ℝ≥0) (n : ℕ) (f : ceLattice) :
    (ceCentreOp t (n : ceSpace) : ceLattice →L[ℂ] ceLattice) f - f =
      (Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1) •
        ZeroAtInftyContinuousMap.single n (f n) := by
  simp only [ceCentreOp_nat, Centre.coe_add, Centre.coe_one, Centre.coe_smul, coe_coordProjCentre,
    add_apply, one_apply_eq_self, smul_apply, coordProj_eq_single, add_sub_cancel_left]

/-- For each `t : ℝ≥0`, `x ↦ ceCentreOp t x` is continuous into `CentreSOT ceLattice`. -/
theorem ceCentreOp_continuous_sot (t : ℝ≥0) :
    Continuous fun x : ceSpace ↦ CentreSOT.ofCentre (ceCentreOp t x) := by
  rw [CentreSOT.continuous_iff]
  intro f
  rw [OnePoint.continuous_iff_from_nat]
  simp only [CentreSOT.toCentre_ofCentre, ceCentreOp_infty, Centre.coe_one, one_apply_eq_self]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n : ℕ,
      ‖(ceCentreOp t (n : ceSpace) : ceLattice →L[ℂ] ceLattice) f - f‖ ≤ 2 * ‖f n‖ := by
    intro n
    rw [ceCentreOp_nat_sub_one_apply, norm_smul, ZeroAtInftyContinuousMap.norm_single]
    have hcoeff : ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1‖
          ≤ ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
        _ = 2 := by norm_num
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  have hf_norm : Tendsto (fun n : ℕ ↦ 2 * ‖f n‖) atTop (𝓝 0) := by
    have hf0 : Tendsto (fun n : ℕ ↦ f n) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using f.tendsto_cofinite
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hf0.norm
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hf_norm

/-- The bounded SOT-continuous central map $m_t \in C_b(\Omega_0, \mathcal{Z}(E_0)_{\mathbf{s}})$
for the counterexample. -/
def ceCbMap (t : ℝ≥0) : CbCentreSOT ceSpace ceLattice :=
  CbCentreSOT.ofCompact
    ⟨fun x ↦ CentreSOT.ofCentre (ceCentreOp t x), ceCentreOp_continuous_sot t⟩

@[simp]
theorem ceCbMap_apply (t : ℝ≥0) (x : ceSpace) : ceCbMap t x = ceCentreOp t x :=
  (rfl)

private lemma ceCentreOp_zero_coe (x : ceSpace) :
    (ceCentreOp 0 x : ceLattice →L[ℂ] ceLattice) = ContinuousLinearMap.id ℂ ceLattice := by
  induction x using OnePoint.rec with
  | infty => simp [ContinuousLinearMap.one_def]
  | coe n => simp [ceCentreOp_nat, ContinuousLinearMap.one_def]

private lemma ceCentreOp_add_coe (s t : ℝ≥0) (x : ceSpace) :
    (ceCentreOp (s + t) x : ceLattice →L[ℂ] ceLattice) =
      (ceCentreOp s x : ceLattice →L[ℂ] ceLattice).comp
        (ceCentreOp t x : ceLattice →L[ℂ] ceLattice) := by
  induction x using OnePoint.rec with
  | infty => simp [ContinuousLinearMap.one_def]
  | coe n =>
    ext f k
    simp only [ceCentreOp_nat, Centre.coe_add, Centre.coe_one, Centre.coe_smul,
      coe_coordProjCentre, add_apply, one_apply_eq_self, smul_apply,
      ContinuousLinearMap.comp_apply, coordProj_apply, smul_eq_mul, NNReal.coe_add]
    split_ifs with hk
    · subst hk
      have hadd : ∀ a b : ℂ,
          f k + (a * b - 1) * f k = f k + (b - 1) * f k + (a - 1) * (f k + (b - 1) * f k) :=
        fun a b ↦ by ring
      rw [← hadd]
      congr 4
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    · ring

/-- The counterexample family `ceCbMap` satisfies the identity law at `t = 0` on
$C_0(\Omega_0, E_0)$. -/
theorem ceCbMap_zero :
    multOpCLM (ceCbMap 0) = ContinuousLinearMap.id ℂ C₀(ceSpace, ceLattice) := by
  ext s x k
  simp [ceCentreOp_zero_coe]

/-- The counterexample family `ceCbMap` satisfies the semigroup law on $C_0(\Omega_0, E_0)$. -/
theorem ceCbMap_add (s t : ℝ≥0) :
    multOpCLM (ceCbMap (s + t)) = (multOpCLM (ceCbMap s)).comp (multOpCLM (ceCbMap t)) := by
  ext f x k
  simp [ceCentreOp_add_coe]

/-- The counterexample multiplication semigroup on $C_0(\Omega_0, E_0)$ is strongly continuous at
`t = 0`. -/
theorem ceCbMap_continuousAt_zero (s : C₀(ceSpace, ceLattice)) :
    ContinuousAt (fun t : ℝ≥0 ↦ multOpCLM (ceCbMap t) s) 0 := by
  rw [ContinuousAt, ceCbMap_zero, ContinuousLinearMap.id_apply, Metric.tendsto_nhds]
  intro ε hε
  have hs_nat : Tendsto (fun n : ℕ ↦ s (n : ceSpace)) atTop (𝓝 (s ∞)) :=
    (OnePoint.continuous_iff_from_nat _).mp s.continuous
  have hs_infty : Tendsto (fun n : ℕ ↦ (s ∞) n) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using (s ∞).tendsto_cofinite
  have hdiag_norm : Tendsto (fun n : ℕ ↦ ‖s (n : ceSpace) n‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ ‖s (n : ceSpace) - s ∞‖ + ‖(s ∞) n‖) atTop (𝓝 0) := by
      simpa only [norm_zero, add_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hs_nat).add hs_infty.norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
    calc ‖s (n : ceSpace) n‖
        = ‖(s (n : ceSpace) n - (s ∞) n) + (s ∞) n‖ := by ring_nf
      _ ≤ ‖s (n : ceSpace) n - (s ∞) n‖ + ‖(s ∞) n‖ := norm_add_le _ _
      _ ≤ ‖s (n : ceSpace) - s ∞‖ + ‖(s ∞) n‖ := by
          gcongr
          exact ZeroAtInftyContinuousMap.norm_coe_le_norm (s (n : ceSpace) - s ∞) n
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiag_norm) (ε / 4) (by positivity)
  have hN' : ∀ n : ℕ, N ≤ n → ‖s (n : ceSpace) n‖ < ε / 4 := fun n hn ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
  let δ : ℝ := (ε / 2) / ((N : ℝ) * ‖s‖ + 1)
  have hδ : 0 < δ := by positivity
  have ht_small : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ) < δ := by
    have ht0 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 0) (𝓝 (0 : ℝ)) :=
      NNReal.continuous_coe.tendsto 0
    exact (Metric.tendsto_nhds.mp ht0 δ hδ).mono fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg t.2] using ht
  filter_upwards [ht_small] with t ht
  rw [dist_eq_norm]
  refine ((ZeroAtInftyContinuousMap.norm_le (by positivity : 0 ≤ ε / 2)).mpr fun x ↦ ?_).trans_lt
    (half_lt_self hε)
  change ‖(multOpCLM (ceCbMap t) s) x - s x‖ ≤ ε / 2
  induction x using OnePoint.rec with
  | infty =>
    simp only [multOpCLM_apply, ceCbMap_apply, ceCentreOp_infty, Centre.coe_one,
      one_apply_eq_self, sub_self, norm_zero]
    positivity
  | coe n =>
    rw [multOpCLM_apply, ceCbMap_apply, ceCentreOp_nat_sub_one_apply, norm_smul,
      ZeroAtInftyContinuousMap.norm_single]
    by_cases hn : N ≤ n
    · have hcoeff : ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1‖
            ≤ ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
          _ = 2 := by norm_num
      have hsn := (hN' n hn).le
      calc ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1‖ * ‖s (n : ceSpace) n‖
          ≤ 2 * (ε / 4) := mul_le_mul hcoeff hsn (norm_nonneg _) (by positivity)
        _ = ε / 2 := by ring
    · have hnlt : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hn).le
      have hcoeff : ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1‖ ≤ (t : ℝ) * N := by
        calc ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1‖
            = ‖Complex.exp (Complex.I * (((t : ℝ) * (n : ℝ) : ℝ) : ℂ)) - 1‖ := by
                rw [mul_comm Complex.I _]
          _ ≤ ‖(t : ℝ) * (n : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
          _ = (t : ℝ) * (n : ℝ) := by
                rw [Real.norm_eq_abs]
                exact abs_of_nonneg (by positivity)
          _ ≤ (t : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hnlt t.2
      have hsn : ‖s (n : ceSpace) n‖ ≤ ‖s‖ :=
        (ZeroAtInftyContinuousMap.norm_coe_le_norm (s (n : ceSpace)) n).trans
          (ZeroAtInftyContinuousMap.norm_coe_le_norm s (n : ceSpace))
      calc ‖Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1‖ * ‖s (n : ceSpace) n‖
          ≤ ((t : ℝ) * N) * ‖s‖ :=
            mul_le_mul hcoeff hsn (norm_nonneg _) (mul_nonneg t.2 (Nat.cast_nonneg N))
        _ = (t : ℝ) * ((N : ℝ) * ‖s‖) := by ring
        _ ≤ (t : ℝ) * ((N : ℝ) * ‖s‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) t.2
        _ ≤ δ * ((N : ℝ) * ‖s‖ + 1) :=
            mul_le_mul_of_nonneg_right ht.le (by positivity)
        _ = ε / 2 := by
            dsimp [δ]
            field_simp [(by positivity : (N : ℝ) * ‖s‖ + 1 ≠ 0)]

/-- The counterexample family `ceCbMap` satisfies all standing and local hypotheses of
`IsMultSemigroupWithUniformPointwise` on `ceSpace` and `ceLattice`. -/
theorem ceCbMap_isMultSemigroupWithUniformPointwise :
    IsMultSemigroupWithUniformPointwise ceSpace ceLattice ceCbMap where
  map_zero := ceCbMap_zero
  map_add := ceCbMap_add
  continuousAt_zero := ceCbMap_continuousAt_zero
  pointwise_zero x := by simp [ceCentreOp_zero_coe]
  pointwise_add x s t := by simp [ceCentreOp_add_coe]
  pointwise_continuous x := by
    induction x using OnePoint.rec with
    | infty =>
      simpa [ceCbMap_apply, ceCentreOp_infty] using
        (continuous_const : Continuous fun _ : ℝ≥0 ↦ (1 : ceLattice →L[ℂ] ceLattice))
    | coe n =>
      simp only [ceCbMap_apply, ceCentreOp_nat, Centre.coe_add, Centre.coe_one, Centre.coe_smul,
        coe_coordProjCentre]
      refine continuous_const.add
        (Continuous.smul
          (f := fun t : ℝ≥0 ↦ Complex.exp (((t : ℝ) * (n : ℝ) : ℝ) * Complex.I) - 1)
          (g := fun _ : ℝ≥0 ↦ coordProj n) ?_ continuous_const)
      refine (Complex.continuous_exp.comp ?_).sub continuous_const
      exact ((Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.mul continuous_const)).mul continuous_const)

/-! ### Non-Vacuity and Refutation Theorems -/

/-- Joint non-vacuity of `IsMultSemigroupWithUniformPointwise` on a non-degenerate compact
Hausdorff base space and an infinite-dimensional complex Banach lattice. -/
theorem exists_standing_hypotheses_inhabited :
    ∃ (Ω : Type) (E : Type) (_ : TopologicalSpace Ω) (_ : LocallyCompactSpace Ω)
      (_ : T2Space Ω) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
      (_ : ComplexBanachLattice E) (m : ℝ≥0 → CbCentreSOT Ω E),
      Nonempty Ω ∧ Nontrivial E ∧ CompactSpace Ω ∧ IsMultSemigroupWithUniformPointwise Ω E m :=
  ⟨ceSpace, ceLattice, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ceCbMap, inferInstance,
    ⟨⟨ZeroAtInftyContinuousMap.single 0 (1 : ℂ), 0, fun h ↦ by
      have hn : ‖ZeroAtInftyContinuousMap.single 0 (1 : ℂ)‖ = 1 :=
        (ZeroAtInftyContinuousMap.norm_single 0 (1 : ℂ)).trans norm_one
      rw [h, norm_zero] at hn
      norm_num at hn⟩⟩,
    inferInstance, ceCbMap_isMultSemigroupWithUniformPointwise⟩

/-- No SOT-continuous map $\phi : \Omega_0 \to \mathcal{Z}(E_0)_{\mathbf{s}}$ can generate the
pointwise semigroups `(ceCbMap t x)`. -/
theorem not_exists_continuous_generator_ce :
    ¬ ∃ φ : C(ceSpace, CentreSOT ceLattice),
      ∀ (t : ℝ≥0) (x : ceSpace),
        (ceCbMap t x : ceLattice →L[ℂ] ceLattice) =
          NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : ceLattice →L[ℂ] ceLattice)) := by
  rintro ⟨φ, hφ⟩
  have hgen : ∀ n : ℕ,
      ((φ (n : ceSpace)).toCentre : ceLattice →L[ℂ] ceLattice) =
        (Complex.I * (n : ℂ)) • coordProj n := by
    intro n
    let A : ceLattice →L[ℂ] ceLattice := ((φ (n : ceSpace)).toCentre : ceLattice →L[ℂ] ceLattice)
    let B : ceLattice →L[ℂ] ceLattice := (Complex.I * (n : ℂ)) • coordProj n
    have hA : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const A (0 : ℝ)
    have hB : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • B)) B 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const B (0 : ℝ)
    have hAt :
        Tendsto (slope (fun t : ℝ ↦ NormedSpace.exp (t • A)) 0) (𝓝[>] 0) (𝓝 A) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp hA).2
    have hBt :
        Tendsto (slope (fun t : ℝ ↦ NormedSpace.exp (t • B)) 0) (𝓝[>] 0) (𝓝 B) :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp hB).2
    have heq :
        Set.EqOn (slope (fun t : ℝ ↦ NormedSpace.exp (t • A)) 0)
          (slope (fun t : ℝ ↦ NormedSpace.exp (t • B)) 0) (Set.Ioi (0 : ℝ)) := by
      intro t ht
      have h1 : NormedSpace.exp (t • A) = NormedSpace.exp (t • B) := by
        calc NormedSpace.exp (t • A)
            = (ceCbMap ⟨t, le_of_lt ht⟩ (n : ceSpace) : ceLattice →L[ℂ] ceLattice) :=
              (hφ ⟨t, le_of_lt ht⟩ (n : ceSpace)).symm
          _ = NormedSpace.exp (t • B) := ceCentreOp_eq_exp ⟨t, le_of_lt ht⟩ n
      simp only [slope_def_module, zero_smul, NormedSpace.exp_zero, h1]
    exact tendsto_nhds_unique (hAt.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ heq ht)) hBt
  obtain ⟨C, _, hC⟩ :=
    CentreSOT.exists_norm_le_on_of_isCompact φ.continuous isCompact_univ
  let n : ℕ := Nat.floor C + 1
  have hn_bound : (n : ℝ) ≤ ‖((φ (n : ceSpace)).toCentre : ceLattice →L[ℂ] ceLattice)‖ := by
    let e := ZeroAtInftyContinuousMap.single n (1 : ℂ)
    have he_norm : ‖e‖ = 1 :=
      (ZeroAtInftyContinuousMap.norm_single n (1 : ℂ)).trans norm_one
    have happly :
        ((φ (n : ceSpace)).toCentre : ceLattice →L[ℂ] ceLattice) e =
          (Complex.I * (n : ℂ)) • e := by
      rw [hgen n, smul_apply, coordProj_single]
    calc (n : ℝ)
        = ‖Complex.I * (n : ℂ)‖ * ‖e‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, he_norm, mul_one]
      _ = ‖((φ (n : ceSpace)).toCentre : ceLattice →L[ℂ] ceLattice) e‖ := by
          rw [happly, norm_smul]
      _ ≤ ‖((φ (n : ceSpace)).toCentre : ceLattice →L[ℂ] ceLattice)‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖((φ (n : ceSpace)).toCentre : ceLattice →L[ℂ] ceLattice)‖ := by rw [he_norm, mul_one]
  have hn_gt : C < (n : ℝ) := by
    simpa [n] using Nat.lt_floor_add_one C
  linarith [hC (n : ceSpace) (Set.mem_univ _)]

/-- Refutation of the global SOT-continuous generator lemma: even when the induced multiplication
semigroup is a $C_0$-semigroup on $C_0(\Omega, E)$ and every pointwise semigroup
$T_x(t) = m_t(x)$ is operator-norm continuous on $E$, there need not exist an SOT-continuous
function $\phi : \Omega \to \mathcal{Z}(E)_{\mathbf{s}}$ generating $m_t(x) = e^{t\phi(x)}$. -/
theorem lem_msg2_disproof :
    ¬ ∀ (Ω : Type) (E : Type)
      [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
      (m : ℝ≥0 → CbCentreSOT Ω E),
      IsMultSemigroupWithUniformPointwise Ω E m →
      ∃ φ : C(Ω, CentreSOT E),
        (∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
          BddAbove (Set.range fun x : Ω ↦
            ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)) ∧
        ∀ (t : ℝ≥0) (x : Ω),
          (m t x : E →L[ℂ] E) =
            NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E)) := by
  intro h
  obtain ⟨φ, _, hφ⟩ := h ceSpace ceLattice ceCbMap ceCbMap_isMultSemigroupWithUniformPointwise
  exact not_exists_continuous_generator_ce ⟨φ, hφ⟩

/-- Refutation of the full multiplication-semigroup characterization theorem combining existence of
an SOT-continuous generator $\phi : \Omega \to \mathcal{Z}(E)_{\mathbf{s}}$, generator
identification on $C_0(\Omega, E)$, and uniform continuity equivalence with boundedness of
$\phi$. -/
theorem thm1_disproof :
    ¬ ∀ (Ω : Type) (E : Type)
      [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [ComplexBanachLattice E]
      (m : ℝ≥0 → CbCentreSOT Ω E)
      (hm : IsMultSemigroupWithUniformPointwise Ω E m),
      ∃ (φ : C(Ω, CentreSOT E))
        (hExp : ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
          BddAbove (Set.range fun x : Ω ↦
            ‖NormedSpace.exp (t₀ • ((φ x).toCentre : E →L[ℂ] E))‖)),
        (∀ (t : ℝ≥0) (x : Ω),
          (m t x : E →L[ℂ] E) =
            NormedSpace.exp ((t : ℝ) • ((φ x).toCentre : E →L[ℂ] E))) ∧
        (∀ t : ℝ≥0, multOpCLM (m t) = multSemigroupOp φ hExp t) ∧
        hm.toStronglyContinuousSemigroup.complexGenerator hm.isComplexLinear = multOp φ ∧
        (Continuous (fun t : ℝ≥0 ↦ multSemigroupOp φ hExp t) ↔
          ∃ ψ : CbCentreSOT Ω E, ψ.toContinuousMap = φ) := by
  intro h
  obtain ⟨φ, _, hφ, _⟩ := h ceSpace ceLattice ceCbMap ceCbMap_isMultSemigroupWithUniformPointwise
  exact not_exists_continuous_generator_ce ⟨φ, hφ⟩

end Papers.arxiv_2510_03607
