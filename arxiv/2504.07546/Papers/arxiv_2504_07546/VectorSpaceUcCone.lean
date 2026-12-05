module

public import PaperLib.Analysis.LocallyConvex.LocallyConvexCone
public import PaperLib.Analysis.LocallyConvex.UniformCone
public import PaperLib.Analysis.FunctionalEquation.HyersUlam
public import Papers.arxiv_2504_07546.PexiderStability
public import Papers.arxiv_2504_07546.Corollaries

/-!
# Pexiderized Cauchy Stability in Vector-Space uc-Cones and Verification Examples

This module formalizes Theorem 2.11 of Jafar Mohammadpour, Abbas Najati, and
Iz-iddine EL-Fassi, *Hyers-Ulam Type Stability of the Pexiderized Cauchy Functional Equation in
Locally Convex Cones* (`arXiv:2504.07546v1`, CC0 1.0), together with:
- Every intermediate gauge inequality (`\eqref{p1}`–`\eqref{p5}`, the `4ε` second-difference bound,
  the dyadic telescoping estimate `\eqref{p}`, and the limit bound `\eqref{p9}`),
- Joint-satisfiability witnesses on genuine non-degenerate domains (`ExtendedRealCone` and `ℝ`),
- Compiling counterexamples on `ExtendedRealCone` certifying the two errata documented in
  `README.md#formalization-notes` (the converse of Lemma 2.3 when `λ_n = 0`, and the missing
  boundedness of `f(0)` in
  Theorem 2.4 and Corollary 2.8).
-/

open ConvexCone Filter

open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2504_07546

public section

/-! ### 1. Intermediate Gauge Inequalities (`\eqref{p1}`–`\eqref{p9}`) -/

section GaugeSteps

variable {C₁ : Type*} [AddCommMonoid C₁]
variable {P₂ : Type*} [AddCommGroup P₂] [Preorder P₂] [Module ℝ P₂] [IsPreorderedCone P₂]

/-- **Equation `\eqref{p1}`:** From `f(x + y) ∈ (ε • v)(g(x) + h(y))(ε • v)` in a preordered real
vector space, the Minkowski gauge `q = ucConeGauge v` satisfies `q(f(x + y) - g(x) - h(y)) ≤ ε`. -/
theorem pexider_gauge_eq_p1 {v : P₂} {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y))
    (x y : C₁) :
    ucConeGauge v (f (x + y) - g x - h y) ≤ ε := by
  have hsub : f (x + y) - (g x + h y) ∈ symmConeNhds (ε • v) 0 :=
    IsPreorderedCone.sub_mem_symmConeNhds_zero.1 (hpex x y)
  rw [sub_add_eq_sub_sub] at hsub
  exact ucConeGauge_le_of_mem_symmConeNhds_smul hε hsub

/-- **Equation `\eqref{p2}`:** Setting `y = x` in `\eqref{p1}` gives
`q(f(x + x) - g(x) - h(x)) ≤ ε`. -/
theorem pexider_gauge_eq_p2 {v : P₂} {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y))
    (x : C₁) :
    ucConeGauge v (f (x + x) - g x - h x) ≤ ε :=
  pexider_gauge_eq_p1 hε hpex x x

/-- **Equation `\eqref{p3}`:** Setting `y = 0` in `\eqref{p1}` gives
`q(f(x) - g(x) - h(0)) ≤ ε`. -/
theorem pexider_gauge_eq_p3 {v : P₂} {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y))
    (x : C₁) :
    ucConeGauge v (f x - g x - h 0) ≤ ε := by
  simpa using pexider_gauge_eq_p1 hε hpex x 0

/-- **Equation `\eqref{p4}`:** Setting `x = 0` in `\eqref{p1}` gives
`q(f(y) - g(0) - h(y)) ≤ ε`. -/
theorem pexider_gauge_eq_p4 {v : P₂} {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y))
    (y : C₁) :
    ucConeGauge v (f y - g 0 - h y) ≤ ε := by
  simpa using pexider_gauge_eq_p1 hε hpex 0 y

/-- **Equation `\eqref{p5}`:** Setting `y = 0` in `\eqref{p4}` gives
`q(f(0) - g(0) - h(0)) ≤ ε`. -/
theorem pexider_gauge_eq_p5 {v : P₂} {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y)) :
    ucConeGauge v (f 0 - g 0 - h 0) ≤ ε :=
  pexider_gauge_eq_p4 hε hpex 0

/-- **Four-`ε` second-difference gauge bound:** Combining `\eqref{p2}`, `\eqref{p3}`,
`\eqref{p4}`, and `\eqref{p5}` via the triangle inequality yields
`q(f(x + x) - (2 : ℝ) • f(x) + f(0)) ≤ 4 * ε`. -/
theorem pexider_gauge_four_eps {V₂ : Set P₂} (hV₂ : IsAbstractZeroNhds V₂)
    (hfull : ∀ a : P₂, IsLowerConeBounded V₂ a) {v : P₂} (hv : v ∈ V₂)
    {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y))
    (x : C₁) :
    ucConeGauge v (f (x + x) - (2 : ℝ) • f x + f 0) ≤ 4 * ε := by
  have hid : f (x + x) - (2 : ℝ) • f x + f 0 =
      ((f (x + x) - g x - h x) + (-(f x - g x - h 0))) +
      ((-(f x - g 0 - h x)) + (f 0 - g 0 - h 0)) := by
    rw [two_smul]
    abel
  rw [hid]
  have h12 : ucConeGauge v ((f (x + x) - g x - h x) + (-(f x - g x - h 0))) ≤
      ucConeGauge v (f (x + x) - g x - h x) + ucConeGauge v (-(f x - g x - h 0)) :=
    ucConeGauge_add_le hV₂ hfull hv _ _
  have h34 : ucConeGauge v ((-(f x - g 0 - h x)) + (f 0 - g 0 - h 0)) ≤
      ucConeGauge v (-(f x - g 0 - h x)) + ucConeGauge v (f 0 - g 0 - h 0) :=
    ucConeGauge_add_le hV₂ hfull hv _ _
  have hall : ucConeGauge v (((f (x + x) - g x - h x) + (-(f x - g x - h 0))) +
      ((-(f x - g 0 - h x)) + (f 0 - g 0 - h 0))) ≤
      ucConeGauge v ((f (x + x) - g x - h x) + (-(f x - g x - h 0))) +
      ucConeGauge v ((-(f x - g 0 - h x)) + (f 0 - g 0 - h 0)) :=
    ucConeGauge_add_le hV₂ hfull hv _ _
  rw [ucConeGauge_neg] at h12 h34
  have hp2 := pexider_gauge_eq_p2 hε hpex x
  have hp3 := pexider_gauge_eq_p3 hε hpex x
  have hp4 := pexider_gauge_eq_p4 hε hpex x
  have hp5 := pexider_gauge_eq_p5 hε hpex
  linarith

/-- **Dyadic telescoping estimate `\eqref{p}`:** For every `x : C₁` and `m ≤ n`,
`q(2^{-(n+1)} f(2^{n+1} x) - 2^{-m} f(2^m x) + ∑_{k=m}^n 2^{-(k+1)} f(0)) ≤ ∑_{k=m}^n 2ε / 2^k`. -/
theorem pexider_gauge_telescoping {V₂ : Set P₂} (hV₂ : IsAbstractZeroNhds V₂)
    (hfull : ∀ a : P₂, IsLowerConeBounded V₂ a) {v : P₂} (hv : v ∈ V₂)
    {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y))
    (x : C₁) {m n : ℕ} (hmn : m ≤ n) :
    ucConeGauge v
      (((2 : ℝ) ^ (n + 1))⁻¹ • f ((2 ^ (n + 1)) • x) -
       ((2 : ℝ) ^ m)⁻¹ • f ((2 ^ m) • x) +
       ∑ k ∈ Finset.Icc m n, ((2 : ℝ) ^ (k + 1))⁻¹ • f 0) ≤
    ∑ k ∈ Finset.Icc m n, (2 * ε) / (2 : ℝ) ^ k := by
  have hv0 : (0 : P₂) ≤ v := le_of_lt (hV₂.zero_lt v hv)
  have hstep : ∀ k : ℕ,
      ucConeGauge v
        (((2 : ℝ) ^ (k + 1))⁻¹ • f ((2 ^ (k + 1)) • x) -
         ((2 : ℝ) ^ k)⁻¹ • f ((2 ^ k) • x) +
         ((2 : ℝ) ^ (k + 1))⁻¹ • f 0) ≤
      (2 * ε) / (2 : ℝ) ^ k := by
    intro k
    have hpow : (2 ^ (k + 1)) • x = (2 ^ k) • x + (2 ^ k) • x := by
      rw [pow_succ, mul_comm _ 2, mul_smul, two_smul]
    have hscale :
        ((2 : ℝ) ^ (k + 1))⁻¹ • f ((2 ^ (k + 1)) • x) -
        ((2 : ℝ) ^ k)⁻¹ • f ((2 ^ k) • x) +
        ((2 : ℝ) ^ (k + 1))⁻¹ • f 0 =
        ((2 : ℝ) ^ (k + 1))⁻¹ •
          (f ((2 ^ k) • x + (2 ^ k) • x) - (2 : ℝ) • f ((2 ^ k) • x) + f 0) := by
      rw [hpow, smul_add, smul_sub]
      congr 1
      congr 1
      rw [← mul_smul, pow_succ']
      congr 1
      rw [mul_inv, mul_comm (2⁻¹), mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
    rw [hscale, ucConeGauge_smul hv0, abs_of_pos (by positivity)]
    have h4 := pexider_gauge_four_eps hV₂ hfull hv hε hpex ((2 ^ k) • x)
    calc ((2 : ℝ) ^ (k + 1))⁻¹ * ucConeGauge v _
        ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * (4 * ε) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (2 * ε) / (2 : ℝ) ^ k := by
          rw [pow_succ', mul_inv, div_eq_mul_inv]
          ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    simpa using hstep m
  | succ d ih =>
    have hle : m ≤ m + d := Nat.le_add_right m d
    have htop_eq : m + (d + 1) = (m + d) + 1 := (Nat.add_assoc m d 1).symm
    have hsplit_sum :
        ∑ k ∈ Finset.Icc m (m + (d + 1)), ((2 : ℝ) ^ (k + 1))⁻¹ • f 0 =
        (∑ k ∈ Finset.Icc m (m + d), ((2 : ℝ) ^ (k + 1))⁻¹ • f 0) +
        ((2 : ℝ) ^ (m + (d + 1) + 1))⁻¹ • f 0 := by
      rw [htop_eq, Finset.sum_Icc_succ_top (Nat.le_succ_of_le hle)]
    have hsplit_rhs :
        ∑ k ∈ Finset.Icc m (m + (d + 1)), (2 * ε) / (2 : ℝ) ^ k =
        (∑ k ∈ Finset.Icc m (m + d), (2 * ε) / (2 : ℝ) ^ k) +
        (2 * ε) / (2 : ℝ) ^ (m + (d + 1)) := by
      rw [htop_eq, Finset.sum_Icc_succ_top (Nat.le_succ_of_le hle)]
    have hid :
        ((2 : ℝ) ^ (m + (d + 1) + 1))⁻¹ • f ((2 ^ (m + (d + 1) + 1)) • x) -
        ((2 : ℝ) ^ m)⁻¹ • f ((2 ^ m) • x) +
        ∑ k ∈ Finset.Icc m (m + (d + 1)), ((2 : ℝ) ^ (k + 1))⁻¹ • f 0 =
        (((2 : ℝ) ^ (m + d + 1))⁻¹ • f ((2 ^ (m + d + 1)) • x) -
         ((2 : ℝ) ^ m)⁻¹ • f ((2 ^ m) • x) +
         ∑ k ∈ Finset.Icc m (m + d), ((2 : ℝ) ^ (k + 1))⁻¹ • f 0) +
        (((2 : ℝ) ^ (m + (d + 1) + 1))⁻¹ • f ((2 ^ (m + (d + 1) + 1)) • x) -
         ((2 : ℝ) ^ (m + (d + 1)))⁻¹ • f ((2 ^ (m + (d + 1))) • x) +
         ((2 : ℝ) ^ (m + (d + 1) + 1))⁻¹ • f 0) := by
      rw [hsplit_sum, htop_eq]
      abel
    rw [hid, hsplit_rhs]
    exact le_trans (ucConeGauge_add_le hV₂ hfull hv _ _) (add_le_add (ih hle) (hstep (m + (d + 1))))

end GaugeSteps

/-! ### 2. Main Vector-Space uc-Cone Theorem (Theorem 2.11) -/

section Theorem211

/-- Helper lemma: the shifted mapping `x ↦ UcConeSpace.ofTo V₂ v (f x - f 0)` is `4ε`-approximately
additive in the Banach space `UcConeSpace P₂ V₂ v`. -/
private theorem shifted_approx_add {C₁ : Type*} [AddCommMonoid C₁]
    {P₂ : Type*} [AddCommGroup P₂] [Preorder P₂] [Module ℝ P₂] [IsPreorderedCone P₂]
    {V₂ : Set P₂} {v : P₂} (huc : IsUcCone V₂ v)
    (hfull : ∀ a : P₂, IsLowerConeBounded V₂ a)
    {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y))
    (x y : C₁) :
    ‖UcConeSpace.ofTo V₂ v (f (x + y) - f 0) -
     UcConeSpace.ofTo V₂ v (f x - f 0) -
     UcConeSpace.ofTo V₂ v (f y - f 0)‖ ≤ 4 * ε := by
  rw [UcConeSpace.norm_def, UcConeSpace.toFun_sub, UcConeSpace.toFun_sub,
    UcConeSpace.toFun_ofTo, UcConeSpace.toFun_ofTo, UcConeSpace.toFun_ofTo]
  have hid : (f (x + y) - f 0) - (f x - f 0) - (f y - f 0) =
      ((f (x + y) - g x - h y) + (-(f x - g x - h 0))) +
      ((-(f y - g 0 - h y)) + (f 0 - g 0 - h 0)) := by
    abel
  rw [hid]
  have h12 := ucConeGauge_add_le huc.1 hfull huc.2.1
    (f (x + y) - g x - h y) (-(f x - g x - h 0))
  have h34 := ucConeGauge_add_le huc.1 hfull huc.2.1
    (-(f y - g 0 - h y)) (f 0 - g 0 - h 0)
  have hall := ucConeGauge_add_le huc.1 hfull huc.2.1
    ((f (x + y) - g x - h y) + (-(f x - g x - h 0)))
    ((-(f y - g 0 - h y)) + (f 0 - g 0 - h 0))
  rw [ucConeGauge_neg] at h12 h34
  have hp1 := pexider_gauge_eq_p1 hε hpex x y
  have hp3 := pexider_gauge_eq_p3 hε hpex x
  have hp4 := pexider_gauge_eq_p4 hε hpex y
  have hp5 := pexider_gauge_eq_p5 hε hpex
  linarith

/-- Sequential symmetric completeness of `(P₂, V₂)` makes
`(UcConeSpace P₂ V₂ v, NormedAddCommGroup.ofCore ...)` a `CompleteSpace`. -/
theorem ucConeSpace_completeSpace_ofCore
    {P₂ : Type*} [AddCommGroup P₂] [Preorder P₂] [Module ℝ P₂] [IsPreorderedCone P₂]
    {V₂ : Set P₂} {v : P₂} (huc : IsUcCone V₂ v) (hsep : IsSeparatedCone V₂ Set.univ)
    (hfull : ∀ a : P₂, IsLowerConeBounded V₂ a) (hcomp : IsSymmConeComplete V₂ Set.univ) :
    @CompleteSpace (UcConeSpace P₂ V₂ v)
      (NormedAddCommGroup.ofCore (UcConeSpace.normedSpaceCore huc hsep hfull)).toUniformSpace := by
  let _ : NormedAddCommGroup (UcConeSpace P₂ V₂ v) :=
    NormedAddCommGroup.ofCore (UcConeSpace.normedSpaceCore huc hsep hfull)
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hcone_cauchy : IsConeCauchyNet V₂ Filter.atTop (fun n ↦ (x n).toFun) := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := huc.exists_smul_eq hu
    rw [Metric.cauchySeq_iff] at hx
    obtain ⟨N, hN⟩ := hx (r : ℝ) (NNReal.coe_pos.2 hr)
    refine Filter.eventually_prod_iff.2 ⟨fun i ↦ N ≤ i, Filter.eventually_ge_atTop N,
      fun j ↦ N ≤ j, Filter.eventually_ge_atTop N, fun {i} hi {j} hj ↦ ?_⟩
    rw [NNReal.smul_def]
    have hnorm : ucConeGauge v ((x i).toFun - (x j).toFun) < (r : ℝ) := by
      have hd : dist (x j) (x i) = ‖x j - x i‖ := dist_eq_norm (x j) (x i)
      rw [UcConeSpace.norm_def, UcConeSpace.toFun_sub, ← neg_sub (x i).toFun (x j).toFun,
        ucConeGauge_neg] at hd
      exact lt_of_eq_of_lt hd.symm (hN j hj i hi)
    exact IsPreorderedCone.sub_mem_symmConeNhds_zero.2
      (mem_symmConeNhds_smul_of_ucConeGauge_lt huc.1 hfull huc.2.1 hnorm)
  obtain ⟨a, _, ha⟩ := hcomp (fun n ↦ (x n).toFun) (fun _ ↦ trivial) hcone_cauchy
  refine ⟨⟨a⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  let r : ℝ≥0 := ⟨ε / 2, le_of_lt (half_pos hε)⟩
  have hr : 0 < r := half_pos hε
  have hr_mem : r • v ∈ V₂ := huc.mem_of_pos hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ha (r • v) hr_mem)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmem := hN n hn
  rw [NNReal.smul_def] at hmem
  have hsub := IsPreorderedCone.sub_mem_symmConeNhds_zero.1 hmem
  have hgauge : ucConeGauge v ((x n).toFun - a) ≤ (r : ℝ) :=
    ucConeGauge_le_of_mem_symmConeNhds_smul hr hsub
  have hdist : dist (x n) ⟨a⟩ = ucConeGauge v ((x n).toFun - a) := by
    have hd : dist (x n) ⟨a⟩ = ‖x n - ⟨a⟩‖ := dist_eq_norm (x n) ⟨a⟩
    rw [hd, UcConeSpace.norm_def, UcConeSpace.toFun_sub]
  rw [hdist]
  exact lt_of_le_of_lt hgauge (half_lt_self hε)

/-- **Limit bound `\eqref{p9}`:** For the canonical Hyers limit `A : C₁ → P₂`,
`q(A(x) - f(x) + f(0)) ≤ 4ε` for all `x : C₁`. -/
theorem pexider_gauge_limit_bound {C₁ : Type*} [AddCommMonoid C₁]
    {P₂ : Type*} [AddCommGroup P₂] [Preorder P₂] [Module ℝ P₂] [IsPreorderedCone P₂]
    {V₂ : Set P₂} {v : P₂} (huc : IsUcCone V₂ v) (hsep : IsSeparatedCone V₂ Set.univ)
    (hfull : ∀ a : P₂, IsLowerConeBounded V₂ a) (hcomp : IsSymmConeComplete V₂ Set.univ)
    {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y))
    (x : C₁) :
    let _ : NormedAddCommGroup (UcConeSpace P₂ V₂ v) :=
      NormedAddCommGroup.ofCore (UcConeSpace.normedSpaceCore huc hsep hfull)
    let _ : NormedSpace ℝ (UcConeSpace P₂ V₂ v) :=
      NormedSpace.ofCore (UcConeSpace.normedSpaceCore huc hsep hfull)
    let _ : CompleteSpace (UcConeSpace P₂ V₂ v) :=
      ucConeSpace_completeSpace_ofCore huc hsep hfull hcomp
    ucConeGauge v
      ((NormedSpace.hyersLim (fun z : C₁ ↦ UcConeSpace.ofTo V₂ v (f z - f 0)) x).toFun -
       f x + f 0) ≤ 4 * ε := by
  let _ : NormedAddCommGroup (UcConeSpace P₂ V₂ v) :=
    NormedAddCommGroup.ofCore (UcConeSpace.normedSpaceCore huc hsep hfull)
  let _ : NormedSpace ℝ (UcConeSpace P₂ V₂ v) :=
    NormedSpace.ofCore (UcConeSpace.normedSpaceCore huc hsep hfull)
  let _ : CompleteSpace (UcConeSpace P₂ V₂ v) :=
    ucConeSpace_completeSpace_ofCore huc hsep hfull hcomp
  let F : C₁ → UcConeSpace P₂ V₂ v := fun z ↦ UcConeSpace.ofTo V₂ v (f z - f 0)
  have hF : ∀ x y : C₁, ‖F (x + y) - F x - F y‖ ≤ 4 * ε :=
    shifted_approx_add huc hfull hε hpex
  have hb := NormedSpace.norm_sub_hyersLim_le (E := UcConeSpace P₂ V₂ v) hF x
  rw [← norm_neg, neg_sub] at hb
  change ucConeGauge v ((NormedSpace.hyersLim F x - F x).toFun) ≤ 4 * ε at hb
  rw [UcConeSpace.toFun_sub, UcConeSpace.toFun_ofTo] at hb
  have hid : (NormedSpace.hyersLim F x).toFun - (f x - f 0) =
      (NormedSpace.hyersLim F x).toFun - f x + f 0 := by
    abel
  rwa [hid] at hb

/-- **Theorem 2.11:** Let `C₁` be a locally convex cone and `(P₂, V₂)` a separated,
full uc-cone that simultaneously forms a real vector space and is complete with respect to its
symmetric topology, with generating element `v ∈ V₂`. If `f, g, h : C₁ → P₂` satisfy
`f(x + y) ∈ (ε • v)(g(x) + h(y))(ε • v)` for all `x, y : C₁` and some `ε > 0`, then there exists
a unique additive mapping `A : C₁ → P₂` and positive constants `β, γ, δ > 0` such that for all
`x : C₁` and all `r > 1`:
- `A(x) ∈ ((4rε + β) • v)(f(x))((4rε + β) • v)`,
- `A(x) ∈ ((5rε + γ) • v)(g(x))((4rε + γ) • v)` (and hence also in
  `((5rε + γ) • v)(g(x))((5rε + γ) • v)`),
- `A(x) ∈ ((5rε + δ) • v)(h(x))((5rε + δ) • v)`. -/
theorem theorem_2_11 (C₁ : LocallyConvexCone)
    {P₂ : Type*} [AddCommGroup P₂] [Preorder P₂] [Module ℝ P₂] [IsPreorderedCone P₂]
    {V₂ : Set P₂} {v : P₂} (huc : IsUcCone V₂ v) (hsep : IsSeparatedCone V₂ Set.univ)
    (hfull : ∀ a : P₂, IsLowerConeBounded V₂ a) (hcomp : IsSymmConeComplete V₂ Set.univ)
    {ε : ℝ} (hε : 0 < ε) {f g h : C₁ → P₂}
    (hpex : ∀ x y : C₁, f (x + y) ∈ symmConeNhds (ε • v) (g x + h y)) :
    ∃! A : C₁ → P₂,
      (∀ x y : C₁, A (x + y) = A x + A y) ∧
      ∃ β γ δ : ℝ, 0 < β ∧ 0 < γ ∧ 0 < δ ∧
        ∀ (x : C₁) (r : ℝ), 1 < r →
          A x ∈ symmConeNhds ((4 * r * ε + β) • v) (f x) ∧
          A x ∈ upperConeNhds ((5 * r * ε + γ) • v) (g x) ∩
                lowerConeNhds (g x) ((4 * r * ε + γ) • v) ∧
          A x ∈ symmConeNhds ((5 * r * ε + γ) • v) (g x) ∧
          A x ∈ symmConeNhds ((5 * r * ε + δ) • v) (h x) := by
  let _ : NormedAddCommGroup (UcConeSpace P₂ V₂ v) :=
    NormedAddCommGroup.ofCore (UcConeSpace.normedSpaceCore huc hsep hfull)
  let _ : NormedSpace ℝ (UcConeSpace P₂ V₂ v) :=
    NormedSpace.ofCore (UcConeSpace.normedSpaceCore huc hsep hfull)
  let _ : CompleteSpace (UcConeSpace P₂ V₂ v) :=
    ucConeSpace_completeSpace_ofCore huc hsep hfull hcomp
  let F : C₁ → UcConeSpace P₂ V₂ v := fun z ↦ UcConeSpace.ofTo V₂ v (f z - f 0)
  have hF : ∀ x y : C₁, ‖F (x + y) - F x - F y‖ ≤ 4 * ε :=
    shifted_approx_add huc hfull hε hpex
  obtain ⟨A₀, hA₀_add, hA₀_bound, _⟩ :=
    NormedSpace.hyers_ulam_stability_add (E := UcConeSpace P₂ V₂ v) hF
  let A : C₁ → P₂ := fun x ↦ (A₀ x).toFun
  have hA_add : ∀ x y : C₁, A (x + y) = A x + A y := by
    intro x y
    simp only [A, hA₀_add x y, UcConeSpace.toFun_add]
  have hA_p9 : ∀ x : C₁, ucConeGauge v (A x - f x + f 0) ≤ 4 * ε := by
    intro x
    have hb := hA₀_bound x
    rw [← norm_neg, neg_sub] at hb
    change ucConeGauge v ((A₀ x - F x).toFun) ≤ 4 * ε at hb
    rw [UcConeSpace.toFun_sub, UcConeSpace.toFun_ofTo] at hb
    have hid : (A₀ x).toFun - (f x - f 0) = A x - f x + f 0 := by
      simp only [A]
      abel
    rwa [hid] at hb
  have hA_g5 : ∀ x : C₁, ucConeGauge v (A x - g x + f 0 - h 0) ≤ 5 * ε := by
    intro x
    have hid : A x - g x + f 0 - h 0 = (A x - f x + f 0) + (f x - g x - h 0) := by abel
    rw [hid]
    have htr := ucConeGauge_add_le huc.1 hfull huc.2.1 (A x - f x + f 0) (f x - g x - h 0)
    have hp9 := hA_p9 x
    have hp3 := pexider_gauge_eq_p3 hε hpex x
    linarith
  have hA_h5 : ∀ x : C₁, ucConeGauge v (A x - h x + f 0 - g 0) ≤ 5 * ε := by
    intro x
    have hid : A x - h x + f 0 - g 0 = (A x - f x + f 0) + (f x - g 0 - h x) := by abel
    rw [hid]
    have htr := ucConeGauge_add_le huc.1 hfull huc.2.1 (A x - f x + f 0) (f x - g 0 - h x)
    have hp9 := hA_p9 x
    have hp4 := pexider_gauge_eq_p4 hε hpex x
    linarith
  let β : ℝ := ucConeGauge v (-f 0) + 1
  let γ : ℝ := 5 * ε + ucConeGauge v (-f 0 + h 0) + 1
  let δ : ℝ := ucConeGauge v (-f 0 + g 0) + 1
  have hβ : 0 < β := by
    have := ucConeGauge_nonneg v (-f 0)
    linarith
  have hγ : 0 < γ := by
    have := ucConeGauge_nonneg v (-f 0 + h 0)
    linarith
  have hδ : 0 < δ := by
    have := ucConeGauge_nonneg v (-f 0 + g 0)
    linarith
  refine ⟨A, ⟨hA_add, β, γ, δ, hβ, hγ, hδ, fun x r hr ↦ ?_⟩, ?_⟩
  · have hAf_gauge : ucConeGauge v (A x - f x) < 4 * r * ε + β := by
      have hid : A x - f x = (A x - f x + f 0) + (-f 0) := by abel
      rw [hid]
      have htr := ucConeGauge_add_le huc.1 hfull huc.2.1 (A x - f x + f 0) (-f 0)
      have hp9 := hA_p9 x
      have h4r : 4 * ε < 4 * r * ε := by nlinarith
      linarith
    have hAf_mem : A x ∈ symmConeNhds ((4 * r * ε + β) • v) (f x) :=
      IsPreorderedCone.sub_mem_symmConeNhds_zero.2
        (mem_symmConeNhds_smul_of_ucConeGauge_lt huc.1 hfull huc.2.1 hAf_gauge)
    have hAg_gauge : ucConeGauge v (A x - g x) < 4 * r * ε + γ := by
      have hid : A x - g x = (A x - g x + f 0 - h 0) + (-f 0 + h 0) := by abel
      rw [hid]
      have htr := ucConeGauge_add_le huc.1 hfull huc.2.1 (A x - g x + f 0 - h 0) (-f 0 + h 0)
      have hg5 := hA_g5 x
      have h4r : 0 < 4 * r * ε := by positivity
      linarith
    have hAg_mem4 : A x ∈ symmConeNhds ((4 * r * ε + γ) • v) (g x) :=
      IsPreorderedCone.sub_mem_symmConeNhds_zero.2
        (mem_symmConeNhds_smul_of_ucConeGauge_lt huc.1 hfull huc.2.1 hAg_gauge)
    have hle_v : (4 * r * ε + γ) • v ≤ (5 * r * ε + γ) • v := by
      let d : ℝ≥0 := ⟨(5 * r * ε + γ) - (4 * r * ε + γ), by nlinarith⟩
      have hdiff : d • (0 : P₂) ≤ d • v :=
        IsPreorderedCone.smul_le_smul_of_nonneg d 0 v
          (le_of_lt (huc.1.zero_lt v huc.2.1))
      rw [smul_zero, NNReal.smul_def] at hdiff
      have h1 : (4 * r * ε + γ) • v + ((5 * r * ε + γ) - (4 * r * ε + γ)) • v =
          (5 * r * ε + γ) • v := by
        rw [← add_smul, add_sub_cancel]
      have h2 := IsPreorderedCone.add_le_add_right 0 _ ((4 * r * ε + γ) • v) hdiff
      rw [zero_add, add_comm ((d : ℝ) • v)] at h2
      exact le_trans h2 (le_of_eq h1)
    have hAg_mem5 : A x ∈ symmConeNhds ((5 * r * ε + γ) • v) (g x) :=
      symmConeNhds_mono hle_v (g x) hAg_mem4
    have hAg_asym : A x ∈ upperConeNhds ((5 * r * ε + γ) • v) (g x) ∩
        lowerConeNhds (g x) ((4 * r * ε + γ) • v) :=
      ⟨hAg_mem5.1, hAg_mem4.2⟩
    have hAh_gauge : ucConeGauge v (A x - h x) < 5 * r * ε + δ := by
      have hid : A x - h x = (A x - h x + f 0 - g 0) + (-f 0 + g 0) := by abel
      rw [hid]
      have htr := ucConeGauge_add_le huc.1 hfull huc.2.1 (A x - h x + f 0 - g 0) (-f 0 + g 0)
      have hh5 := hA_h5 x
      have h5r : 5 * ε < 5 * r * ε := by nlinarith
      linarith
    have hAh_mem : A x ∈ symmConeNhds ((5 * r * ε + δ) • v) (h x) :=
      IsPreorderedCone.sub_mem_symmConeNhds_zero.2
        (mem_symmConeNhds_smul_of_ucConeGauge_lt huc.1 hfull huc.2.1 hAh_gauge)
    exact ⟨hAf_mem, hAg_asym, hAg_mem5, hAh_mem⟩
  · rintro A' ⟨hA'_add, β', γ', δ', hβ', hγ', hδ', hA'_bound⟩
    ext x
    let B₀ : C₁ → UcConeSpace P₂ V₂ v := fun z ↦ UcConeSpace.ofTo V₂ v (A' z)
    have hB₀_add : ∀ y z : C₁, B₀ (y + z) = B₀ y + B₀ z := by
      intro y z
      apply UcConeSpace.ext
      simp [B₀, hA'_add y z, UcConeSpace.toFun_add, UcConeSpace.toFun_ofTo]
    have hsub_bdd : ∃ M : ℝ, ∀ z : C₁, ‖B₀ z - A₀ z‖ ≤ M := by
      refine ⟨(4 * 2 * ε + β') + (4 * 2 * ε + β), fun z ↦ ?_⟩
      have h1 := (hA'_bound z 2 one_lt_two).1
      have h1_gauge : ucConeGauge v (A' z - f z) ≤ 4 * 2 * ε + β' :=
        ucConeGauge_le_of_mem_symmConeNhds_smul (by positivity)
          (IsPreorderedCone.sub_mem_symmConeNhds_zero.1 h1)
      have h2_gauge : ucConeGauge v (f z - A z) ≤ 4 * 2 * ε + β := by
        have h2m : A z ∈ symmConeNhds ((4 * 2 * ε + β) • v) (f z) := by
          have hg : ucConeGauge v (A z - f z) < 4 * 2 * ε + β := by
            have hid : A z - f z = (A z - f z + f 0) + (-f 0) := by abel
            rw [hid]
            have htr := ucConeGauge_add_le huc.1 hfull huc.2.1 (A z - f z + f 0) (-f 0)
            have hp9 := hA_p9 z
            linarith
          exact IsPreorderedCone.sub_mem_symmConeNhds_zero.2
            (mem_symmConeNhds_smul_of_ucConeGauge_lt huc.1 hfull huc.2.1 hg)
        exact ucConeGauge_le_of_mem_symmConeNhds_smul (by positivity)
          (IsPreorderedCone.sub_mem_symmConeNhds_zero.1 (mem_symmConeNhds_comm.1 h2m))
      change ucConeGauge v ((B₀ z - A₀ z).toFun) ≤ _
      rw [UcConeSpace.toFun_sub, UcConeSpace.toFun_ofTo]
      have hid : A' z - A z = (A' z - f z) + (f z - A z) := by abel
      rw [hid]
      have htr := ucConeGauge_add_le huc.1 hfull huc.2.1 (A' z - f z) (f z - A z)
      linarith
    have hB₀_eq : B₀ = A₀ :=
      NormedSpace.eq_of_add_of_norm_sub_le hB₀_add hA₀_add hsub_bdd
    have heval := congrArg UcConeSpace.toFun (congrFun hB₀_eq x)
    simpa [B₀, UcConeSpace.toFun_ofTo, A] using heval

end Theorem211

/-! ### 3. Joint-Satisfiability Witnesses on Intended Domains -/

section NonVacuity

/-- Underlying element in `ExtendedRealCone` of a term of the full subcone. -/
def toExtendedReal
    (x : FullLocallyConvexCone.extendedReal.toLocallyConvexCone) : ExtendedRealCone :=
  x.val

/-- Underlying element in `ℝ` of a term of the full subcone. -/
def toRealVal
    (x : FullLocallyConvexCone.real.toLocallyConvexCone) : ℝ :=
  x.val

/-- **Intended-domain witness for Theorem 2.6:** On the separated, symmetrically complete full
locally convex cone `FullLocallyConvexCone.extendedReal` (`ℝ ∪ {+∞}`) with
`v = ExtendedRealCone.some 1`, the non-additive maps `f(x) = x + 1/2`, `g(x) = x`, `h(x) = x`
jointly satisfy all hypotheses of Theorem 2.6, with unique additive approximation `A = id`. -/
theorem intended_domain_witness_theorem_2_6 :
    let C₂ := FullLocallyConvexCone.extendedReal
    let C₁ := C₂.toLocallyConvexCone
    let v : ExtendedRealCone := ExtendedRealCone.some 1
    let f : C₁ → ExtendedRealCone := fun x ↦ toExtendedReal x + ExtendedRealCone.some (1 / 2)
    let g : C₁ → ExtendedRealCone := fun x ↦ toExtendedReal x
    let h : C₁ → ExtendedRealCone := fun x ↦ toExtendedReal x
    IsSeparatedFullCone C₂ ∧
    IsSymmConeComplete C₂.zeroNhds Set.univ ∧
    v ∈ C₂.zeroNhds ∧
    IsConeBounded C₂.zeroNhds v ∧
    (∀ x y : C₁, f (x + y) ∈ symmConeNhds v (g x + h y)) ∧
    IsConeBounded C₂.zeroNhds (f 0) ∧
    (∃! A : C₁ → ExtendedRealCone,
      (∀ x y : C₁, A (x + y) = A x + A y) ∧
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x : C₁,
        A x ∈ symmConeNhds (δ • v) (f x) ∧
        A x ∈ symmConeNhds ((1 + δ) • v) (g x + h 0) ∧
        A x ∈ symmConeNhds ((1 + δ) • v) (h x + g 0)) := by
  dsimp only
  have hv_mem : ExtendedRealCone.some 1 ∈ FullLocallyConvexCone.extendedReal.zeroNhds :=
    ⟨1, zero_lt_one, rfl⟩
  have hv_bdd : IsConeBounded FullLocallyConvexCone.extendedReal.zeroNhds
      (ExtendedRealCone.some 1) :=
    IsUcCone.extendedReal.isConeBounded_generator
  have hpex : ∀ x y : FullLocallyConvexCone.extendedReal.toLocallyConvexCone,
      toExtendedReal (x + y) + ExtendedRealCone.some (1 / 2) ∈
      symmConeNhds (ExtendedRealCone.some 1) (toExtendedReal x + toExtendedReal y) := by
    intro x y
    have hadd : toExtendedReal (x + y) = toExtendedReal x + toExtendedReal y := rfl
    rw [hadd, mem_symmConeNhds_iff]
    constructor
    · exact IsPreorderedCone.add_le_add (le_refl (toExtendedReal x + toExtendedReal y))
        (ExtendedRealCone.some_le_some_iff.2 (by norm_num))
    · have h0 : ExtendedRealCone.some 0 ≤
          ExtendedRealCone.some (1 / 2) + ExtendedRealCone.some 1 := by
        rw [ExtendedRealCone.some_add_some, ExtendedRealCone.some_le_some_iff]
        norm_num
      have h1 := IsPreorderedCone.add_le_add
        (le_refl (toExtendedReal x + toExtendedReal y)) h0
      rwa [← ExtendedRealCone.zero_eq_some, add_zero, ← add_assoc] at h1
  have hf0_bdd : IsConeBounded FullLocallyConvexCone.extendedReal.zeroNhds
      (toExtendedReal 0 + ExtendedRealCone.some (1 / 2)) := by
    have h0 : toExtendedReal 0 = 0 := rfl
    rw [h0, zero_add]
    have hsmul : ExtendedRealCone.some (1 / 2) =
        (1 / 2 : ℝ≥0) • ExtendedRealCone.some 1 := by
      rw [ExtendedRealCone.smul_some_of_pos (by norm_num : (0 : ℝ≥0) < 1 / 2) 1]
      congr 1
      norm_num
    rw [hsmul]
    exact hv_bdd.smul FullLocallyConvexCone.extendedReal.isAbstractZeroNhds (1 / 2 : ℝ≥0)
  refine ⟨isSeparatedFullCone_extendedReal, isSymmConeComplete_extendedReal, hv_mem, hv_bdd,
    hpex, hf0_bdd, theorem_2_6 FullLocallyConvexCone.extendedReal.toLocallyConvexCone
      FullLocallyConvexCone.extendedReal
      isSeparatedFullCone_extendedReal isSymmConeComplete_extendedReal
      hv_mem hv_bdd hpex hf0_bdd⟩

/-- **Intended-domain witness for Theorem 2.11:** On the ordered real Banach space `ℝ` viewed as a
separated, complete, full uc-cone with `V₂ = {r : ℝ | 0 < r}` and `v = 1`, the non-additive maps
`f(x) = x + 1/2`, `g(x) = x`, `h(x) = x` jointly satisfy all hypotheses of Theorem 2.11. -/
theorem intended_domain_witness_theorem_2_11 :
    let C₁ := FullLocallyConvexCone.real.toLocallyConvexCone
    let V₂ : Set ℝ := {r : ℝ | 0 < r}
    let v : ℝ := 1
    let f : C₁ → ℝ := fun x ↦ toRealVal x + 1 / 2
    let g : C₁ → ℝ := fun x ↦ toRealVal x
    let h : C₁ → ℝ := fun x ↦ toRealVal x
    IsUcCone V₂ v ∧
    IsSeparatedCone V₂ Set.univ ∧
    (∀ a : ℝ, IsLowerConeBounded V₂ a) ∧
    IsSymmConeComplete V₂ Set.univ ∧
    (∀ x y : C₁, f (x + y) ∈ symmConeNhds ((1 : ℝ) • v) (g x + h y)) ∧
    (∃! A : C₁ → ℝ,
      (∀ x y : C₁, A (x + y) = A x + A y) ∧
      ∃ β γ δ : ℝ, 0 < β ∧ 0 < γ ∧ 0 < δ ∧
        ∀ (x : C₁) (r : ℝ), 1 < r →
          A x ∈ symmConeNhds ((4 * r * 1 + β) • v) (f x) ∧
          A x ∈ upperConeNhds ((5 * r * 1 + γ) • v) (g x) ∩
                lowerConeNhds (g x) ((4 * r * 1 + γ) • v) ∧
          A x ∈ symmConeNhds ((5 * r * 1 + γ) • v) (g x) ∧
          A x ∈ symmConeNhds ((5 * r * 1 + δ) • v) (h x)) := by
  dsimp only
  have hsep : IsSeparatedCone ({r : ℝ | 0 < r} : Set ℝ) Set.univ :=
    isSeparatedFullCone_iff.1 isSeparatedFullCone_real
  have hfull : ∀ a : ℝ, IsLowerConeBounded ({r : ℝ | 0 < r} : Set ℝ) a :=
    FullLocallyConvexCone.real.lower_bounded
  have hpex : ∀ x y : FullLocallyConvexCone.real.toLocallyConvexCone,
      toRealVal (x + y) + 1 / 2 ∈
      symmConeNhds ((1 : ℝ) • 1) (toRealVal x + toRealVal y) := by
    intro x y
    have hadd : toRealVal (x + y) = toRealVal x + toRealVal y := rfl
    rw [hadd, mem_symmConeNhds_iff, one_smul]
    constructor <;> linarith
  refine ⟨IsUcCone.real, hsep, hfull, isSymmConeComplete_real, hpex,
    theorem_2_11 FullLocallyConvexCone.real.toLocallyConvexCone
      IsUcCone.real hsep hfull isSymmConeComplete_real zero_lt_one hpex⟩

end NonVacuity

/-! ### 4. Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Counterexample to the converse of Lemma 2.3:** In the separated,
symmetrically complete full locally convex cone `FullLocallyConvexCone.extendedReal`, taking
`lam : ℕ → ℝ≥0 := fun _ ↦ 0` and `a := ExtendedRealCone.top`, we have `lam n • a → 0`
symmetrically along `atTop`, yet `a` is not bounded (`¬ IsConeBounded _ a`). -/
theorem erratum_lemma_2_3_converse_counterexample :
    let C := FullLocallyConvexCone.extendedReal
    let lam : ℕ → ℝ≥0 := fun _ ↦ 0
    let a : ExtendedRealCone := ExtendedRealCone.top
    IsSeparatedFullCone C ∧
    IsSymmConeComplete C.zeroNhds Set.univ ∧
    ConeTendsto C.zeroNhds atTop (fun n ↦ lam n • a) 0 ∧
    ¬ IsConeBounded C.zeroNhds a := by
  dsimp only
  refine ⟨isSeparatedFullCone_extendedReal, isSymmConeComplete_extendedReal, ?_, ?_⟩
  · intro u hu
    refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [ExtendedRealCone.zero_smul_eq]
    exact self_mem_symmConeNhds
      (le_of_lt (FullLocallyConvexCone.extendedReal.isAbstractZeroNhds.zero_lt u hu)) 0
  · intro hbdd
    obtain ⟨lam, _, hle⟩ := hbdd.2 (ExtendedRealCone.some 1) ⟨1, zero_lt_one, rfl⟩
    change ExtendedRealCone.top ≤ lam • ExtendedRealCone.some 1 at hle
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ lam) with rfl | hlam
    · rw [ExtendedRealCone.zero_smul_eq, ExtendedRealCone.zero_eq_some] at hle
      exact ExtendedRealCone.not_top_le_some 0 hle
    · rw [ExtendedRealCone.smul_some_of_pos hlam 1] at hle
      exact ExtendedRealCone.not_top_le_some ((lam : ℝ) * 1) hle

/-- **Counterexample to Theorem 2.4 and Corollary 2.8 without boundedness of `f(0)`:** On
`C₁ = C₂ = FullLocallyConvexCone.extendedReal` (which is separated and symmetrically complete) with
`v = ExtendedRealCone.some 1`, the constant function `f(x) = ExtendedRealCone.top` satisfies
`f(α • x + y) ∈ v(α • f(x) + f(y))v` for all `α > 0`, yet there exists no `ℝ≥0`-linear operator
`L : C₁ →ₗ[ℝ≥0] ExtendedRealCone` and `γ : ℝ≥0` with `L(x) ∈ (γ • v)(f(x))(γ • v)` for all `x`. -/
theorem erratum_theorem_2_4_and_cor_2_8_counterexample :
    let C₂ := FullLocallyConvexCone.extendedReal
    let C₁ := C₂.toLocallyConvexCone
    let v : ExtendedRealCone := ExtendedRealCone.some 1
    let f : C₁ → ExtendedRealCone := fun _ ↦ ExtendedRealCone.top
    IsSeparatedFullCone C₂ ∧
    IsSymmConeComplete C₂.zeroNhds Set.univ ∧
    v ∈ C₂.zeroNhds ∧
    IsConeBounded C₂.zeroNhds v ∧
    (∀ (α : ℝ≥0) (x y : C₁), 0 < α →
      f (α • x + y) ∈ symmConeNhds v (α • f x + f y)) ∧
    ¬ ∃ (L : C₁ →ₗ[ℝ≥0] ExtendedRealCone) (γ : ℝ≥0),
      ∀ x : C₁, L x ∈ symmConeNhds (γ • v) (f x) := by
  dsimp only
  have hv_mem : ExtendedRealCone.some 1 ∈ FullLocallyConvexCone.extendedReal.zeroNhds :=
    ⟨1, zero_lt_one, rfl⟩
  have hv_bdd : IsConeBounded FullLocallyConvexCone.extendedReal.zeroNhds
      (ExtendedRealCone.some 1) :=
    IsUcCone.extendedReal.isConeBounded_generator
  refine ⟨isSeparatedFullCone_extendedReal, isSymmConeComplete_extendedReal, hv_mem, hv_bdd,
    ?_, ?_⟩
  · intro α _ _ hα
    rw [ExtendedRealCone.smul_top_of_pos hα, ExtendedRealCone.top_add]
    exact self_mem_symmConeNhds
      (le_of_lt (FullLocallyConvexCone.extendedReal.isAbstractZeroNhds.zero_lt _ hv_mem)) _
  · rintro ⟨L, γ, hL⟩
    have h0 : ExtendedRealCone.top ≤ L 0 + γ • ExtendedRealCone.some 1 := (hL 0).2
    rw [map_zero] at h0
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ γ) with rfl | hγ
    · rw [ExtendedRealCone.zero_smul_eq, add_zero, ExtendedRealCone.zero_eq_some] at h0
      exact ExtendedRealCone.not_top_le_some 0 h0
    · rw [ExtendedRealCone.smul_some_of_pos hγ 1, zero_add] at h0
      exact ExtendedRealCone.not_top_le_some ((γ : ℝ) * 1) h0

end ErrataCounterexamples

end

end Papers.arxiv_2504_07546
