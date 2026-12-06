module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan-Cristian Anghelina, Radu Miculescu,
   Alexandru Mihail, "The canonical projection associated with a mixed possibly infinite
   iterated function system", arXiv:2505.10688, https://arxiv.org/abs/2505.10688. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10688.CanonicalProjection
public import Papers.arxiv_2505_10688.PointwiseLimits
public import Papers.arxiv_2505_10688.MixedSystem
public import Papers.arxiv_2505_10688.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Topology.FixedPoint.Ostrowski

/-!
# Planar Sierpiński Mixed IIFS Examples

This module formalizes Section 5 (`Code_space_of_mIIFS.tex`, lines 1570–1692) of Bogdan-Cristian
Anghelina, Radu Miculescu, and Alexandru Mihail, *"The canonical projection associated with a
mixed possibly infinite iterated function system"* (`arXiv:2505.10688`), instantiating the general
theory on the explicit planar Sierpiński mixed iterated function system over
$(\mathbb{R}^2, \|\cdot\|_2)$ (`EuclideanSpace ℝ (Fin 2)`):

1. **Planar mixed system `sierpinskiMixed`**: the three affine contractions forming the equilateral
   Sierpiński gasket together with the vertical contraction $(x, y) \mapsto (x, y / 5)$. We prove
   exact Euclidean distance bounds, first-coordinate invariance along right point orbits
   (`closure_orbitJ_fst_eq`), `IsMIIFSWith (1 / 2 : ℝ≥0) sierpinskiMixed`,
   `IsMIIFS sierpinskiMixed`, and failure of global hyperbolicity
   (`not_isHyperbolicIFS_sierpinskiMixed`).
2. **Forward-invariant ball, attractor density, and distinct pointwise attractors**: the closed ball
   `closedBallTwo` of radius `2` centered at `0` satisfies `fractalOp ... closedBallTwo ≤
   closedBallTwo`, instantiating Theorem 3.12 (`sierpinski_thm_3_12`), Theorem 4.4
   (`sierpinski_thm_4_4`), Proposition 4.2 (`sierpinski_prop_4_2`), and Proposition 4.3
   (`sierpinski_prop_4_3`), together with distinct pointwise attractors at `(0, 0)` and `(5, 0)`
   (`pointAttractor_sierpinskiMixed_ne`).
3. **Asymptotic and symbolic phenomena (Parts A–C)**:
   - **Part A**: seed independence of $a_\alpha$ on $\Sigma_1(I, J)$ across `(0, 0)`, `(1, 1)`, and
     `(20, 20)` (`section_5A_limit_independent`).
   - **Part B**: exact evaluation of $\mathcal{A}_\omega(x, y) = (x, 0)$ for the constant right
     code $\omega = 444\dots$ (`hybridLimitMap_omegaSigma0`) and seed dependence between `(0, 0)`
     and `(1, 1)` (`section_5B_depends_on_seed`).
   - **Part C**: nested closed-cell instantiations of Proposition 3.9(a) and 3.9(b) on
     `closedBallTwo` for $\alpha = 1434121212\dots \in \Sigma_1(I, J)$ (`alpha5C`,
     `section_5C_alpha5C`) and $\beta = 412\omega \in \Sigma_0(I, J)$ (`beta5C`,
     `section_5C_beta5C`), including the exact horizontal-segment image of $a_\beta$
     (`image_limitMap_beta5C_closedBallTwo`).

## Main declarations

- `Papers.arxiv_2505_10688.R2`, `Papers.arxiv_2505_10688.mkR2`,
  `Papers.arxiv_2505_10688.dist_sq_R2`, `Papers.arxiv_2505_10688.dist_R2`,
  `Papers.arxiv_2505_10688.norm_sq_R2`, `Papers.arxiv_2505_10688.norm_R2`
- `Papers.arxiv_2505_10688.sierpinskiMixed`,
  `Papers.arxiv_2505_10688.dist_sierpinskiMixed_inl`,
  `Papers.arxiv_2505_10688.lipschitzWith_sierpinskiMixed_inl`,
  `Papers.arxiv_2505_10688.lipschitzWith_sierpinskiMixed_one`,
  `Papers.arxiv_2505_10688.closure_orbitJ_fst_eq`,
  `Papers.arxiv_2505_10688.lipschitzOnWith_sierpinskiMixed_inr`,
  `Papers.arxiv_2505_10688.isMIIFSWith_sierpinskiMixed`,
  `Papers.arxiv_2505_10688.isMIIFS_sierpinskiMixed`,
  `Papers.arxiv_2505_10688.not_isHyperbolicIFS_sierpinskiMixed`
- `Papers.arxiv_2505_10688.closedBallTwo`,
  `Papers.arxiv_2505_10688.fractalOp_closedBallTwo_le`,
  `Papers.arxiv_2505_10688.sierpinski_thm_3_12`,
  `Papers.arxiv_2505_10688.sierpinski_thm_4_4`,
  `Papers.arxiv_2505_10688.sierpinski_prop_4_2`,
  `Papers.arxiv_2505_10688.sierpinski_prop_4_3`,
  `Papers.arxiv_2505_10688.pointAttractor_sierpinskiMixed_ne`
- `Papers.arxiv_2505_10688.section_5A_limit_independent`,
  `Papers.arxiv_2505_10688.omegaCode`, `Papers.arxiv_2505_10688.omegaSigma0`,
  `Papers.arxiv_2505_10688.wordMap_codePrefix_liftJCode_omegaCode`,
  `Papers.arxiv_2505_10688.hybridLimitMap_omegaSigma0`,
  `Papers.arxiv_2505_10688.section_5B_depends_on_seed`,
  `Papers.arxiv_2505_10688.alpha5C`, `Papers.arxiv_2505_10688.alpha5C_mem_Sigma1`,
  `Papers.arxiv_2505_10688.range_limitMap_alpha5C`,
  `Papers.arxiv_2505_10688.iterate_fractalOp_singleton_zero_fst_le`,
  `Papers.arxiv_2505_10688.mkR2_one_sub_pow_mem_iterate`,
  `Papers.arxiv_2505_10688.not_fractalOp_iterate_le`,
  `Papers.arxiv_2505_10688.not_fractalOp_iterate_20_le`,
  `Papers.arxiv_2505_10688.section_5C_alpha5C`,
  `Papers.arxiv_2505_10688.beta5C`, `Papers.arxiv_2505_10688.beta5C_notMem_Sigma1`,
  `Papers.arxiv_2505_10688.lastILen_beta5C`,
  `Papers.arxiv_2505_10688.codeDrop_beta5C_three`,
  `Papers.arxiv_2505_10688.section_5C_beta5C`,
  `Papers.arxiv_2505_10688.image_limitMap_beta5C_closedBallTwo`

## Source correspondence

- Planar Sierpiński mIIFS (`Code_space_of_mIIFS.tex`, lines 1574–1590): `R2`, `mkR2`,
  `sierpinskiMixed`, `isMIIFSWith_sierpinskiMixed`, `isMIIFS_sierpinskiMixed`,
  `not_isHyperbolicIFS_sierpinskiMixed`.
- Part A (lines 1594–1614): `section_5A_limit_independent`.
- Part B (lines 1616–1627): `omegaCode`, `omegaSigma0`, `hybridLimitMap_omegaSigma0`,
  `section_5B_depends_on_seed`.
- Part C (lines 1631–1676): `closedBallTwo`, `fractalOp_closedBallTwo_le`,
  `not_fractalOp_iterate_le`, `not_fractalOp_iterate_20_le`, `alpha5C`, `section_5C_alpha5C`,
  `beta5C`, `section_5C_beta5C`, `image_limitMap_beta5C_closedBallTwo`.
- Part D (lines 1677–1692): `sierpinski_thm_3_12`, `sierpinski_thm_4_4`, `sierpinski_prop_4_2`,
  `sierpinski_prop_4_3`.

## Formalization Notes

Section 5C (`Code_space_of_mIIFS.tex`, lines 1631–1676) takes
$B = F_{\mathcal{S}}^{[20]}(\{(0, 0)\})$ when illustrating Proposition 3.9(a)–(b) (cited as
"Theorem 3.9, a)" and "Theorem 3.9, b)" in the source). However,
$F_{\mathcal{S}}^{[n]}(\{(0, 0)\})$ is not forward-invariant under $F_{\mathcal{S}}$ for any
$n \in \mathbb{N}$ (`not_fractalOp_iterate_le`, and `not_fractalOp_iterate_20_le` for
$n = 20$), because every $(x, y) \in F_{\mathcal{S}}^{[n]}(\{(0, 0)\})$ satisfies $x \le 1 - 2^{-n}$
(`iterate_fractalOp_singleton_zero_fst_le`) while $(1 - 2^{-(n+1)}, 0) = f_2^{n+1}(0, 0) \in
F_{\mathcal{S}}(F_{\mathcal{S}}^{[n]}(\{(0, 0)\}))$ (`mkR2_one_sub_pow_mem_iterate`). Consequently,
Proposition 3.9(a)–(b) is instantiated here on the genuinely forward-invariant closed ball
`closedBallTwo` (`fractalOp_closedBallTwo_le`, `section_5C_alpha5C`, `section_5C_beta5C`).
-/

public section

namespace Papers.arxiv_2505_10688

open Set Filter
open scoped NNReal Topology

/-! ### 1. Euclidean Plane and the Planar Sierpiński Mixed System -/

section PlanarSystem

/-- The planar Euclidean metric space $(\mathbb{R}^2, \|\cdot\|_2)$. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a vector in `R2` from Cartesian coordinates `(x, y)`. -/
@[expose] def mkR2 (x y : ℝ) : R2 := !₂[x, y]

@[simp, grind =]
lemma mkR2_zero (x y : ℝ) : mkR2 x y 0 = x := rfl

@[simp, grind =]
lemma mkR2_one (x y : ℝ) : mkR2 x y 1 = y := rfl

@[simp, grind =]
lemma mkR2_eta (p : R2) : mkR2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
lemma mkR2_inj {x₁ y₁ x₂ y₂ : ℝ} : mkR2 x₁ y₁ = mkR2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨congrArg (· 0) h, congrArg (· 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

/-- Squared Euclidean distance formula on `R2`. -/
theorem dist_sq_R2 (p q : R2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Explicit Euclidean distance formula on `R2`. -/
theorem dist_R2 (p q : R2) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_R2]

/-- Squared Euclidean norm formula on `R2`. -/
theorem norm_sq_R2 (p : R2) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Explicit Euclidean norm formula on `R2`. -/
theorem norm_R2 (p : R2) : ‖p‖ = Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg p), norm_sq_R2]

/-- The planar Sierpiński-type mixed iterated function system over `Fin 3 ⊕ Unit` on `R2`,
combining the three contracting similarities of the equilateral Sierpiński gasket with the
vertical contraction `(x, y) ↦ (x, y / 5)`. -/
@[expose] noncomputable def sierpinskiMixed : Fin 3 ⊕ Unit → R2 → R2
  | .inl 0, p => mkR2 (p 0 / 2) (p 1 / 2)
  | .inl 1, p => mkR2 ((p 0 + 1) / 2) (p 1 / 2)
  | .inl 2, p => mkR2 ((2 * p 0 + 1) / 4) ((2 * p 1 + Real.sqrt 3) / 4)
  | .inr (), p => mkR2 (p 0) (p 1 / 5)

@[simp, grind =]
lemma sierpinskiMixed_inl_zero (p : R2) :
    sierpinskiMixed (.inl 0) p = mkR2 (p 0 / 2) (p 1 / 2) := rfl

@[simp, grind =]
lemma sierpinskiMixed_inl_one (p : R2) :
    sierpinskiMixed (.inl 1) p = mkR2 ((p 0 + 1) / 2) (p 1 / 2) := rfl

@[simp, grind =]
lemma sierpinskiMixed_inl_two (p : R2) :
    sierpinskiMixed (.inl 2) p = mkR2 ((2 * p 0 + 1) / 4) ((2 * p 1 + Real.sqrt 3) / 4) := rfl

@[simp, grind =]
lemma sierpinskiMixed_inr (p : R2) :
    sierpinskiMixed (.inr ()) p = mkR2 (p 0) (p 1 / 5) := rfl

/-- Each left branch `sierpinskiMixed (.inl i)` scales all Euclidean distances by `1 / 2`. -/
theorem dist_sierpinskiMixed_inl (i : Fin 3) (p q : R2) :
    dist (sierpinskiMixed (.inl i) p) (sierpinskiMixed (.inl i) q) = (1 / 2 : ℝ) * dist p q := by
  have hsq : dist (sierpinskiMixed (.inl i) p) (sierpinskiMixed (.inl i) q) ^ 2 =
      ((1 / 2 : ℝ) * dist p q) ^ 2 := by
    rw [dist_sq_R2, mul_pow, dist_sq_R2]
    fin_cases i <;>
      simp only [sierpinskiMixed, mkR2_zero, mkR2_one] <;> ring
  have hpos : 0 ≤ (1 / 2 : ℝ) * dist p q := mul_nonneg (by norm_num) dist_nonneg
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq hpos]

/-- Each left branch `sierpinskiMixed (.inl i)` is `(1 / 2)`-Lipschitz on `R2`. -/
theorem lipschitzWith_sierpinskiMixed_inl (i : Fin 3) :
    LipschitzWith (1 / 2 : ℝ≥0) (sierpinskiMixed (.inl i)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_sierpinskiMixed_inl]

/-- Every branch `sierpinskiMixed k` is nonexpansive (`LipschitzWith 1`) on `R2`. -/
theorem lipschitzWith_sierpinskiMixed_one (k : Fin 3 ⊕ Unit) :
    LipschitzWith 1 (sierpinskiMixed k) := by
  cases k with
  | inl i => exact (lipschitzWith_sierpinskiMixed_inl i).weaken (by norm_num)
  | inr u =>
    cases u
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_one, one_mul]
    have hsq : dist (sierpinskiMixed (.inr ()) p) (sierpinskiMixed (.inr ()) q) ^ 2 ≤
        dist p q ^ 2 := by
      rw [dist_sq_R2, dist_sq_R2]
      simp only [sierpinskiMixed_inr, mkR2_zero, mkR2_one]
      have hsub : (p 1 / 5 - q 1 / 5) ^ 2 ≤ (p 1 - q 1) ^ 2 := by
        nlinarith [sq_nonneg (p 1 - q 1)]
      linarith
    exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2

/-- First-coordinate invariance along the closure of every right point orbit of
`sierpinskiMixed`. -/
theorem closure_orbitJ_fst_eq (p : R2) :
    ∀ q ∈ closure (Dynamics.ifsPointOrbit (sierpinskiMixed ∘ Sum.inr) p), q 0 = p 0 := by
  have hword : ∀ (w : FiniteWord Unit) (y : R2),
      (wordMap (sierpinskiMixed ∘ Sum.inr) w y) 0 = y 0 := fun w y ↦ by
    induction w with
    | nil => simp [Dynamics.wordMap_nil]
    | cons u rest ih =>
      cases u
      change (Dynamics.wordMap (sierpinskiMixed ∘ Sum.inr) (() :: rest) y) 0 = y 0
      rw [Dynamics.wordMap_cons, Function.comp_apply, Function.comp_apply, sierpinskiMixed_inr,
        mkR2_zero, ih]
  have hcl : IsClosed {q : R2 | q 0 = p 0} :=
    isClosed_eq (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous continuous_const
  refine closure_minimal (fun q hq ↦ ?_) hcl
  rw [Dynamics.ifsPointOrbit_eq, Dynamics.mem_ifsOrbit_iff] at hq
  rcases hq with ⟨n, hqn⟩
  refine closure_minimal (iUnion₂_subset fun w _ ↦ ?_) hcl hqn
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_singleton_iff.mp hy]
  exact hword w p

/-- On the closure of every right point orbit, the vertical contraction `sierpinskiMixed (.inr ())`
is `(1 / 5)`-Lipschitz. -/
theorem lipschitzOnWith_sierpinskiMixed_inr (p : R2) :
    LipschitzOnWith (1 / 5 : ℝ≥0) (sierpinskiMixed (.inr ()))
      (closure (Dynamics.ifsPointOrbit (sierpinskiMixed ∘ Sum.inr) p)) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have ha0 : a 0 = p 0 := closure_orbitJ_fst_eq p a ha
  have hb0 : b 0 = p 0 := closure_orbitJ_fst_eq p b hb
  have hsq : dist (sierpinskiMixed (.inr ()) a) (sierpinskiMixed (.inr ()) b) ^ 2 =
      (((1 / 5 : ℝ≥0) : ℝ) * dist a b) ^ 2 := by
    rw [dist_sq_R2, mul_pow, dist_sq_R2, sierpinskiMixed_inr, sierpinskiMixed_inr]
    simp only [mkR2_zero, mkR2_one, ha0, hb0, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hpos : 0 ≤ ((1 / 5 : ℝ≥0) : ℝ) * dist a b := mul_nonneg (by norm_num) dist_nonneg
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq hpos]

/-- `sierpinskiMixed` is a mixed iterated function system with contraction factor `1 / 2`. -/
theorem isMIIFSWith_sierpinskiMixed : IsMIIFSWith (1 / 2 : ℝ≥0) sierpinskiMixed := by
  refine isMIIFSWith_iff.mpr ⟨?_, by norm_num, lipschitzWith_sierpinskiMixed_one,
    lipschitzWith_sierpinskiMixed_inl, fun p u ↦ ?_⟩
  · exact isIIFS_iff.mpr ⟨fun k ↦ (lipschitzWith_sierpinskiMixed_one k).continuous,
      fun B hB ↦ Bornology.isBounded_iUnion.mpr fun k ↦
        (lipschitzWith_sierpinskiMixed_one k).isBounded_image hB⟩
  · cases u
    rw [orbitPoint_def]
    exact (lipschitzOnWith_sierpinskiMixed_inr p).weaken (NNReal.coe_le_coe.mp (by norm_num))

/-- `sierpinskiMixed` is a mixed iterated function system. -/
theorem isMIIFS_sierpinskiMixed : IsMIIFS sierpinskiMixed :=
  isMIIFSWith_sierpinskiMixed.isMIIFS

/-- `sierpinskiMixed` is not a globally hyperbolic IFS, because `sierpinskiMixed (.inr ())`
fixes the entire horizontal axis pointwise. -/
theorem not_isHyperbolicIFS_sierpinskiMixed : ¬ Dynamics.IsHyperbolicIFS sierpinskiMixed := by
  rintro ⟨r, hr, hLip⟩
  have hle := (hLip (.inr ())).dist_le_mul (mkR2 0 0) (mkR2 1 0)
  have hd : dist (sierpinskiMixed (.inr ()) (mkR2 0 0))
      (sierpinskiMixed (.inr ()) (mkR2 1 0)) = 1 := by
    rw [dist_R2, sierpinskiMixed_inr, sierpinskiMixed_inr]
    norm_num
  have hd0 : dist (mkR2 0 0) (mkR2 1 0) = 1 := by
    rw [dist_R2]
    norm_num
  rw [hd, hd0, mul_one] at hle
  linarith [NNReal.coe_lt_one.mpr hr]

end PlanarSystem

/-! ### 2. Invariant Ball, Canonical Projection Instantiations, and Distinct Attractors -/

section AttractorsAndInstantiations

/-- The closed Euclidean ball of radius `2` centered at `0 : R2`. -/
@[expose] noncomputable def closedBallTwo : Metric.ClosedBoundeds R2 :=
  ⟨Metric.closedBall (0 : R2) 2, Metric.isClosedBounded_closedBall (x := (0 : R2)) (by norm_num)⟩

/-- `closedBallTwo` is forward-invariant under the fractal operator of `sierpinskiMixed`. -/
theorem fractalOp_closedBallTwo_le :
    fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS closedBallTwo ≤
      closedBallTwo := by
  change (fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS closedBallTwo : Set R2) ⊆
    (closedBallTwo : Set R2)
  rw [coe_fractalOp]
  refine closure_minimal (iUnion_subset fun k ↦ ?_) Metric.isClosed_closedBall
  rintro _ ⟨p, hp, rfl⟩
  have hpnorm : ‖p‖ ≤ 2 := mem_closedBall_zero_iff.mp hp
  change sierpinskiMixed k p ∈ Metric.closedBall (0 : R2) 2
  rw [mem_closedBall_zero_iff]
  have hzero : (0 : R2) = mkR2 0 0 := by ext i; fin_cases i <;> simp
  cases k with
  | inl i =>
    have htri : ‖sierpinskiMixed (.inl i) p‖ ≤
        dist (sierpinskiMixed (.inl i) p) (sierpinskiMixed (.inl i) 0) +
          ‖sierpinskiMixed (.inl i) 0‖ := by
      simpa [dist_zero_right] using dist_triangle (sierpinskiMixed (.inl i) p)
        (sierpinskiMixed (.inl i) 0) 0
    have hfirst : dist (sierpinskiMixed (.inl i) p) (sierpinskiMixed (.inl i) 0) =
        (1 / 2 : ℝ) * ‖p‖ := by
      rw [dist_sierpinskiMixed_inl, dist_zero_right]
    have h0norm : ‖sierpinskiMixed (.inl i) 0‖ ≤ 1 / 2 := by
      have hsq : ‖sierpinskiMixed (.inl i) 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [norm_sq_R2, hzero]
        fin_cases i <;> simp only [sierpinskiMixed, mkR2_zero, mkR2_one]
        · norm_num
        · norm_num
        · simp only [mul_zero, zero_add]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [norm_nonneg (sierpinskiMixed (.inl i) 0)]
    linarith
  | inr u =>
    cases u
    have hfixed : sierpinskiMixed (.inr ()) 0 = 0 := by
      rw [hzero, sierpinskiMixed_inr]
      norm_num
    have hle := (lipschitzWith_sierpinskiMixed_one (.inr ())).dist_le_mul p 0
    rw [NNReal.coe_one, one_mul, hfixed, dist_zero_right, dist_zero_right] at hle
    exact hle.trans hpnorm

/-- Every point in the `n`-th fractal-operator iterate starting from `{(0, 0)}` has first
coordinate at most `1 - (1 / 2) ^ n`. -/
theorem iterate_fractalOp_singleton_zero_fst_le (n : ℕ) :
    ∀ q ∈ ((fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS)^[n]
        ({mkR2 0 0} : Metric.ClosedBoundeds R2) : Set R2),
      q 0 ≤ 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    intro q hq
    rw [Function.iterate_zero_apply] at hq
    have hq0 : q = mkR2 0 0 := by simpa [Metric.ClosedBoundeds.singleton_eq] using hq
    subst hq0
    norm_num
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', coe_fractalOp] at hq
    have hcl : IsClosed {p : R2 | p 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1)} :=
      isClosed_le (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous continuous_const
    refine closure_minimal (iUnion_subset fun k ↦ ?_) hcl hq
    rintro _ ⟨p, hp, rfl⟩
    have hp0 : p 0 ≤ 1 - (1 / 2 : ℝ) ^ n := ih p hp
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    cases k with
    | inl i =>
      fin_cases i
      · change p 0 / 2 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1)
        rw [pow_succ]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      · change (p 0 + 1) / 2 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1)
        rw [pow_succ]
        linarith
      · change (2 * p 0 + 1) / 4 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1)
        rw [pow_succ]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    | inr u =>
      cases u
      change p 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1)
      linarith

/-- The right-axis iterate `(1 - (1 / 2) ^ n, 0)` belongs to the `n`-th fractal-operator iterate
starting from `{(0, 0)}`. -/
theorem mkR2_one_sub_pow_mem_iterate (n : ℕ) :
    mkR2 (1 - (1 / 2 : ℝ) ^ n) 0 ∈
      ((fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS)^[n]
        ({mkR2 0 0} : Metric.ClosedBoundeds R2) : Set R2) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    simp [Metric.ClosedBoundeds.singleton_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have himg : mkR2 (1 - (1 / 2 : ℝ) ^ (n + 1)) 0 =
        sierpinskiMixed (.inl 1) (mkR2 (1 - (1 / 2 : ℝ) ^ n) 0) := by
      rw [sierpinskiMixed_inl_one, mkR2_zero, mkR2_one, mkR2_inj]
      refine ⟨?_, by ring⟩
      rw [pow_succ]
      ring
    rw [himg]
    exact image_subset_fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS _
      (.inl 1) ⟨_, ih, rfl⟩

/-- None of the finite iterates `F_S^[n]({(0, 0)})` are forward-invariant under `F_S`. -/
theorem not_fractalOp_iterate_le (n : ℕ) :
    ¬ fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS
        ((fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS)^[n]
          ({mkR2 0 0} : Metric.ClosedBoundeds R2)) ≤
      (fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS)^[n]
        ({mkR2 0 0} : Metric.ClosedBoundeds R2) := by
  intro hle
  have hmem : mkR2 (1 - (1 / 2 : ℝ) ^ (n + 1)) 0 ∈
      ((fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS)^[n]
        ({mkR2 0 0} : Metric.ClosedBoundeds R2) : Set R2) := by
    refine hle ?_
    rw [← Function.iterate_succ_apply'
      (fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS) n]
    exact mkR2_one_sub_pow_mem_iterate (n + 1)
  have hbound := iterate_fractalOp_singleton_zero_fst_le n _ hmem
  rw [mkR2_zero, pow_succ] at hbound
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  linarith

/-- In particular, the set `B = F_S^[20]({(0, 0)})` used in Section 5C is not forward-invariant
under `F_S`. -/
theorem not_fractalOp_iterate_20_le :
    ¬ fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS
        ((fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS)^[20]
          ({mkR2 0 0} : Metric.ClosedBoundeds R2)) ≤
      (fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS)^[20]
        ({mkR2 0 0} : Metric.ClosedBoundeds R2) :=
  not_fractalOp_iterate_le 20

/-- Attractor density of the hybrid image set for `sierpinskiMixed` on `closedBallTwo`. -/
theorem sierpinski_thm_3_12 :
    closure (hybridImageSet isMIIFS_sierpinskiMixed (closedBallTwo : Set R2)) =
      (setAttractor isMIIFS_sierpinskiMixed closedBallTwo : Set R2) :=
  thm_3_12 isMIIFS_sierpinskiMixed closedBallTwo

/-- Attractor density of the canonical projection on `SigmaCode (Fin 3) Unit × closedBallTwo`. -/
theorem sierpinski_thm_4_4 :
    closure (canonicalProjection isMIIFS_sierpinskiMixed ''
        ((Set.univ : Set (SigmaCode (Fin 3) Unit)) ×ˢ (closedBallTwo : Set R2))) =
      (setAttractor isMIIFS_sierpinskiMixed closedBallTwo : Set R2) :=
  thm_4_4 isMIIFS_sierpinskiMixed closedBallTwo

/-- Fiber constancy of the canonical projection of `sierpinskiMixed` on `Sigma1Code (Fin 3) Unit`.
-/
theorem sierpinski_prop_4_2 (α : Sigma1Code (Fin 3) Unit) (p q : R2) :
    canonicalProjection isMIIFS_sierpinskiMixed (.inr α, p) =
      canonicalProjection isMIIFS_sierpinskiMixed (.inr α, q) :=
  prop_4_2 isMIIFS_sierpinskiMixed α p q

/-- Shift-prepend equivariance of the canonical projection of `sierpinskiMixed` along `tauProd`. -/
theorem sierpinski_prop_4_3 (k : Fin 3 ⊕ Unit) :
    canonicalProjection isMIIFS_sierpinskiMixed ∘ tauProd k =
      sierpinskiMixed k ∘ canonicalProjection isMIIFS_sierpinskiMixed :=
  prop_4_3 isMIIFS_sierpinskiMixed k

/-- Seed points `(0, 0)` and `(5, 0)` produce distinct pointwise attractors for `sierpinskiMixed`.
-/
theorem pointAttractor_sierpinskiMixed_ne :
    pointAttractor isMIIFS_sierpinskiMixed (mkR2 0 0) ≠
      pointAttractor isMIIFS_sierpinskiMixed (mkR2 5 0) := by
  let T := fractalOp sierpinskiMixed isMIIFS_sierpinskiMixed.isBoundedIFS
  have hsub : ∀ n : ℕ, (T^[n] ({mkR2 0 0} : Metric.ClosedBoundeds R2)) ≤ closedBallTwo := by
    intro n
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply]
      intro q hq
      have hq0 : q = mkR2 0 0 := by
        simpa [Metric.ClosedBoundeds.singleton_eq] using hq
      subst hq0
      change mkR2 0 0 ∈ Metric.closedBall (0 : R2) 2
      rw [mem_closedBall_zero_iff, norm_R2]
      norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (fractalOp_mono ih).trans fractalOp_closedBallTwo_le
  have hmem_ball : ∀ q ∈ (pointAttractor isMIIFS_sierpinskiMixed (mkR2 0 0) : Set R2),
      q ∈ (closedBallTwo : Set R2) := fun q hq ↦ by
    obtain ⟨u, hu_mem, hu_tend⟩ := (Metric.ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto
      (tendsto_iterate_singleton_pointAttractor isMIIFS_sierpinskiMixed (mkR2 0 0))).mp hq
    exact closedBallTwo.isClosed.mem_of_tendsto hu_tend
      (Eventually.of_forall fun n ↦ hsub n (hu_mem n))
  let fullJ : CodeSpace (Fin 3 ⊕ Unit) := CodeSpace.ofSeq fun _ ↦ .inr ()
  have hword5 : ∀ n : ℕ, wordMap sierpinskiMixed (codePrefix fullJ n) (mkR2 5 0) = mkR2 5 0 := by
    intro n
    have hpref : ∀ m : ℕ, codePrefix fullJ (m + 1) = .inr () :: codePrefix fullJ m := by
      intro m
      have htau : tau (.inr ()) fullJ = fullJ := by
        apply CodeSpace.toSeq_injective
        ext k
        cases k <;> simp [fullJ]
      conv_lhs => rw [← htau]
      exact codePrefix_tau_succ (.inr ()) fullJ m
    induction n with
    | zero => simp [Dynamics.wordMap_nil]
    | succ n ih =>
      rw [hpref n]
      change Dynamics.wordMap sierpinskiMixed (.inr () :: codePrefix fullJ n) (mkR2 5 0) =
        mkR2 5 0
      rw [Dynamics.wordMap_cons, Function.comp_apply]
      change sierpinskiMixed (.inr ()) (wordMap sierpinskiMixed (codePrefix fullJ n) (mkR2 5 0)) =
        mkR2 5 0
      rw [ih, sierpinskiMixed_inr]
      norm_num
  have hlim5 : limitMap isMIIFS_sierpinskiMixed fullJ (mkR2 5 0) = mkR2 5 0 := by
    symm
    exact eq_limitMap_of_tendsto isMIIFS_sierpinskiMixed
      (tendsto_const_nhds.congr fun n ↦ (hword5 n).symm)
  have h5_mem : mkR2 5 0 ∈ (pointAttractor isMIIFS_sierpinskiMixed (mkR2 5 0) : Set R2) := by
    have h := limitMap_mem_pointAttractor isMIIFS_sierpinskiMixed fullJ (mkR2 5 0)
    rwa [hlim5] at h
  intro heq
  have hbad : mkR2 5 0 ∈ (closedBallTwo : Set R2) :=
    hmem_ball (mkR2 5 0) (heq ▸ h5_mem)
  change mkR2 5 0 ∈ Metric.closedBall (0 : R2) 2 at hbad
  rw [mem_closedBall_zero_iff, norm_R2] at hbad
  have h5 : (5 : ℝ) ≤ 2 := by
    simpa [show (5 : ℝ) ^ 2 + 0 ^ 2 = 5 ^ 2 by ring, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      using hbad
  norm_num at h5

end AttractorsAndInstantiations

/-! ### 3. Section 5A–5C Symbolic and Geometric Phenomena -/

section Phenomena

/-- For every code `α ∈ Sigma1 (Fin 3) Unit`, the pointwise limits of `wordMap sierpinskiMixed
(codePrefix α n)` starting from `(0, 0)`, `(1, 1)`, and `(20, 20)` agree and converge to the
same point in `R2`. -/
theorem section_5A_limit_independent {α : CodeSpace (Fin 3 ⊕ Unit)}
    (hα : α ∈ Sigma1 (Fin 3) Unit) :
    ∃ a : R2,
      limitMap isMIIFS_sierpinskiMixed α (mkR2 0 0) = a ∧
      limitMap isMIIFS_sierpinskiMixed α (mkR2 1 1) = a ∧
      limitMap isMIIFS_sierpinskiMixed α (mkR2 20 20) = a ∧
      Tendsto (fun n : ℕ ↦ wordMap sierpinskiMixed (codePrefix α n) (mkR2 0 0)) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ ↦ wordMap sierpinskiMixed (codePrefix α n) (mkR2 1 1)) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ ↦ wordMap sierpinskiMixed (codePrefix α n) (mkR2 20 20))
        atTop (𝓝 a) := by
  refine ⟨limitMap isMIIFS_sierpinskiMixed α (mkR2 0 0), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact prop_3_4_b isMIIFS_sierpinskiMixed hα (mkR2 1 1) (mkR2 0 0)
  · exact prop_3_4_b isMIIFS_sierpinskiMixed hα (mkR2 20 20) (mkR2 0 0)
  · exact tendsto_wordMap_codePrefix_limitMap isMIIFS_sierpinskiMixed α (mkR2 0 0)
  · rw [← prop_3_4_b isMIIFS_sierpinskiMixed hα (mkR2 1 1) (mkR2 0 0)]
    exact tendsto_wordMap_codePrefix_limitMap isMIIFS_sierpinskiMixed α (mkR2 1 1)
  · rw [← prop_3_4_b isMIIFS_sierpinskiMixed hα (mkR2 20 20) (mkR2 0 0)]
    exact tendsto_wordMap_codePrefix_limitMap isMIIFS_sierpinskiMixed α (mkR2 20 20)

/-- The constant right-alphabet code `ω = 444...` in `CodeSpace Unit`. -/
@[expose] def omegaCode : CodeSpace Unit := CodeSpace.ofSeq fun _ ↦ ()

/-- The hybrid code `ω = 444...` viewed as a single-block element of `Sigma0 (Fin 3) Unit`. -/
@[expose] def omegaSigma0 : Sigma0 (Fin 3) Unit :=
  Sigma0.ofSingle [] (Or.inl rfl) omegaCode [] (Or.inl rfl)

/-- Exact finite-prefix evaluation of the lifted code `liftJCode omegaCode` on any seed `p : R2`.
-/
theorem wordMap_codePrefix_liftJCode_omegaCode (p : R2) (n : ℕ) :
    wordMap sierpinskiMixed (codePrefix (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) n) p =
      mkR2 (p 0) (p 1 / 5 ^ n) := by
  have htau : tau () omegaCode = omegaCode := by
    apply CodeSpace.toSeq_injective
    ext k
  induction n with
  | zero => simp [Dynamics.wordMap_nil]
  | succ n ih =>
    have hpref : codePrefix (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) (n + 1) =
        .inr () :: codePrefix (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) n := by
      conv_lhs => rw [← htau]
      rw [liftJCode_tau, codePrefix_tau_succ]
    rw [hpref]
    change Dynamics.wordMap sierpinskiMixed
        (.inr () :: codePrefix (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) n) p =
      mkR2 (p 0) (p 1 / 5 ^ (n + 1))
    rw [Dynamics.wordMap_cons, Function.comp_apply]
    change sierpinskiMixed (.inr ())
        (wordMap sierpinskiMixed
          (codePrefix (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) n) p) =
      mkR2 (p 0) (p 1 / 5 ^ (n + 1))
    rw [ih, sierpinskiMixed_inr, mkR2_zero, mkR2_one, div_div, ← pow_succ]

private lemma limitMap_liftJCode_omegaCode (p : R2) :
    limitMap isMIIFS_sierpinskiMixed (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) p =
      mkR2 (p 0) 0 := by
  have htend : Tendsto
      (fun n : ℕ ↦
        wordMap sierpinskiMixed (codePrefix (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) n) p)
      atTop (𝓝 (mkR2 (p 0) 0)) := by
    have hdist : Tendsto
        (fun n : ℕ ↦ dist (mkR2 (p 0) (p 1 / 5 ^ n)) (mkR2 (p 0) 0)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ |p 1| * (1 / 5 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 5 : ℝ) < 1)).const_mul |p 1|
      refine hpow.congr fun n ↦ ?_
      rw [dist_R2, mkR2_zero, mkR2_one, mkR2_zero, mkR2_one, sub_self, zero_pow (by norm_num),
        zero_add, sub_zero, Real.sqrt_sq_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), one_div, inv_pow, ← div_eq_mul_inv]
    exact (tendsto_iff_dist_tendsto_zero.mpr hdist).congr fun n ↦
      (wordMap_codePrefix_liftJCode_omegaCode p n).symm
  exact (eq_limitMap_of_tendsto isMIIFS_sierpinskiMixed htend).symm

/-- Exact formula `hybridLimitMap isMIIFS_sierpinskiMixed (.inl omegaSigma0) p = mkR2 (p 0) 0` for
every seed `p : R2`. -/
theorem hybridLimitMap_omegaSigma0 (p : R2) :
    hybridLimitMap isMIIFS_sierpinskiMixed (.inl omegaSigma0) p = mkR2 (p 0) 0 := by
  rw [hybridLimitMap_inl, evalSigma0_apply]
  change Dynamics.wordMap sierpinskiMixed []
    (limitMap isMIIFS_sierpinskiMixed (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit))
      (Dynamics.wordMap sierpinskiMixed [] p)) = mkR2 (p 0) 0
  simp [limitMap_liftJCode_omegaCode]

/-- The hybrid limit map `hybridLimitMap isMIIFS_sierpinskiMixed (.inl omegaSigma0)` genuinely
depends on the seed point, taking distinct values `(0, 0)` and `(1, 0)` at `(0, 0)` and `(1, 1)`.
-/
theorem section_5B_depends_on_seed :
    hybridLimitMap isMIIFS_sierpinskiMixed (.inl omegaSigma0) (mkR2 0 0) ≠
      hybridLimitMap isMIIFS_sierpinskiMixed (.inl omegaSigma0) (mkR2 1 1) := by
  have h0 : hybridLimitMap isMIIFS_sierpinskiMixed (.inl omegaSigma0) (mkR2 0 0) = mkR2 0 0 := by
    rw [hybridLimitMap_omegaSigma0, mkR2_zero]
  have h1 : hybridLimitMap isMIIFS_sierpinskiMixed (.inl omegaSigma0) (mkR2 1 1) = mkR2 1 0 := by
    rw [hybridLimitMap_omegaSigma0, mkR2_zero]
  rw [h0, h1]
  intro heq
  have h01 := (mkR2_inj.mp heq).1
  norm_num at h01

/-- The code `α = 1434121212...` in `CodeSpace (Fin 3 ⊕ Unit)` used in the first forward-invariant
nested-cell example. -/
@[expose] def alpha5C : CodeSpace (Fin 3 ⊕ Unit) :=
  CodeSpace.ofSeq fun n ↦ match n with
    | 0 => .inl 0
    | 1 => .inr ()
    | 2 => .inl 2
    | 3 => .inr ()
    | k + 4 => if k % 2 = 0 then .inl 0 else .inl 1

/-- `alpha5C` contains infinitely many left-alphabet symbols and therefore belongs to
`Sigma1 (Fin 3) Unit`. -/
theorem alpha5C_mem_Sigma1 : alpha5C ∈ Sigma1 (Fin 3) Unit := by
  rw [mem_Sigma1_iff, countI_eq_top_iff_forall]
  intro N
  refine ⟨N + 4, by omega, ?_⟩
  simp only [alpha5C, CodeSpace.toSeq_ofSeq]
  split_ifs <;> simp

/-- Exact range `{(5 / 24, √3 / 40)}` of the constant limit map `limitMap _ alpha5C`. -/
theorem range_limitMap_alpha5C :
    Set.range (limitMap isMIIFS_sierpinskiMixed alpha5C) =
      {mkR2 (5 / 24) (Real.sqrt 3 / 40)} := by
  let gamma12 : CodeSpace (Fin 3 ⊕ Unit) :=
    CodeSpace.ofSeq fun k ↦ if k % 2 = 0 then .inl 0 else .inl 1
  have hgamma12_mem : gamma12 ∈ Sigma1 (Fin 3) Unit := by
    rw [mem_Sigma1_iff, countI_eq_top_iff_forall]
    intro N
    refine ⟨N, le_rfl, ?_⟩
    simp only [gamma12, CodeSpace.toSeq_ofSeq]
    split_ifs <;> simp
  have htau2 : tau (.inl 0) (tau (.inl 1) gamma12) = gamma12 := by
    apply CodeSpace.toSeq_injective
    ext n
    rcases n with _ | _ | k
    · simp [gamma12]
    · simp [gamma12]
    · have hmod : (k + 2) % 2 = k % 2 := by omega
      simp [gamma12, hmod]
  let z0 : R2 := mkR2 (1 / 3) 0
  have hfixed12 : wordMap sierpinskiMixed [.inl 0, .inl 1] z0 = z0 := by
    change sierpinskiMixed (.inl 0) (sierpinskiMixed (.inl 1) (mkR2 (1 / 3) 0)) = mkR2 (1 / 3) 0
    simp only [sierpinskiMixed_inl_one, sierpinskiMixed_inl_zero, mkR2_zero, mkR2_one]
    norm_num
  have hpref_even : ∀ m : ℕ,
      wordMap sierpinskiMixed (codePrefix gamma12 (2 * m)) z0 = z0 := fun m ↦ by
    induction m with
    | zero => simp [Dynamics.wordMap_nil]
    | succ m ih =>
      have hstep : codePrefix gamma12 (2 * (m + 1)) =
          [.inl 0, .inl 1] ++ codePrefix gamma12 (2 * m) := by
        have hlen : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [hlen]
        conv_lhs => rw [← htau2]
        rw [codePrefix_tau_succ, codePrefix_tau_succ]
        rfl
      rw [hstep]
      change Dynamics.wordMap sierpinskiMixed ([.inl 0, .inl 1] ++ codePrefix gamma12 (2 * m)) z0 =
        z0
      rw [Dynamics.wordMap_append, Function.comp_apply]
      change wordMap sierpinskiMixed [.inl 0, .inl 1]
          (wordMap sierpinskiMixed (codePrefix gamma12 (2 * m)) z0) = z0
      rw [ih, hfixed12]
  have hz0_lim : limitMap isMIIFS_sierpinskiMixed gamma12 z0 = z0 := by
    have hsub : Tendsto (fun m : ℕ ↦ wordMap sierpinskiMixed (codePrefix gamma12 (2 * m)) z0)
        atTop (𝓝 (limitMap isMIIFS_sierpinskiMixed gamma12 z0)) :=
      (tendsto_wordMap_codePrefix_limitMap isMIIFS_sierpinskiMixed gamma12 z0).comp
        (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    exact tendsto_nhds_unique hsub (tendsto_const_nhds.congr fun m ↦ (hpref_even m).symm)
  have halpha_eq : alpha5C = codeConcat [.inl 0, .inr (), .inl 2, .inr ()] gamma12 := by
    apply CodeSpace.toSeq_injective
    ext n
    rcases n with _ | _ | _ | _ | k <;> rfl
  have hconst : ∀ p : R2, limitMap isMIIFS_sierpinskiMixed alpha5C p =
      mkR2 (5 / 24) (Real.sqrt 3 / 40) := fun p ↦ by
    rw [halpha_eq, limitMap_codeConcat,
      prop_3_4_b isMIIFS_sierpinskiMixed hgamma12_mem p z0, hz0_lim]
    change sierpinskiMixed (.inl 0) (sierpinskiMixed (.inr ()) (sierpinskiMixed (.inl 2)
      (sierpinskiMixed (.inr ()) (mkR2 (1 / 3) 0)))) = mkR2 (5 / 24) (Real.sqrt 3 / 40)
    simp only [sierpinskiMixed_inr, sierpinskiMixed_inl_two, sierpinskiMixed_inl_zero,
      mkR2_zero, mkR2_one, mkR2_inj]
    constructor <;> ring
  ext y
  simp only [Set.mem_range, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact hconst p
  · rintro rfl
    exact ⟨0, hconst 0⟩

/-- Nested closed-cell intersection and Hausdorff convergence for `alpha5C` on `closedBallTwo`,
collapsing to the singleton `{(5 / 24, √3 / 40)}`. -/
theorem section_5C_alpha5C :
    (⋂ n : ℕ,
        closure (wordMap sierpinskiMixed (codePrefix alpha5C n) '' (closedBallTwo : Set R2))) =
        {mkR2 (5 / 24) (Real.sqrt 3 / 40)} ∧
      Tendsto (fun n : ℕ ↦
        Metric.hausdorffDist
          (closure (wordMap sierpinskiMixed (codePrefix alpha5C n) '' (closedBallTwo : Set R2)))
          {mkR2 (5 / 24) (Real.sqrt 3 / 40)})
        atTop (𝓝 0) := by
  simpa [range_limitMap_alpha5C] using
    prop_3_9_a isMIIFS_sierpinskiMixed fractalOp_closedBallTwo_le alpha5C_mem_Sigma1

/-- The code `β = 412ω` in `CodeSpace (Fin 3 ⊕ Unit)` used in the second forward-invariant
nested-cell example. -/
@[expose] def beta5C : CodeSpace (Fin 3 ⊕ Unit) :=
  CodeSpace.ofSeq fun n ↦ match n with
    | 0 => .inr ()
    | 1 => .inl 0
    | 2 => .inl 1
    | _ + 3 => .inr ()

/-- `beta5C` has only finitely many left-alphabet letters and hence avoids `Sigma1 (Fin 3) Unit`.
-/
theorem beta5C_notMem_Sigma1 : beta5C ∉ Sigma1 (Fin 3) Unit := by
  intro hmem
  rw [mem_Sigma1_iff, countI_eq_top_iff_forall] at hmem
  obtain ⟨n, hn3, hn⟩ := hmem 3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn3
  simp [beta5C] at hn

/-- The last left-alphabet cutoff of `beta5C = 412ω` equals `3`. -/
theorem lastILen_beta5C : lastILen beta5C = 3 := by
  have hge : 3 ≤ lastILen beta5C := by
    by_contra! hlt
    have hnot := not_isLeft_of_lastILen_le beta5C_notMem_Sigma1 (k := 2) (by omega)
    simp [beta5C] at hnot
  have hle : lastILen beta5C ≤ 3 := by
    have hleft := isLeft_lastILen_sub_one (α := beta5C) (by omega)
    by_contra! hgt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ lastILen beta5C - 1 by omega)
    rw [hk] at hleft
    simp [beta5C] at hleft
  omega

/-- Dropping the first `3` symbols of `beta5C = 412ω` leaves `liftJCode omegaCode`. -/
theorem codeDrop_beta5C_three :
    codeDrop beta5C 3 = (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) := by
  apply CodeSpace.toSeq_injective
  ext k
  simp [beta5C, omegaCode]

/-- Forward-invariant nested-cell characterization for `beta5C = 412ω` on `closedBallTwo`. -/
theorem section_5C_beta5C :
    (∀ k : ℕ, ∃ u : Unit, (codeDrop beta5C (lastILen beta5C)).toSeq k = .inr u) ∧
      limitMap isMIIFS_sierpinskiMixed beta5C '' (closedBallTwo : Set R2) =
        wordMap sierpinskiMixed (codePrefix beta5C (lastILen beta5C)) ''
          (limitMap isMIIFS_sierpinskiMixed (codeDrop beta5C (lastILen beta5C)) ''
            (closedBallTwo : Set R2)) ∧
      closure (limitMap isMIIFS_sierpinskiMixed (codeDrop beta5C (lastILen beta5C)) ''
          (closedBallTwo : Set R2)) =
        ⋂ p : ℕ, closure (wordMap sierpinskiMixed
          (codePrefix (codeDrop beta5C (lastILen beta5C)) p) '' (closedBallTwo : Set R2)) ∧
      Tendsto (fun p : ℕ ↦
        (⟨closure (wordMap sierpinskiMixed (codePrefix (codeDrop beta5C (lastILen beta5C)) p) ''
            (closedBallTwo : Set R2)),
          isClosedBounded_closure_wordMap_image isMIIFS_sierpinskiMixed _ closedBallTwo⟩ :
          Metric.ClosedBoundeds R2))
        atTop
        (𝓝 ⟨closure (limitMap isMIIFS_sierpinskiMixed (codeDrop beta5C (lastILen beta5C)) ''
            (closedBallTwo : Set R2)),
          isClosedBounded_closure_limitMap_image isMIIFS_sierpinskiMixed _ closedBallTwo⟩) ∧
      Tendsto (fun p : ℕ ↦
        Metric.hausdorffDist
          (closure (wordMap sierpinskiMixed (codePrefix (codeDrop beta5C (lastILen beta5C)) p) ''
            (closedBallTwo : Set R2)))
          (closure (limitMap isMIIFS_sierpinskiMixed (codeDrop beta5C (lastILen beta5C)) ''
            (closedBallTwo : Set R2))))
        atTop (𝓝 0) :=
  prop_3_9_b isMIIFS_sierpinskiMixed fractalOp_closedBallTwo_le beta5C_notMem_Sigma1

/-- The limit image `limitMap isMIIFS_sierpinskiMixed beta5C '' closedBallTwo` is the horizontal
line segment `[-1/4, 3/4] × {0}` in `R2`. -/
theorem image_limitMap_beta5C_closedBallTwo :
    limitMap isMIIFS_sierpinskiMixed beta5C '' (closedBallTwo : Set R2) =
      {q : R2 | q 0 ∈ Set.Icc (-1 / 4 : ℝ) (3 / 4) ∧ q 1 = 0} := by
  have hbeta_eq : beta5C =
      codeConcat [.inr (), .inl 0, .inl 1] (liftJCode omegaCode : CodeSpace (Fin 3 ⊕ Unit)) := by
    rw [codeConcat_cons, codeConcat_cons, codeConcat_cons, codeConcat_nil, ← tau_def, ← tau_def,
      ← tau_def]
    apply CodeSpace.toSeq_injective
    ext n
    rcases n with _ | _ | _ | k <;> simp [beta5C, omegaCode]
  have heval : ∀ p : R2,
      limitMap isMIIFS_sierpinskiMixed beta5C p = mkR2 ((p 0 + 1) / 4) 0 := fun p ↦ by
    rw [hbeta_eq, limitMap_codeConcat, limitMap_liftJCode_omegaCode]
    change sierpinskiMixed (.inr ()) (sierpinskiMixed (.inl 0) (sierpinskiMixed (.inl 1)
      (mkR2 (p 0) 0))) = mkR2 ((p 0 + 1) / 4) 0
    simp only [sierpinskiMixed_inl_one, sierpinskiMixed_inl_zero, sierpinskiMixed_inr,
      mkR2_zero, mkR2_one, mkR2_inj]
    constructor <;> ring
  ext q
  simp only [mem_image, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [heval p, mkR2_zero, mkR2_one]
    have hpnorm : ‖p‖ ≤ 2 := mem_closedBall_zero_iff.mp hp
    have hp0sq : (p 0) ^ 2 ≤ 4 := by
      have hnsq : ‖p‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg p]
      rw [norm_sq_R2] at hnsq
      linarith [sq_nonneg (p 1)]
    have hp0 : -2 ≤ p 0 ∧ p 0 ≤ 2 := abs_le.mp (by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith))
    exact ⟨⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨⟨hq0, hq1⟩, hq_y⟩
    refine ⟨mkR2 (4 * q 0 - 1) 0, ?_, ?_⟩
    · change mkR2 (4 * q 0 - 1) 0 ∈ Metric.closedBall (0 : R2) 2
      rw [mem_closedBall_zero_iff, norm_R2, mkR2_zero, mkR2_one]
      have hsq : (4 * q 0 - 1) ^ 2 + 0 ^ 2 ≤ 2 ^ 2 := by
        nlinarith [sq_nonneg (4 * q 0 - 1), hq0, hq1]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
    · rw [heval, mkR2_zero, show (4 * q 0 - 1 + 1) / 4 = q 0 by ring, ← hq_y, mkR2_eta]

end Phenomena

end Papers.arxiv_2505_10688
