module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, "Network Behavioral-Feedback SIR Epidemic Model",
   arXiv:2507.03852v2, https://arxiv.org/abs/2507.03852. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03852.Stability

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Stability Region Geometry and Behavioral-Feedback Examples

Formalization of the rank-one Perron root identity and Examples 2–4 of
Section 3 in *Network Behavioral-Feedback SIR Epidemic Model* (`arXiv:2507.03852v2`)
under standard Lean axioms:

- **Rank-one Perron root**: `perronRoot_vecMulVec`.
- **Two-node constant interaction matrices (Example 2)**: explicit eigenvalue formula
  `exA_perronRoot_eq`, rank-1 homogeneous (`exA_homogeneous`) and asymmetric
  (`exA_asymmetric_rankOne`) examples, convexity of the stability region under positive
  determinant (`exA_convex_of_det_pos`, `exA_fig1c_convex`), and convexity of the instability
  complement under negative determinant (`exA_compl_convex_of_det_neg`, `exA_fig1d_compl_convex`).
- **Local behavioral feedback (Example 3)**: `exBMatrix`, `exB_perronRoot_eq`,
  `exB_stabilityBox_convex`, and `exB_finTwo_maxSusceptibleSet`.
- **Nonlocal pandemic-fatigue feedback (Example 4)**: `exCMatrix`, `exC_perronRoot_eq`,
  `exC_compl_stabilityBox_convex`, and `exC_finTwo_maxSusceptibleSet`.

## Source correspondence

- `Automatica_bf_final_sub.tex` Section 3:
  - Example 2: `exA_perronRoot_eq`, `exA_homogeneous`, `exA_asymmetric_rankOne`,
    `exA_convex_of_det_pos`, `exA_compl_convex_of_det_neg`, `exA_fig1c_convex`,
    `exA_fig1d_compl_convex`.
  - Example 3 (local-feedback example): `exBMatrix`, `exB_perronRoot_eq`,
    `exB_stabilityBox_convex`, `exB_finTwo_maxSusceptibleSet`.
  - Example 4: `exCMatrix`, `exC_perronRoot_eq`, `exC_compl_stabilityBox_convex`,
    `exC_finTwo_maxSusceptibleSet`.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2507_03852

private lemma zero_mem_unitBox (ι : Type*) : (0 : ι → ℝ) ∈ unitBox ι :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

private lemma perronRoot_eq_of_spectrum_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hmem : (r : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal))
    (hle : ∀ μ ∈ spectrum ℂ (B.map Complex.ofReal), ‖μ‖ ≤ r) :
    Matrix.perronRoot B = r := by
  have hspec : spectralRadius ℂ (B.map Complex.ofReal) = ENNReal.ofReal r := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (le_iSup₂_of_le (r : ℂ) hmem ?_)
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (hle μ hμ)
    · rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr]

/-- **Rank-1 Perron root**: for nonnegative vectors `u, v : ι → ℝ`, the Perron root of the outer
product `vecMulVec u v` equals `∑ i, u i * v i`. -/
theorem perronRoot_vecMulVec {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    Matrix.perronRoot (Matrix.vecMulVec u v) = ∑ i, u i * v i := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · have hemp : ∀ μ : ℂ, μ ∉ spectrum ℂ ((Matrix.vecMulVec u v).map Complex.ofReal) := by
      intro μ hμ; rw [spectrum.mem_iff] at hμ
      have h1 : algebraMap ℂ (Matrix ι ι ℂ) μ - (Matrix.vecMulVec u v).map Complex.ofReal = 1 :=
        Subsingleton.elim _ _
      exact hμ (h1 ▸ isUnit_one)
    simp [Finset.univ_eq_empty, Finset.sum_empty, Matrix.perronRoot_def]
  let B : Matrix ι ι ℝ := Matrix.vecMulVec u v; let r : ℝ := ∑ i, u i * v i
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (hv i)
  have hchar : (B.map Complex.ofRealHom).charpoly =
      Polynomial.X ^ (Fintype.card ι - 1) * (Polynomial.X - Polynomial.C (r : ℂ)) := by
    rw [Matrix.charpoly_map, Matrix.charpoly_vecMulVec, Algebra.smul_def, Polynomial.algebraMap_eq]
    have hpow : (Polynomial.X : ℂ[X]) ^ Fintype.card ι =
        Polynomial.X ^ (Fintype.card ι - 1) * Polynomial.X := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    have hdot : Complex.ofRealHom (u ⬝ᵥ v) = (r : ℂ) := by
      simp [dotProduct, r]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, hdot]
    rw [hpow]; ring
  have hmem_iff (μ : ℂ) : μ ∈ spectrum ℂ (B.map Complex.ofReal) ↔
      (Fintype.card ι - 1 ≠ 0 ∧ μ = 0) ∨ μ = (r : ℂ) := by
    change μ ∈ spectrum ℂ (B.map Complex.ofRealHom) ↔ _
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff', sub_eq_zero]
    tauto
  exact perronRoot_eq_of_spectrum_abs_le hr_nn ((hmem_iff _).mpr (Or.inr rfl)) fun μ hμ ↦ by
    rcases (hmem_iff μ).mp hμ with ⟨_, h0⟩ | hr_eq
    · rw [h0, norm_zero]; exact hr_nn
    · rw [hr_eq, Complex.norm_real, Real.norm_of_nonneg hr_nn]

private lemma closure_unitBox_sublevel_eq {ι : Type*} {f : (ι → ℝ) → ℝ} {c : ℝ}
    (hf : ContinuousOn f (unitBox ι)) (h0 : f 0 < c)
    (hscale : ∀ x ∈ unitBox ι, f x ≤ c → x ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, f (t • x) < c) :
    closure {x ∈ unitBox ι | f x < c} = {x ∈ unitBox ι | f x ≤ c} := by
  refine subset_antisymm
    (closure_minimal (fun x hx ↦ ⟨hx.1, hx.2.le⟩)
      (hf.preimage_isClosed_of_isClosed (isCompact_unitBox ι).isClosed isClosed_Iic)) ?_
  rintro x ⟨hx, hfx⟩
  by_cases hx0 : x = 0
  · subst hx0; exact subset_closure ⟨zero_mem_unitBox ι, h0⟩
  · have ht_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at h1
      refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
      push_cast; ring
    have hx_lim : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
      simpa only [one_smul] using ht_lim.smul_const x
    refine mem_closure_of_tendsto hx_lim (Eventually.of_forall fun n ↦ ?_)
    have ht0 : 0 < (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have ht1 : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    exact ⟨fun i ↦ ⟨mul_nonneg ht0.le (hx i).1,
        (mul_le_mul_of_nonneg_right ht1.le (hx i).1).trans (by simpa using (hx i).2)⟩,
      hscale x hx hfx hx0 _ ⟨ht0, ht1⟩⟩

private lemma closure_unitBox_finTwo_linear_lt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    closure {x ∈ unitBox (Fin 2) | a * x 0 + b * x 1 < c} =
      {x ∈ unitBox (Fin 2) | a * x 0 + b * x 1 ≤ c} := by
  refine closure_unitBox_sublevel_eq ((continuous_const.mul (continuous_apply 0)).add
    (continuous_const.mul (continuous_apply 1))).continuousOn (by simpa using hc)
    fun x hx _ hx0 t ⟨_, ht1⟩ ↦ ?_
  have hpos : 0 < a * x 0 + b * x 1 := by
    by_contra hle
    exact hx0 (funext fun i ↦ by fin_cases i <;> simp <;> nlinarith [(hx 0).1, (hx 1).1])
  simp only [Pi.smul_apply, smul_eq_mul]; nlinarith

private lemma maxSusceptibleSet_eq_argmax {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {S : Set (ι → ℝ)}
    (hcl : closure (stabilityBox A γ) = S) :
    maxSusceptibleSet A γ = {x ∈ S | ∀ x' ∈ S, ∑ j, x' j ≤ ∑ j, x j} := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : S ⊆ unitBox ι :=
    hcl ▸ closure_minimal (fun _ hx ↦ hx.1) (isCompact_unitBox ι).isClosed
  ext x; simp only [mem_maxSusceptibleSet, mem_closure_stabilityRegion_iff, hcl, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hxS, hmax⟩ ↦ ⟨hxS, fun x' hx'S ↦
      (div_le_div_iff_of_pos_right hcard_pos).mp (hmax x' (hsub hx'S) hx'S)⟩,
    fun ⟨hxS, hmax⟩ ↦ ⟨hsub hxS, hxS, fun x' _ hx'S ↦
      (div_le_div_iff_of_pos_right hcard_pos).mpr (hmax x' hx'S)⟩⟩

private lemma mul_nonneg_hyperbola_convex {u₁ v₁ u₂ v₂ C t₁ t₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) (hC : 0 ≤ C)
    (h1 : C ≤ u₁ * v₁) (h2 : C ≤ u₂ * v₂) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    C ≤ (t₁ * u₁ + t₂ * u₂) * (t₁ * v₁ + t₂ * v₂) := by
  have hcross : 2 * C ≤ u₁ * v₂ + u₂ * v₁ := by
    nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁), add_nonneg (mul_nonneg hu₁ hv₂) (mul_nonneg hu₂ hv₁),
      show (2 * C) ^ 2 ≤ (u₁ * v₂ + u₂ * v₁) ^ 2 from by
        have : 4 * C ^ 2 ≤ 4 * (u₁ * v₁) * (u₂ * v₂) := by nlinarith
        nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]]
  calc C = (t₁ + t₂) ^ 2 * C := by rw [ht, one_pow, one_mul]
    _ = t₁ ^ 2 * C + t₂ ^ 2 * C + (t₁ * t₂) * (2 * C) := by ring
    _ ≤ t₁ ^ 2 * (u₁ * v₁) + t₂ ^ 2 * (u₂ * v₂) + (t₁ * t₂) * (u₁ * v₂ + u₂ * v₁) := by gcongr
    _ = (t₁ * u₁ + t₂ * u₂) * (t₁ * v₁ + t₂ * v₂) := by ring

private lemma mul_pos_hyperbola_strict_convex {u₁ v₁ u₂ v₂ C t₁ t₂ : ℝ}
    (hu₁ : 0 < u₁) (hv₁ : 0 < v₁) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂) (hC : 0 ≤ C)
    (h1 : C < u₁ * v₁) (h2 : C < u₂ * v₂) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    C < (t₁ * u₁ + t₂ * u₂) * (t₁ * v₁ + t₂ * v₂) := by
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos; · simp_all
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos; · simp_all
  have hcross : 2 * C < u₁ * v₂ + u₂ * v₁ := by
    have : (2 * C) ^ 2 < (u₁ * v₂ + u₂ * v₁) ^ 2 := by
      have : 4 * C ^ 2 < 4 * (u₁ * v₁) * (u₂ * v₂) := by nlinarith
      nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
    nlinarith [add_nonneg (mul_pos hu₁ hv₂).le (mul_pos hu₂ hv₁).le]
  calc C = (t₁ + t₂) ^ 2 * C := by rw [ht, one_pow, one_mul]
    _ = t₁ ^ 2 * C + t₂ ^ 2 * C + (t₁ * t₂) * (2 * C) := by ring
    _ < t₁ ^ 2 * (u₁ * v₁) + t₂ ^ 2 * (u₂ * v₂) + (t₁ * t₂) * (u₁ * v₂ + u₂ * v₁) := by
        nlinarith [mul_lt_mul_of_pos_left h1 (sq_pos_of_pos ht₁_pos),
          mul_lt_mul_of_pos_left h2 (sq_pos_of_pos ht₂_pos),
          mul_lt_mul_of_pos_left hcross (mul_pos ht₁_pos ht₂_pos)]
    _ = (t₁ * u₁ + t₂ * u₂) * (t₁ * v₁ + t₂ * v₂) := by ring

private lemma sum_sq_convex_combo {ι : Type*} [Fintype ι] {x y : ι → ℝ} {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    ∑ i, (t₁ * x i + t₂ * y i) ^ 2 ≤ t₁ * ∑ i, x i ^ 2 + t₂ * ∑ i, y i ^ 2 := by
  calc ∑ i, (t₁ * x i + t₂ * y i) ^ 2 ≤ ∑ i, (t₁ * x i ^ 2 + t₂ * y i ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by
          have h : t₁ * x i ^ 2 + t₂ * y i ^ 2 - (t₁ * x i + t₂ * y i) ^ 2 =
              t₁ * t₂ * (x i - y i) ^ 2 + (1 - (t₁ + t₂)) * (t₁ * x i ^ 2 + t₂ * y i ^ 2) := by ring
          rw [ht, sub_self, zero_mul, add_zero] at h
          linarith [mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg (x i - y i))]
    _ = t₁ * ∑ i, x i ^ 2 + t₂ * ∑ i, y i ^ 2 := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Explicit `2 × 2` Perron root (Example 2)**: for `A = [[a, b], [c, d]]` with `a,b,c,d ≥ 0`
and `x₀, x₁ ≥ 0`, `perronRoot ([x] A)` equals
`(a * x₀ + d * x₁) / 2 + √(((a * x₀ + d * x₁) / 2)^2 - (a * d - b * c) * x₀ * x₁)`. -/
theorem exA_perronRoot_eq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {x : Fin 2 → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![c, d]]
    Matrix.perronRoot (scaledMatrix x M) =
      (a * x 0 + d * x 1) / 2 +
        Real.sqrt (((a * x 0 + d * x 1) / 2) ^ 2 - M.det * x 0 * x 1) := by
  intro M; let B : Matrix (Fin 2) (Fin 2) ℝ := scaledMatrix x M
  have hM_det : M.det = a * d - b * c := by rw [Matrix.det_fin_two]; simp [M]
  have hB_tr : B.trace = a * x 0 + d * x 1 := by
    rw [Matrix.trace_fin_two]; simp [B, M, scaledMatrix_apply]; ring
  have hB_det : B.det = M.det * x 0 * x 1 := by
    rw [Matrix.det_fin_two, hM_det]; simp [B, M, scaledMatrix_apply]; ring
  let m : ℝ := (a * x 0 + d * x 1) / 2; let disc : ℝ := m ^ 2 - M.det * x 0 * x 1
  have hdisc_nn : 0 ≤ disc := by
    dsimp [disc, m]; rw [hM_det]
    nlinarith [mul_nonneg hb hc, mul_nonneg hx0 hx1, sq_nonneg ((a * x 0 - d * x 1) / 2)]
  let r₁ : ℝ := m + Real.sqrt disc; let r₂ : ℝ := m - Real.sqrt disc
  have hm_nn : 0 ≤ m := div_nonneg (add_nonneg (mul_nonneg ha hx0) (mul_nonneg hd hx1))
    (by norm_num)
  have hr₁_nn : 0 ≤ r₁ := add_nonneg hm_nn (Real.sqrt_nonneg disc)
  have hsum : r₁ + r₂ = B.trace := by dsimp [r₁, r₂, m]; rw [hB_tr]; ring
  have hprod : r₁ * r₂ = B.det := by
    dsimp [r₁, r₂, disc]
    rw [show (m + Real.sqrt (m ^ 2 - M.det * x 0 * x 1)) *
      (m - Real.sqrt (m ^ 2 - M.det * x 0 * x 1)) =
      m ^ 2 - Real.sqrt (m ^ 2 - M.det * x 0 * x 1) ^ 2 by ring,
      Real.sq_sqrt hdisc_nn, hB_det]; ring
  have hchar : (B.map Complex.ofRealHom).charpoly =
      (Polynomial.X - Polynomial.C (r₁ : ℂ)) * (Polynomial.X - Polynomial.C (r₂ : ℂ)) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      show ((B.map Complex.ofRealHom) 0 0 + (B.map Complex.ofRealHom) 1 1) =
        ((r₁ + r₂ : ℝ) : ℂ) from by rw [hsum, Matrix.trace_fin_two]; simp,
      show ((B.map Complex.ofRealHom) 0 0 * (B.map Complex.ofRealHom) 1 1 -
        (B.map Complex.ofRealHom) 0 1 * (B.map Complex.ofRealHom) 1 0) =
        ((r₁ * r₂ : ℝ) : ℂ) from by rw [hprod, Matrix.det_fin_two]; simp]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]; ring
  have hmem_iff (μ : ℂ) : μ ∈ spectrum ℂ (B.map Complex.ofReal) ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
    change μ ∈ spectrum ℂ (B.map Complex.ofRealHom) ↔ _
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hr₂_abs : |r₂| ≤ r₁ := abs_le.mpr
    (by constructor <;> dsimp [r₁, r₂] <;> linarith [Real.sqrt_nonneg disc])
  exact perronRoot_eq_of_spectrum_abs_le hr₁_nn ((hmem_iff _).mpr (Or.inl rfl)) fun μ hμ ↦ by
    rcases (hmem_iff μ).mp hμ with rfl | rfl
    · rw [Complex.norm_real, Real.norm_of_nonneg hr₁_nn]
    · simpa [Complex.norm_real, Real.norm_eq_abs] using hr₂_abs

private lemma exA_perronRoot_lt_one_iff {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) {x : Fin 2 → ℝ} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    Matrix.perronRoot (scaledMatrix x (Matrix.of ![![a, b], ![c, d]])) < 1 ↔
      a * x 0 + d * x 1 < 2 ∧ a * x 0 + d * x 1 - (a * d - b * c) * x 0 * x 1 < 1 := by
  rw [exA_perronRoot_eq ha hb hc hd hx0 hx1, show (Matrix.of ![![a, b], ![c, d]]).det =
    a * d - b * c from by rw [Matrix.det_fin_two]; simp]
  set m : ℝ := (a * x 0 + d * x 1) / 2; set disc : ℝ := m ^ 2 - (a * d - b * c) * x 0 * x 1
  have hdisc_nn : 0 ≤ disc := by
    dsimp [disc, m]; nlinarith [mul_nonneg hb hc, mul_nonneg hx0 hx1,
      sq_nonneg ((a * x 0 - d * x 1) / 2)]
  constructor
  · intro hlt
    have hm_lt : m < 1 := by linarith [Real.sqrt_nonneg disc]
    have hsq : disc < (1 - m) ^ 2 := (Real.sqrt_lt' (sub_pos.mpr hm_lt)).mp (by linarith)
    exact ⟨by dsimp [m] at hm_lt; linarith, by dsimp [disc, m] at hsq; linarith⟩
  · rintro ⟨hm2, hlin⟩
    have hm_lt : m < 1 := by dsimp [m]; linarith
    have hsq : disc < (1 - m) ^ 2 := by dsimp [disc, m]; linarith
    linarith [(Real.sqrt_lt' (sub_pos.mpr hm_lt)).mpr hsq]

/-- **Homogeneous rank-1 `Fin 2` witness (Example 2(a))**: for `A = (3/2) 1 1^T` and `γ = 1`,
`stabilityBox A 1 = {x ∈ unitBox (Fin 2) | x 0 + x 1 < 2/3}`, its closure swaps `<` for `≤`, and
`maxSusceptibleSet A 1 = {x ∈ unitBox (Fin 2) | x 0 + x 1 = 2/3}`. -/
theorem exA_homogeneous :
    let A : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![3 / 2, 3 / 2], ![3 / 2, 3 / 2]]
    stabilityBox A 1 = {x ∈ unitBox (Fin 2) | x 0 + x 1 < 2 / 3} ∧
    closure (stabilityBox A 1) = {x ∈ unitBox (Fin 2) | x 0 + x 1 ≤ 2 / 3} ∧
    maxSusceptibleSet A 1 = {x ∈ unitBox (Fin 2) | x 0 + x 1 = 2 / 3} := by
  intro A
  have hbox : stabilityBox A 1 = {x ∈ unitBox (Fin 2) | x 0 + x 1 < 2 / 3} := by
    ext x; simp only [mem_stabilityBox, Set.mem_ofPred_eq]
    exact and_congr_right fun hx ↦ by
      rw [exA_perronRoot_lt_one_iff (a := 3 / 2) (b := 3 / 2) (c := 3 / 2) (d := 3 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hx 0).1 (hx 1).1]
      exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hcl : closure (stabilityBox A 1) = {x ∈ unitBox (Fin 2) | x 0 + x 1 ≤ 2 / 3} := by
    simpa [hbox, one_mul] using closure_unitBox_finTwo_linear_lt
      (a := 1) (b := 1) (c := 2 / 3) one_pos one_pos (by norm_num)
  refine ⟨hbox, hcl, ?_⟩; rw [maxSusceptibleSet_eq_argmax hcl]
  ext x; simp only [Set.mem_ofPred_eq, Fin.sum_univ_two]
  refine ⟨fun ⟨⟨hx, hle⟩, hmax⟩ ↦ ⟨hx, le_antisymm hle ?_⟩,
    fun ⟨hx, heq⟩ ↦ ⟨⟨hx, heq.le⟩, fun x' ⟨_, hle'⟩ ↦ by linarith⟩⟩
  have := hmax ![1 / 3, 1 / 3] ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  norm_num at this; exact this

/-- **Asymmetric rank-1 `Fin 2` witness (Example 2(b))**: for `A = [[1, 2], [1, 2]]` and
`γ = 1`, `stabilityBox A 1 = {x ∈ unitBox (Fin 2) | x 0 + 2 * x 1 < 1}`, its closure replaces `<`
by `≤`, and `maxSusceptibleSet A 1 = {![1, 0]}`. -/
theorem exA_asymmetric_rankOne :
    let A : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![1, 2], ![1, 2]]
    stabilityBox A 1 = {x ∈ unitBox (Fin 2) | x 0 + 2 * x 1 < 1} ∧
    closure (stabilityBox A 1) = {x ∈ unitBox (Fin 2) | x 0 + 2 * x 1 ≤ 1} ∧
    maxSusceptibleSet A 1 = {![1, 0]} := by
  intro A
  have hbox : stabilityBox A 1 = {x ∈ unitBox (Fin 2) | x 0 + 2 * x 1 < 1} := by
    ext x; simp only [mem_stabilityBox, Set.mem_ofPred_eq]
    exact and_congr_right fun hx ↦ by
      rw [exA_perronRoot_lt_one_iff (a := 1) (b := 2) (c := 1) (d := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hx 0).1 (hx 1).1]
      exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hcl : closure (stabilityBox A 1) = {x ∈ unitBox (Fin 2) | x 0 + 2 * x 1 ≤ 1} := by
    simpa [hbox, one_mul] using closure_unitBox_finTwo_linear_lt
      (a := 1) (b := 2) (c := 1) one_pos (by norm_num) one_pos
  refine ⟨hbox, hcl, ?_⟩; rw [maxSusceptibleSet_eq_argmax hcl]
  ext x; simp only [Set.mem_ofPred_eq, mem_singleton_iff, Fin.sum_univ_two]
  have h10_mem : ![1, 0] ∈ {y ∈ unitBox (Fin 2) | y 0 + 2 * y 1 ≤ 1} :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  constructor
  · rintro ⟨⟨hx, hle⟩, hmax⟩
    have hge : 1 ≤ x 0 + x 1 := by have := hmax ![1, 0] h10_mem; norm_num at this; exact this
    ext i; fin_cases i <;> simp <;> linarith [(hx 0).2, (hx 1).1]
  · rintro rfl; exact ⟨h10_mem, fun x' ⟨hx', hle'⟩ ↦ by norm_num; linarith [(hx' 1).1]⟩

/-- **Homophily convexity (Example 2(c))**: when `a, b, c, d ≥ 0` and `0 < a * d - b * c`,
`stabilityBox (fun _ ↦ !![a, b; c, d]) 1` is convex. -/
theorem exA_convex_of_det_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdet : 0 < a * d - b * c) :
    let A : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![a, b], ![c, d]]
    Convex ℝ (stabilityBox A 1) := by
  intro A; set Δ : ℝ := a * d - b * c
  have had_pos : 0 < a * d := lt_of_le_of_lt (mul_nonneg hb hc) (sub_pos.mp hdet)
  have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ by simp [← h] at had_pos
  have hd_pos : 0 < d := lt_of_le_of_ne hd fun h ↦ by simp [← h] at had_pos
  have hchar (x : Fin 2 → ℝ) (hx : x ∈ unitBox (Fin 2)) :
      x ∈ stabilityBox A 1 ↔
        Δ * x 0 < d ∧ Δ * x 1 < a ∧ b * c < (d - Δ * x 0) * (a - Δ * x 1) := by
    rw [mem_stabilityBox, and_iff_right hx,
      exA_perronRoot_lt_one_iff (a := a) (b := b) (c := c) (d := d) ha hb hc hd (hx 0).1 (hx 1).1]
    have hid : (d - Δ * x 0) * (a - Δ * x 1) =
        b * c + Δ * (1 - (a * x 0 + d * x 1 - Δ * x 0 * x 1)) := by dsimp [Δ]; ring
    constructor
    · rintro ⟨hm2, hlin⟩
      have hmul : b * c < (d - Δ * x 0) * (a - Δ * x 1) := by rw [hid]; nlinarith
      have hnot_both : ¬ (d ≤ Δ * x 0 ∧ a ≤ Δ * x 1) := fun ⟨h1, h2⟩ ↦ by
        have := mul_le_mul_of_nonneg_left h1 ha; have := mul_le_mul_of_nonneg_left h2 hd
        have := mul_lt_mul_of_pos_left hm2 hdet; dsimp [Δ] at *; linarith [mul_nonneg hb hc]
      by_cases h1 : d ≤ Δ * x 0
      · have : Δ * x 1 < a := lt_of_not_ge fun h ↦ hnot_both ⟨h1, h⟩
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (show d - Δ * x 0 ≤ 0 by linarith)
          (show 0 ≤ a - Δ * x 1 by linarith), mul_nonneg hb hc]
      · refine ⟨not_le.mp h1, ?_, hmul⟩
        by_contra h2ge
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d - Δ * x 0 by linarith)
          (show a - Δ * x 1 ≤ 0 by linarith), mul_nonneg hb hc]
    · rintro ⟨h1, h2, hmul⟩
      set u : ℝ := d - Δ * x 0; set v : ℝ := a - Δ * x 1
      have h2bc : 2 * (b * c) < a * u + d * v := by
        by_cases hbc0 : b * c = 0
        · rw [hbc0, mul_zero]; positivity
        · have hbc_pos : 0 < b * c := lt_of_le_of_ne (mul_nonneg hb hc) (Ne.symm hbc0)
          have := mul_lt_mul_of_pos_right hdet hbc_pos; dsimp [Δ] at this
          have h4 : (2 * (b * c)) ^ 2 < (a * u + d * v) ^ 2 := by
            nlinarith [mul_lt_mul_of_pos_left hmul had_pos, sq_nonneg (a * u - d * v)]
          nlinarith [add_pos (mul_pos ha_pos (show 0 < u by linarith))
            (mul_pos hd_pos (show 0 < v by linarith))]
      have hsub : Δ * (a * x 0 + d * x 1) = 2 * (a * d) - (a * u + d * v) := by
        dsimp [u, v, Δ]; ring
      exact ⟨lt_of_mul_lt_mul_left (by rw [hsub]; dsimp [Δ] at *; linarith) hdet.le,
        by nlinarith⟩
  intro x hx y hy t₁ t₂ ht₁ ht₂ ht
  have hz_box := convex_unitBox (Fin 2) hx.1 hy.1 ht₁ ht₂ ht
  obtain ⟨hx1, hx2, hx_mul⟩ := (hchar x hx.1).mp hx
  obtain ⟨hy1, hy2, hy_mul⟩ := (hchar y hy.1).mp hy
  have hcomb {p q r : ℝ} (hp : p < r) (hq : q < r) : t₁ * p + t₂ * q < r := by
    rcases eq_or_lt_of_le ht₁ with rfl | ht1p
    · simpa [show t₂ = 1 by linarith] using hq
    · have h1 := mul_lt_mul_of_pos_left hp ht1p
      have h2 := mul_le_mul_of_nonneg_left hq.le ht₂
      have h3 : t₁ * r + t₂ * r = r := by rw [← add_mul, ht, one_mul]
      linarith
  have hm := mul_pos_hyperbola_strict_convex (u₁ := d - Δ * x 0) (v₁ := a - Δ * x 1)
    (u₂ := d - Δ * y 0) (v₂ := a - Δ * y 1) (C := b * c)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (mul_nonneg hb hc) hx_mul hy_mul ht₁ ht₂ ht
  have haf (c k p q : ℝ) : c - k * (t₁ * p + t₂ * q) = t₁ * (c - k * p) + t₂ * (c - k * q) := by
    calc c - k * (t₁ * p + t₂ * q) = (t₁ + t₂) * c - k * (t₁ * p + t₂ * q) := by rw [ht, one_mul]
      _ = _ := by ring
  refine (hchar _ hz_box).mpr ⟨by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show Δ * (t₁ * x 0 + t₂ * y 0) = t₁ * (Δ * x 0) + t₂ * (Δ * y 0) by ring] using hcomb hx1 hy1,
    by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show Δ * (t₁ * x 1 + t₂ * y 1) = t₁ * (Δ * x 1) + t₂ * (Δ * y 1) by ring] using hcomb hx2 hy2,
    by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (haf d Δ (x 0) (y 0)),
      (haf a Δ (x 1) (y 1))] using hm⟩

/-- **Heterophily complement convexity (Example 2(d))**: when `a, b, c, d ≥ 0` and
`a * d - b * c < 0`, `unitBox (Fin 2) \ stabilityBox (fun _ ↦ !![a, b; c, d]) 1` is convex. -/
theorem exA_compl_convex_of_det_neg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hdet : a * d - b * c < 0) :
    let A : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![a, b], ![c, d]]
    Convex ℝ (unitBox (Fin 2) \ stabilityBox A 1) := by
  intro A; set κ : ℝ := b * c - a * d
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hchar (x : Fin 2 → ℝ) (hx : x ∈ unitBox (Fin 2)) :
      x ∈ unitBox (Fin 2) \ stabilityBox A 1 ↔ b * c ≤ (κ * x 0 + d) * (κ * x 1 + a) := by
    rw [Set.mem_sdiff, mem_stabilityBox, and_iff_right hx, not_and,
      imp_iff_not_or, or_iff_right (not_not.mpr hx),
      exA_perronRoot_lt_one_iff (a := a) (b := b) (c := c) (d := d) ha hb hc hd (hx 0).1 (hx 1).1,
      not_and_or, not_lt, not_lt]
    rw [show (κ * x 0 + d) * (κ * x 1 + a) =
      b * c + κ * ((a * x 0 + d * x 1 - (a * d - b * c) * x 0 * x 1) - 1) by dsimp [κ]; ring]
    exact ⟨fun h ↦ h.elim
      (fun _ ↦ by nlinarith [mul_nonneg (mul_nonneg hκ_pos.le (hx 0).1) (hx 1).1])
      (fun _ ↦ by nlinarith), fun _ ↦ Or.inr (by nlinarith)⟩
  intro x hx y hy t₁ t₂ ht₁ ht₂ ht
  have hz_box := convex_unitBox (Fin 2) hx.1 hy.1 ht₁ ht₂ ht
  have hm := mul_nonneg_hyperbola_convex (u₁ := κ * x 0 + d) (v₁ := κ * x 1 + a)
    (u₂ := κ * y 0 + d) (v₂ := κ * y 1 + a) (C := b * c)
    (add_nonneg (mul_nonneg hκ_pos.le (hx.1 0).1) hd)
    (add_nonneg (mul_nonneg hκ_pos.le (hx.1 1).1) ha)
    (add_nonneg (mul_nonneg hκ_pos.le (hy.1 0).1) hd)
    (add_nonneg (mul_nonneg hκ_pos.le (hy.1 1).1) ha)
    (mul_nonneg hb hc) ((hchar x hx.1).mp hx) ((hchar y hy.1).mp hy) ht₁ ht₂ ht
  have haf (c p q : ℝ) : κ * (t₁ * p + t₂ * q) + c = t₁ * (κ * p + c) + t₂ * (κ * q + c) := by
    calc κ * (t₁ * p + t₂ * q) + c = κ * (t₁ * p + t₂ * q) + (t₁ + t₂) * c := by rw [ht, one_mul]
      _ = _ := by ring
  exact (hchar _ hz_box).mpr (by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    (haf d (x 0) (y 0)), (haf a (x 1) (y 1))] using hm)

/-- Concrete Figure 1(c) witness (`a = 3, b = 2, c = 1, d = 2`): `stabilityBox A 1` is convex. -/
theorem exA_fig1c_convex :
    let A : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![3, 2], ![1, 2]]
    Convex ℝ (stabilityBox A 1) :=
  exA_convex_of_det_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete Figure 1(d) witness (`a = 1, b = 2, c = 3, d = 2`):
`unitBox (Fin 2) \ stabilityBox A 1` is convex. -/
theorem exA_fig1d_compl_convex :
    let A : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![1, 2], ![3, 2]]
    Convex ℝ (unitBox (Fin 2) \ stabilityBox A 1) :=
  exA_compl_convex_of_det_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma perronRoot_scaledMatrix_rowConst {ι : Type*} [Fintype ι]
    {x f : ι → ℝ} (hx : x ∈ unitBox ι) (hf : ∀ i, 0 ≤ f i) :
    Matrix.perronRoot (scaledMatrix x (Matrix.of fun i _ ↦ f i)) = ∑ i, x i * f i := by
  have heq : scaledMatrix x (Matrix.of fun i _ ↦ f i) =
      Matrix.vecMulVec (fun i ↦ x i * f i) (fun _ ↦ 1) := by
    ext i j; simp [scaledMatrix_apply, Matrix.vecMulVec_apply]
  rw [heq, perronRoot_vecMulVec (fun i ↦ mul_nonneg (hx i).1 (hf i)) (fun _ ↦ zero_le_one)]; simp

/-- Local behavioral-feedback interaction matrix `A_{ij}(x, y) = (1 + x_i) / (1 + α y_j)`. -/
noncomputable def exBMatrix (ι : Type*) (α : ℝ) : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ :=
  feedbackMatrix (fun _ s ↦ 1 + s) α

theorem exBMatrix_def (ι : Type*) (α : ℝ) :
    exBMatrix ι α = feedbackMatrix (fun _ s ↦ 1 + s) α := rfl

@[simp, grind =]
theorem exBMatrix_apply (ι : Type*) (α : ℝ) (z : (ι → ℝ) × (ι → ℝ)) (i j : ι) :
    exBMatrix ι α z i j = (1 + z.1 i) / (1 + α * z.2 j) := rfl

theorem exBMatrix_nonneg {ι : Type*} {α : ℝ} (hα : 0 ≤ α) :
    ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ exBMatrix ι α z i j :=
  feedbackMatrix_nonneg (fun _ _ hs ↦ by linarith [hs.1]) hα

theorem contDiffOn_exBMatrix {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α) :
    ContDiffOn ℝ 1 (exBMatrix ι α) (unitCube ι) :=
  contDiffOn_feedbackMatrix (fun _ ↦ contDiffOn_const.add contDiffOn_id) hα

/-- **Rank-1 Perron root for `exBMatrix`**: for `x ∈ unitBox ι`,
`perronRoot ([x] exBMatrix ι α (x, 0)) = ∑ i, x i * (1 + x i)`. -/
theorem exB_perronRoot_eq {ι : Type*} [Fintype ι] (α : ℝ) {x : ι → ℝ} (hx : x ∈ unitBox ι) :
    Matrix.perronRoot (scaledMatrix x (exBMatrix ι α (x, 0))) = ∑ i, x i * (1 + x i) := by
  have heq : scaledMatrix x (exBMatrix ι α (x, 0)) =
      scaledMatrix x (Matrix.of fun i _ ↦ 1 + x i) := by
    ext i j; simp [scaledMatrix_apply, exBMatrix_apply]
  rw [heq]; exact perronRoot_scaledMatrix_rowConst hx fun i ↦ by linarith [(hx i).1]

/-- **Convexity of the stability region for `exBMatrix`**: `stabilityBox (exBMatrix ι α) γ` is
convex for every `ι`, `α`, and `γ`. -/
theorem exB_stabilityBox_convex {ι : Type*} [Fintype ι] (α γ : ℝ) :
    Convex ℝ (stabilityBox (exBMatrix ι α) γ) := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ ht
  refine ⟨convex_unitBox ι hx.1 hy.1 ht₁ ht₂ ht, ?_⟩
  rw [exB_perronRoot_eq α (convex_unitBox ι hx.1 hy.1 ht₁ ht₂ ht)]
  have hlin : ∑ i, (t₁ * x i + t₂ * y i) = t₁ * ∑ i, x i + t₂ * ∑ i, y i := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq := sum_sq_convex_combo (x := x) (y := y) ht₁ ht₂ ht
  have hsplit (u : ι → ℝ) : ∑ i, u i * (1 + u i) = ∑ i, u i + ∑ i, u i ^ 2 := by
    simp [mul_add, mul_one, ← sq, Finset.sum_add_distrib]
  have hcomb : ∑ i, (t₁ • x + t₂ • y) i * (1 + (t₁ • x + t₂ • y) i) ≤
      t₁ * ∑ i, x i * (1 + x i) + t₂ * ∑ i, y i * (1 + y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsplit]; linarith [hlin, hsq]
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · simpa [show t₂ = 1 by linarith, exB_perronRoot_eq α hy.1] using hy.2
  · rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
    · simpa [show t₁ = 1 by linarith, exB_perronRoot_eq α hx.1] using hx.2
    · have hx_lt : ∑ i, x i * (1 + x i) < γ := by simpa [exB_perronRoot_eq α hx.1] using hx.2
      have hy_lt : ∑ i, y i * (1 + y i) < γ := by simpa [exB_perronRoot_eq α hy.1] using hy.2
      linarith [add_lt_add (mul_lt_mul_of_pos_left hx_lt ht₁_pos)
        (mul_lt_mul_of_pos_left hy_lt ht₂_pos),
        show t₁ * γ + t₂ * γ = γ by rw [← add_mul, ht, one_mul]]

/-- **Symmetric optimal equilibrium for two-node `exBMatrix`**: for `n = 2` (`Fin 2`) and `γ = 1`,
`maxSusceptibleSet (exBMatrix (Fin 2) α) 1` is the singleton `{fun _ ↦ (√3 - 1) / 2}`. -/
theorem exB_finTwo_maxSusceptibleSet (α : ℝ) :
    maxSusceptibleSet (exBMatrix (Fin 2) α) 1 = {fun _ ↦ (Real.sqrt 3 - 1) / 2} := by
  have hbox : stabilityBox (exBMatrix (Fin 2) α) 1 =
      {x ∈ unitBox (Fin 2) | x 0 * (1 + x 0) + x 1 * (1 + x 1) < 1} := by
    ext x; simp only [mem_stabilityBox, Set.mem_ofPred_eq]
    exact and_congr_right fun hx ↦ by rw [exB_perronRoot_eq α hx, Fin.sum_univ_two]
  have hcl : closure (stabilityBox (exBMatrix (Fin 2) α) 1) =
      {x ∈ unitBox (Fin 2) | x 0 * (1 + x 0) + x 1 * (1 + x 1) ≤ 1} := by
    rw [hbox]; refine closure_unitBox_sublevel_eq
      (((continuous_apply 0).mul (continuous_const.add (continuous_apply 0))).add
        ((continuous_apply 1).mul (continuous_const.add (continuous_apply 1)))).continuousOn
      (by norm_num) fun x hx _ hx0 t ⟨ht0, ht1⟩ ↦ ?_
    have hpos : 0 < x 0 * (1 + x 0) + x 1 * (1 + x 1) := by
      by_contra hle
      exact hx0 (funext fun i ↦ by fin_cases i <;> simp <;> nlinarith [(hx 0).1, (hx 1).1])
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ht0.le (sq_nonneg (x 0))) (sub_nonneg.mpr ht1.le),
      mul_nonneg (mul_nonneg ht0.le (sq_nonneg (x 1))) (sub_nonneg.mpr ht1.le)]
  rw [maxSusceptibleSet_eq_argmax hcl]
  let s : ℝ := (Real.sqrt 3 - 1) / 2
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h3 : Real.sqrt 3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_vec : (fun _ : Fin 2 ↦ s) ∈
      {x ∈ unitBox (Fin 2) | x 0 * (1 + x 0) + x 1 * (1 + x 1) ≤ 1} :=
    ⟨fun _ ↦ ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, by dsimp [s]; nlinarith [hs_sq]⟩
  have hsum_le : ∀ y : Fin 2 → ℝ, y ∈ unitBox (Fin 2) →
      y 0 * (1 + y 0) + y 1 * (1 + y 1) ≤ 1 → y 0 + y 1 ≤ Real.sqrt 3 - 1 := fun y hy _ ↦ by
    have hsq3 : (y 0 + y 1 + 1) ^ 2 ≤ 3 := by
      nlinarith [show (y 0 + y 1 + 1) ^ 2 =
        2 * (y 0 * (1 + y 0) + y 1 * (1 + y 1)) - (y 0 - y 1) ^ 2 + 1 by ring,
        sq_nonneg (y 0 - y 1)]
    linarith [show y 0 + y 1 + 1 ≤ Real.sqrt 3 from by
      simpa [Real.sqrt_sq (by linarith [(hy 0).1, (hy 1).1] : 0 ≤ y 0 + y 1 + 1)] using
        Real.sqrt_le_sqrt hsq3]
  ext x; simp only [Set.mem_ofPred_eq, mem_singleton_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨hx, hle⟩, hmax⟩
    have hge : Real.sqrt 3 - 1 ≤ x 0 + x 1 := by
      have := hmax (fun _ ↦ s) hs_vec; dsimp [s] at this; linarith
    have hdiff0 : x 0 = x 1 := by
      nlinarith [show Real.sqrt 3 ≤ x 0 + x 1 + 1 by linarith, hs_sq, Real.sqrt_nonneg 3,
        show (x 0 + x 1 + 1) ^ 2 =
          2 * (x 0 * (1 + x 0) + x 1 * (1 + x 1)) - (x 0 - x 1) ^ 2 + 1 by ring,
        sq_nonneg (x 0 - x 1)]
    have hx_sum : x 0 + x 1 = Real.sqrt 3 - 1 := le_antisymm (hsum_le x hx hle) hge
    ext i; fin_cases i <;> simp <;> linarith
  · rintro rfl; exact ⟨hs_vec, fun y ⟨hy, hyle⟩ ↦ by dsimp [s]; linarith [hsum_le y hy hyle]⟩

/-- Nonlocal pandemic-fatigue interaction matrix `A_{ij}(x, y) = (2 - x_i) / (1 + ∑_k y_k)`. -/
noncomputable def exCMatrix (ι : Type*) [Fintype ι] (z : (ι → ℝ) × (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i _ ↦ (2 - z.1 i) / (1 + ∑ k, z.2 k)

theorem exCMatrix_def (ι : Type*) [Fintype ι] (z : (ι → ℝ) × (ι → ℝ)) :
    exCMatrix ι z = Matrix.of fun i _ ↦ (2 - z.1 i) / (1 + ∑ k, z.2 k) := rfl

@[simp, grind =]
theorem exCMatrix_apply {ι : Type*} [Fintype ι] (z : (ι → ℝ) × (ι → ℝ)) (i j : ι) :
    exCMatrix ι z i j = (2 - z.1 i) / (1 + ∑ k, z.2 k) := rfl

theorem exCMatrix_nonneg {ι : Type*} [Fintype ι] :
    ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ exCMatrix ι z i j := fun z hz i _ ↦
  div_nonneg (by linarith [(hz.1 i).2])
    (by linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ (hz.2 k).1])

theorem contDiffOn_exCMatrix {ι : Type*} [Fintype ι] :
    ContDiffOn ℝ 1 (exCMatrix ι) (unitCube ι) := by
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun _ ↦ ?_
  have hnum : ContDiffOn ℝ 1 (fun z : (ι → ℝ) × (ι → ℝ) ↦ 2 - z.1 i) (unitCube ι) :=
    contDiffOn_const.sub ((contDiffOn_pi.mp contDiffOn_fst) i)
  have hden : ContDiffOn ℝ 1 (fun z : (ι → ℝ) × (ι → ℝ) ↦ 1 + ∑ k, z.2 k) (unitCube ι) :=
    contDiffOn_const.add (ContDiffOn.sum fun k _ ↦ (contDiffOn_pi.mp contDiffOn_snd) k)
  exact hnum.div hden fun z hz ↦ by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ (hz.2 k).1]

/-- **Rank-1 Perron root for `exCMatrix`**: for `x ∈ unitBox ι`,
`perronRoot ([x] exCMatrix ι (x, 0)) = ∑ i, x i * (2 - x i)`. -/
theorem exC_perronRoot_eq {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ∈ unitBox ι) :
    Matrix.perronRoot (scaledMatrix x (exCMatrix ι (x, 0))) = ∑ i, x i * (2 - x i) := by
  have heq : scaledMatrix x (exCMatrix ι (x, 0)) =
      scaledMatrix x (Matrix.of fun i _ ↦ 2 - x i) := by
    ext i j; simp [scaledMatrix_apply, exCMatrix_apply]
  rw [heq]; exact perronRoot_scaledMatrix_rowConst hx fun i ↦ by linarith [(hx i).2]

/-- **Convexity of the instability complement for `exCMatrix`**:
`unitBox ι \ stabilityBox (exCMatrix ι) γ` is convex for every `ι` and `γ`. -/
theorem exC_compl_stabilityBox_convex (ι : Type*) [Fintype ι] (γ : ℝ) :
    Convex ℝ (unitBox ι \ stabilityBox (exCMatrix ι) γ) := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ ht
  have hz_box := convex_unitBox ι hx.1 hy.1 ht₁ ht₂ ht
  refine ⟨hz_box, fun hstab ↦ ?_⟩
  have hge : ∀ u ∈ unitBox ι \ stabilityBox (exCMatrix ι) γ, γ ≤ ∑ i, u i * (2 - u i) :=
    fun u hu ↦ by
      have hnot : ¬ Matrix.perronRoot (scaledMatrix u (exCMatrix ι (u, 0))) < γ :=
        fun h ↦ hu.2 ⟨hu.1, h⟩
      rwa [exC_perronRoot_eq hu.1, not_lt] at hnot
  have hx_ge := hge x hx; have hy_ge := hge y hy
  have hz_lt : ∑ i, (t₁ • x + t₂ • y) i * (2 - (t₁ • x + t₂ • y) i) < γ := by
    simpa [exC_perronRoot_eq hz_box] using hstab.2
  have hsplit (u : ι → ℝ) : ∑ i, u i * (2 - u i) = 2 * ∑ i, u i - ∑ i, u i ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin : ∑ i, (t₁ * x i + t₂ * y i) = t₁ * ∑ i, x i + t₂ * ∑ i, y i := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq := sum_sq_convex_combo (x := x) (y := y) ht₁ ht₂ ht
  have hx' := mul_le_mul_of_nonneg_left hx_ge ht₁; have hy' := mul_le_mul_of_nonneg_left hy_ge ht₂
  rw [hsplit] at hx' hy'
  have hsum_ge : γ ≤ ∑ i, (t₁ • x + t₂ • y) i * (2 - (t₁ • x + t₂ • y) i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsplit]
    linarith [show t₁ * γ + t₂ * γ = γ by rw [← add_mul, ht, one_mul]]
  linarith

/-- **Asymmetric optimal equilibria for two-node `exCMatrix` (Example 4)**: for `n = 2`
(`Fin 2`) and `γ = 1`, `maxSusceptibleSet (exCMatrix (Fin 2)) 1 = {![1, 0], ![0, 1]}`. -/
theorem exC_finTwo_maxSusceptibleSet :
    maxSusceptibleSet (exCMatrix (Fin 2)) 1 = {![1, 0], ![0, 1]} := by
  have hbox : stabilityBox (exCMatrix (Fin 2)) 1 =
      {x ∈ unitBox (Fin 2) | x 0 * (2 - x 0) + x 1 * (2 - x 1) < 1} := by
    ext x; simp only [mem_stabilityBox, Set.mem_ofPred_eq]
    exact and_congr_right fun hx ↦ by rw [exC_perronRoot_eq hx, Fin.sum_univ_two]
  have hcl : closure (stabilityBox (exCMatrix (Fin 2)) 1) =
      {x ∈ unitBox (Fin 2) | x 0 * (2 - x 0) + x 1 * (2 - x 1) ≤ 1} := by
    rw [hbox]; refine closure_unitBox_sublevel_eq
      (((continuous_apply 0).mul (continuous_const.sub (continuous_apply 0))).add
        ((continuous_apply 1).mul (continuous_const.sub (continuous_apply 1)))).continuousOn
      (by norm_num) fun x hx _ hx0 t ⟨ht0, ht1⟩ ↦ ?_
    have hlt : ∀ s ∈ Icc (0 : ℝ) 1, 0 < s → t * s * (2 - t * s) < s * (2 - s) := fun s hs hs0 ↦ by
      nlinarith [mul_pos (sub_pos.mpr ht1) hs0,
        mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ 1 + t) hs.2]
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases (hx 0).1.eq_or_lt with h0 | hx0_pos
    · have hx1_pos : 0 < x 1 := (hx 1).1.lt_of_ne fun h1 ↦ hx0 (funext fun i ↦ by
        fin_cases i <;> [exact h0.symm; exact h1.symm])
      have h0le : t * x 0 * (2 - t * x 0) ≤ x 0 * (2 - x 0) := by rw [← h0]; simp
      linarith [hlt (x 1) (hx 1) hx1_pos]
    · have h1le : t * x 1 * (2 - t * x 1) ≤ x 1 * (2 - x 1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (hx 1).1,
          mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ 1 + t) (hx 1).2]
      linarith [hlt (x 0) (hx 0) hx0_pos]
  rw [maxSusceptibleSet_eq_argmax hcl]
  have hmem : ∀ a b : ℝ, (a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1) →
      ![a, b] ∈ {x ∈ unitBox (Fin 2) | x 0 * (2 - x 0) + x 1 * (2 - x 1) ≤ 1} := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  ext x; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨hx, hle⟩, hmax⟩
    have hx0 := hx 0; have hx1 := hx 1
    have hge : 1 ≤ x 0 + x 1 := by
      have := hmax ![1, 0] (hmem 1 0 (Or.inl ⟨rfl, rfl⟩)); norm_num at this; exact this
    rcases mul_eq_zero.mp (by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2] :
        x 0 * (1 - x 0) = 0) with hx00 | hx01
    · right; ext i; fin_cases i <;> simp <;> linarith [hx0.1, hx1.1, hx1.2]
    · left; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · linarith
      · by_contra h1
        have hpos : 0 < x 1 * (2 - x 1) :=
          mul_pos (lt_of_le_of_ne hx1.1 (Ne.symm h1)) (by linarith [hx1.2])
        nlinarith
  · rintro (rfl | rfl)
    · exact ⟨hmem 1 0 (Or.inl ⟨rfl, rfl⟩), fun y ⟨hy, _⟩ ↦ by
        norm_num; nlinarith [(hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2]⟩
    · exact ⟨hmem 0 1 (Or.inr ⟨rfl, rfl⟩), fun y ⟨hy, _⟩ ↦ by
        norm_num; nlinarith [(hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2]⟩

end Papers.arxiv_2507_03852
