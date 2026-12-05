module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.SpectralMeasures

/-!
# Equivalence of Indeterminacy and Non-Essential Self-Adjointness

This module proves the full equivalence (`besz10.tex:99-100`) between indeterminacy of the moment
problem (`IsIndeterminate a b`), failure of essential self-adjointness of
`minimalHalfLineJacobi a b`, and square-summability of `(p_n(i))` in $\ell^2(\mathbb{N})$:

1. From `hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2`, deduce
   `hqI : Memℓp (fun n ↦ aeval Complex.I (secondKindPoly a b n)) 2` via Bessel's inequality and
   the divided-difference formula `secondKindPoly_aeval_eq_integral_div`.
2. Construct two distinct von Neumann self-adjoint extensions $S_+, S_-$ of `jacobiClosure a b`
   with domains $D(T) \oplus \mathbb{C}(p_+ \pm p_-)$, show their spectral measures at $e_0$ lie in
   `momentSet a b` (`diag_e0_mem_momentSet_of_jacobiClosure_le_of_isSelfAdjoint`), and prove they
   are distinct via `resolvent_single_of_jacobiClosure_le_of_isSelfAdjoint`.
3. Deduce `isIndeterminate_of_memℓp_orthoPoly_I`,
   `isIndeterminate_iff_not_isEssentiallySelfAdjoint`, and `memℓp_orthoPoly_I_iff_isIndeterminate`.

## Main declarations

* `Papers.arxiv_2510_04690.memℓp_secondKindPoly_of_memℓp_orthoPoly_at`:
  $p_n(z) \in \ell^2 \implies q_n(z) \in \ell^2$ for nonreal $z$.
* `Papers.arxiv_2510_04690.isIndeterminate_of_memℓp_orthoPoly_I`: $(p_n(i)) \in \ell^2 \implies
  \mathrm{IsIndeterminate}\,a\,b$.
* `Papers.arxiv_2510_04690.isIndeterminate_iff_not_isEssentiallySelfAdjoint`: full equivalence
  (`besz10.tex:99-100`).
* `Papers.arxiv_2510_04690.memℓp_orthoPoly_I_iff_isIndeterminate`: $(p_n(i)) \in \ell^2 \iff
  \mathrm{IsIndeterminate}\,a\,b$.

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 1 (`besz10.tex:99-100`): full equivalence `IsIndeterminate ↔ ¬ IsEssentiallySelfAdjoint`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter TauCeti.ProjValMeasure
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Square-Summability of $q_n(z)$ from $p_n(z)$ off $\mathbb{R}$ -/

/-- If $(p_n(z)) \in \ell^2$ at some nonreal $z \in \mathbb{C} \setminus \mathbb{R}$, then
$(q_n(z)) \in \ell^2$ as well. -/
theorem memℓp_secondKindPoly_of_memℓp_orthoPoly_at {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {z : ℂ} (hz : z.im ≠ 0) (hp : Memℓp (fun n ↦ aeval z (orthoPoly a b n)) 2) :
    Memℓp (fun n ↦ aeval z (secondKindPoly a b n)) 2 := by
  obtain ⟨μ, hμ⟩ := momentSet_nonempty b ha
  have _ : IsFiniteMeasure μ := (mem_momentSet_iff.mp hμ).isFiniteMeasure
  let f : ℝ → ℂ := fun x ↦ (z - (x : ℂ))⁻¹
  have hf_cont : Continuous f :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ fun x h ↦
      hz (by simpa using congrArg Complex.im h)
  have hf_bound : ∀ x : ℝ, ‖f x‖ ≤ |z.im|⁻¹ := fun x ↦ by
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.mpr hz) (by simpa using Complex.abs_im_le_norm (z - (x : ℂ)))
  have hf_mem : MemLp f 2 μ :=
    MemLp.of_bound hf_cont.measurable.aestronglyMeasurable |z.im|⁻¹ (Eventually.of_forall hf_bound)
  let fLp : Lp ℂ 2 μ := hf_mem.toLp f
  let c₀ : ℂ := ∫ x : ℝ, f x ∂μ
  let g : ℕ → ℂ := fun n ↦ ⟪polyIsometry ha hμ (lp.single 2 n (1 : ℂ)), fLp⟫_ℂ
  have horth : Orthonormal ℂ (fun n : ℕ ↦ polyIsometry ha hμ (lp.single 2 n (1 : ℂ))) := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [(polyIsometry ha hμ).inner_map_map, lp.inner_single_left]
    split_ifs with hmn
    · subst hmn; simp
    · simp [hmn]
  have hg_sum : Summable (fun n ↦ ‖g n‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖fLp‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    exact horth.sum_inner_products_le fLp
  have hg_mem : Memℓp g 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa using hg_sum
  have hsub : (fun n ↦ aeval z (secondKindPoly a b n)) =
      fun n ↦ c₀ * aeval z (orthoPoly a b n) - g n := by
    ext n
    have hq := secondKindPoly_aeval_eq_integral_div ha hμ n hz
    have hsplit : (fun x : ℝ ↦ (aeval z (orthoPoly a b n) -
        (((orthoPoly a b n).eval x : ℝ) : ℂ)) / (z - (x : ℂ))) =
        fun x : ℝ ↦ aeval z (orthoPoly a b n) * f x -
          (((orthoPoly a b n).eval x : ℝ) : ℂ) * f x := by
      ext x; simp only [f, div_eq_mul_inv, sub_mul]
    have hInt1 : Integrable (fun x : ℝ ↦ aeval z (orthoPoly a b n) * f x) μ :=
      (hf_mem.integrable one_le_two).const_mul _
    have hInt2 : Integrable (fun x : ℝ ↦ (((orthoPoly a b n).eval x : ℝ) : ℂ) * f x) μ := by
      have hp_int := (integral_eval_eq_favardFunctional_of_mem_momentSet hμ
        (orthoPoly a b n * orthoPoly a b n)).1
      have hp_mem : MemLp (fun x : ℝ ↦ (((orthoPoly a b n).eval x : ℝ) : ℂ)) 2 μ := by
        refine (memLp_two_iff_integrable_sq_norm
          ((Complex.continuous_ofReal.comp
            (orthoPoly a b n).continuous).measurable).aestronglyMeasurable).mpr ?_
        refine hp_int.congr (Eventually.of_forall fun x ↦ ?_)
        change (orthoPoly a b n * orthoPoly a b n).eval x =
          ‖(((orthoPoly a b n).eval x : ℝ) : ℂ)‖ ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, eval_mul, sq]
      exact (hp_mem.integrable_mul hf_mem).congr (Eventually.of_forall fun x ↦ by
        simp only [Pi.mul_apply])
    have hg_eq : g n = ∫ x : ℝ, (((orthoPoly a b n).eval x : ℝ) : ℂ) * f x ∂μ := by
      dsimp only [g]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [polyIsometry_single_ae ha hμ n, hf_mem.coeFn_toLp] with x hpx hfx
      rw [hpx, hfx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [hq, hsplit, integral_sub hInt1 hInt2, integral_const_mul, mul_comm (aeval z _), hg_eq]
  rw [hsub]
  have hp_smul : Memℓp (c₀ • fun n ↦ aeval z (orthoPoly a b n)) 2 := hp.const_smul c₀
  exact hp_smul.sub hg_mem

/-! ### von Neumann Self-Adjoint Extensions from $(p_n(i)) \in \ell^2$ -/

private def pPlusVec (a b : ℕ → ℝ)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) : ℓ² :=
  ⟨fun n ↦ aeval Complex.I (orthoPoly a b n), hpI⟩

private def pMinusVec (a b : ℕ → ℝ)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) : ℓ² :=
  conjVec (pPlusVec a b hpI)

private lemma pPlusVec_apply (a b : ℕ → ℝ)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (n : ℕ) :
    pPlusVec a b hpI n = aeval Complex.I (orthoPoly a b n) := rfl

private lemma pMinusVec_apply (a b : ℕ → ℝ)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (n : ℕ) :
    pMinusVec a b hpI n = aeval (-Complex.I) (orthoPoly a b n) := by
  dsimp only [pMinusVec]
  rw [conjVec_apply, pPlusVec_apply]
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]

private lemma pPlusVec_mem_deficiencyPlus {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    pPlusVec a b hpI ∈ (jacobiClosure a b).deficiencyPlus := by
  rw [LinearPMap.deficiencyPlus_def, mem_deficiencySubspace_jacobiClosure_iff]
  intro n
  exact halfLineFormalDiff_orthoPoly b (fun k ↦ (ha k).ne') Complex.I n

private lemma pMinusVec_mem_deficiencyMinus {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    pMinusVec a b hpI ∈ (jacobiClosure a b).deficiencyMinus :=
  (conjVec_mem_deficiencyMinus_iff a b (pPlusVec a b hpI)).mp (pPlusVec_mem_deficiencyPlus ha hpI)

private lemma pPlusVec_mem_adjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    pPlusVec a b hpI ∈ (jacobiClosure a b)†.domain :=
  (jacobiClosure a b).deficiencyPlus_le_adjoint_domain (pPlusVec_mem_deficiencyPlus ha hpI)

private lemma pMinusVec_mem_adjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    pMinusVec a b hpI ∈ (jacobiClosure a b)†.domain :=
  (jacobiClosure a b).deficiencyMinus_le_adjoint_domain (pMinusVec_mem_deficiencyMinus ha hpI)

private lemma adjoint_pPlusVec {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    (jacobiClosure a b)† ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ =
      Complex.I • pPlusVec a b hpI := by
  obtain ⟨_, h⟩ := (LinearPMap.mem_deficiencyPlus_iff _ _).mp (pPlusVec_mem_deficiencyPlus ha hpI)
  exact h

private lemma adjoint_pMinusVec {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    (jacobiClosure a b)† ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ =
      (-Complex.I) • pMinusVec a b hpI := by
  obtain ⟨_, h⟩ :=
    (LinearPMap.mem_deficiencyMinus_iff _ _).mp (pMinusVec_mem_deficiencyMinus ha hpI)
  exact h

private lemma one_le_norm_pPlusVec (a b : ℕ → ℝ)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    1 ≤ ‖pPlusVec a b hpI‖ := by
  have h0 : ‖pPlusVec a b hpI 0‖ ≤ ‖pPlusVec a b hpI‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (pPlusVec a b hpI) 0
  simpa [pPlusVec_apply, orthoPoly_zero] using h0

private lemma norm_pMinusVec (a b : ℕ → ℝ)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    ‖pMinusVec a b hpI‖ = ‖pPlusVec a b hpI‖ :=
  norm_conjVec (pPlusVec a b hpI)

private lemma sympForm_pPlus_pPlus {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    sympForm a b ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩
      ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ =
      -(2 * Complex.I) * ((‖pPlusVec a b hpI‖ ^ 2 : ℝ) : ℂ) := by
  rw [sympForm_def, adjoint_pPlusVec ha hpI, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.conj_I, Complex.coe_algebraMap]
  push_cast
  ring

private lemma sympForm_pMinus_pMinus {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    sympForm a b ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩
      ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ =
      (2 * Complex.I) * ((‖pPlusVec a b hpI‖ ^ 2 : ℝ) : ℂ) := by
  rw [sympForm_def, adjoint_pMinusVec ha hpI, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_pMinusVec]
  simp only [map_neg, Complex.conj_I, neg_neg, Complex.coe_algebraMap]
  push_cast
  ring

private lemma sympForm_pPlus_pMinus {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    sympForm a b ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩
      ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ = 0 := by
  rw [sympForm_def, adjoint_pPlusVec ha hpI, adjoint_pMinusVec ha hpI, inner_smul_left,
    inner_smul_right]
  simp only [Complex.conj_I, sub_self]

private lemma sympForm_pMinus_pPlus {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    sympForm a b ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩
      ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ = 0 := by
  rw [sympForm_conj_symm, sympForm_pPlus_pMinus ha hpI, star_zero, neg_zero]

private def vNSeed (a b : ℕ → ℝ) (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2)
    (s : Bool) : ℓ² :=
  if s then pPlusVec a b hpI + pMinusVec a b hpI else pPlusVec a b hpI - pMinusVec a b hpI

private lemma vNSeed_mem_adjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (s : Bool) :
    vNSeed a b hpI s ∈ (jacobiClosure a b)†.domain := by
  cases s
  · exact (jacobiClosure a b)†.domain.sub_mem (pPlusVec_mem_adjoint ha hpI)
      (pMinusVec_mem_adjoint ha hpI)
  · exact (jacobiClosure a b)†.domain.add_mem (pPlusVec_mem_adjoint ha hpI)
      (pMinusVec_mem_adjoint ha hpI)

private lemma sympForm_vNSeed_self {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (s : Bool) :
    sympForm a b ⟨vNSeed a b hpI s, vNSeed_mem_adjoint ha hpI s⟩
      ⟨vNSeed a b hpI s, vNSeed_mem_adjoint ha hpI s⟩ = 0 := by
  cases s
  · have hmk : (⟨vNSeed a b hpI false, vNSeed_mem_adjoint ha hpI false⟩ :
        (jacobiClosure a b)†.domain) =
        ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ +
          (-1 : ℂ) • ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ := by
      ext n; simp [vNSeed, sub_eq_add_neg]
    rw [hmk]
    simp only [sympForm_add_left, sympForm_add_right, sympForm_smul_left, sympForm_smul_right,
      sympForm_pPlus_pPlus ha hpI, sympForm_pPlus_pMinus ha hpI,
      sympForm_pMinus_pPlus ha hpI, sympForm_pMinus_pMinus ha hpI, star_neg, star_one]
    ring
  · have hmk : (⟨vNSeed a b hpI true, vNSeed_mem_adjoint ha hpI true⟩ :
        (jacobiClosure a b)†.domain) =
        ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ +
          ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ := rfl
    rw [hmk, sympForm_add_left, sympForm_add_right, sympForm_add_right,
      sympForm_pPlus_pPlus ha hpI, sympForm_pPlus_pMinus ha hpI,
      sympForm_pMinus_pPlus ha hpI, sympForm_pMinus_pMinus ha hpI]
    ring

private def vNDomain (a b : ℕ → ℝ) (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2)
    (s : Bool) : Submodule ℂ ℓ² :=
  (jacobiClosure a b).domain ⊔ Submodule.span ℂ {vNSeed a b hpI s}

private lemma vNDomain_le_adjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (s : Bool) :
    vNDomain a b hpI s ≤ (jacobiClosure a b)†.domain :=
  sup_le ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).1
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vNSeed_mem_adjoint ha hpI s)))

private def vNExt {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (s : Bool) : ℓ² →ₗ.[ℂ] ℓ² where
  domain := vNDomain a b hpI s
  toFun :=
    { toFun := fun x ↦ (jacobiClosure a b)† ⟨x.1, vNDomain_le_adjoint ha hpI s x.2⟩
      map_add' := fun x y ↦ by
        change (jacobiClosure a b)†
          (⟨x.1, vNDomain_le_adjoint ha hpI s x.2⟩ +
            ⟨y.1, vNDomain_le_adjoint ha hpI s y.2⟩) = _
        rw [LinearPMap.map_add]
      map_smul' := fun c x ↦ by
        change (jacobiClosure a b)† (c • ⟨x.1, vNDomain_le_adjoint ha hpI s x.2⟩) = _
        rw [LinearPMap.map_smul, RingHom.id_apply] }

private lemma jacobiClosure_le_vNExt {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (s : Bool) :
    jacobiClosure a b ≤ vNExt ha hpI s := by
  refine ⟨fun _ hx ↦ Submodule.mem_sup_left hx, fun x y hxy ↦ ?_⟩
  have hle := (jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)
  exact hle.2 (y := ⟨(y : ℓ²), _⟩) hxy

private lemma dense_vNExt_domain {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (s : Bool) :
    Dense ((vNExt ha hpI s).domain : Set ℓ²) :=
  (dense_jacobiClosure_domain a b).mono (jacobiClosure_le_vNExt ha hpI s).1

private lemma isFormalAdjoint_vNExt {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (s : Bool) :
    (vNExt ha hpI s).IsFormalAdjoint (vNExt ha hpI s) := by
  intro x y
  obtain ⟨x₀, hx₀, xs, hxs, hxe⟩ := Submodule.mem_sup.mp x.2
  obtain ⟨y₀, hy₀, ys, hys, hye⟩ := Submodule.mem_sup.mp y.2
  obtain ⟨cx, rfl⟩ := Submodule.mem_span_singleton.mp hxs
  obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hys
  have hx₀' :=
    ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).1 hx₀
  have hy₀' :=
    ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).1 hy₀
  have hs := vNSeed_mem_adjoint ha hpI s
  have hmx : (⟨x.1, vNDomain_le_adjoint ha hpI s x.2⟩ : (jacobiClosure a b)†.domain) =
      ⟨x₀, hx₀'⟩ + cx • ⟨vNSeed a b hpI s, hs⟩ := Subtype.ext hxe.symm
  have hmy : (⟨y.1, vNDomain_le_adjoint ha hpI s y.2⟩ : (jacobiClosure a b)†.domain) =
      ⟨y₀, hy₀'⟩ + cy • ⟨vNSeed a b hpI s, hs⟩ := Subtype.ext hye.symm
  have h00 : sympForm a b ⟨x₀, hx₀'⟩ ⟨y₀, hy₀'⟩ = 0 := by
    simpa only [Subtype.mk.injEq] using sympForm_eq_zero_of_mem_domain a b hy₀ ⟨x₀, hx₀'⟩
  have h0s : sympForm a b ⟨x₀, hx₀'⟩ ⟨vNSeed a b hpI s, hs⟩ = 0 := by
    rw [sympForm_conj_symm]
    have h' : sympForm a b ⟨vNSeed a b hpI s, hs⟩ ⟨x₀, hx₀'⟩ = 0 := by
      simpa only [Subtype.mk.injEq] using sympForm_eq_zero_of_mem_domain a b hx₀ _
    rw [h', star_zero, neg_zero]
  have hs0 : sympForm a b ⟨vNSeed a b hpI s, hs⟩ ⟨y₀, hy₀'⟩ = 0 := by
    simpa only [Subtype.mk.injEq] using sympForm_eq_zero_of_mem_domain a b hy₀ _
  have hss := sympForm_vNSeed_self ha hpI s
  have hω : sympForm a b ⟨x.1, vNDomain_le_adjoint ha hpI s x.2⟩
      ⟨y.1, vNDomain_le_adjoint ha hpI s y.2⟩ = 0 := by
    rw [hmx, hmy, sympForm_add_left, sympForm_add_right, sympForm_add_right,
      sympForm_smul_right, sympForm_smul_left, sympForm_smul_left, sympForm_smul_right,
      h00, h0s, hs0, hss]
    ring
  rw [sympForm_def] at hω
  exact sub_eq_zero.mp hω

private lemma exists_smul_pPlusVec_of_mem {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2)
    {u : ℓ²} (hu : u ∈ (jacobiClosure a b).deficiencyPlus) :
    ∃ α : ℂ, u = α • pPlusVec a b hpI := by
  refine ⟨u 0, ?_⟩
  ext n
  have hform := (mem_deficiencySubspace_jacobiClosure_iff a b Complex.I u).mp hu
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, pPlusVec_apply,
    eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul (fun k ↦ (ha k).ne') hform n]

private lemma exists_smul_pMinusVec_of_mem {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2)
    {u : ℓ²} (hu : u ∈ (jacobiClosure a b).deficiencyMinus) :
    ∃ β : ℂ, u = β • pMinusVec a b hpI := by
  refine ⟨u 0, ?_⟩
  ext n
  have hform := (mem_deficiencySubspace_jacobiClosure_iff a b (-Complex.I) u).mp hu
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, pMinusVec_apply,
    eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul (fun k ↦ (ha k).ne') hform n]

private lemma isSelfAdjoint_vNExt {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) (s : Bool) :
    IsSelfAdjoint (vNExt ha hpI s) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle1 : vNExt ha hpI s ≤ (vNExt ha hpI s)† :=
    (isFormalAdjoint_vNExt ha hpI s).le_adjoint (dense_vNExt_domain ha hpI s)
  have hadj_le : (vNExt ha hpI s)† ≤ (jacobiClosure a b)† :=
    LinearPMap.adjoint_antitone (dense_jacobiClosure_domain a b) (jacobiClosure_le_vNExt ha hpI s)
  have hle2 : (vNExt ha hpI s)† ≤ vNExt ha hpI s := by
    refine ⟨fun y hy ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hy' : y ∈ (jacobiClosure a b)†.domain := hadj_le.1 hy
      have hs_dom : vNSeed a b hpI s ∈ (vNExt ha hpI s).domain :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hω : sympForm a b ⟨vNSeed a b hpI s, vNSeed_mem_adjoint ha hpI s⟩ ⟨y, hy'⟩ = 0 := by
        have hval : (vNExt ha hpI s)† ⟨y, hy⟩ = (jacobiClosure a b)† ⟨y, hy'⟩ :=
          hadj_le.2 (x := ⟨y, hy⟩) (y := ⟨y, hy'⟩) rfl
        have heq : ⟪(vNExt ha hpI s) ⟨vNSeed a b hpI s, hs_dom⟩, y⟫_ℂ =
            ⟪vNSeed a b hpI s, (vNExt ha hpI s)† ⟨y, hy⟩⟫_ℂ := by
          calc ⟪(vNExt ha hpI s) ⟨vNSeed a b hpI s, hs_dom⟩, y⟫_ℂ
              = star ⟪y, (vNExt ha hpI s) ⟨vNSeed a b hpI s, hs_dom⟩⟫_ℂ :=
                  (inner_conj_symm _ _).symm
            _ = star ⟪(vNExt ha hpI s)† ⟨y, hy⟩, vNSeed a b hpI s⟫_ℂ := by
                  rw [LinearPMap.adjoint_isFormalAdjoint (dense_vNExt_domain ha hpI s)
                    ⟨y, hy⟩ ⟨vNSeed a b hpI s, hs_dom⟩]
            _ = ⟪vNSeed a b hpI s, (vNExt ha hpI s)† ⟨y, hy⟩⟫_ℂ := inner_conj_symm _ _
        change ⟪(jacobiClosure a b)† ⟨vNSeed a b hpI s, _⟩, y⟫_ℂ = _ at heq
        rw [hval] at heq
        rw [sympForm_def]
        exact sub_eq_zero.mpr (by simpa only [Subtype.mk.injEq] using heq)
      obtain ⟨⟨y₀, uPlus, uMinus⟩, hdecomp, _⟩ :=
        LinearPMap.existsUnique_decomp_adjoint_domain (dense_jacobiClosure_domain a b)
          (jacobiClosure_isFormalAdjoint a b) (jacobiClosure_isClosed a b) ⟨y, hy'⟩
      dsimp only at hdecomp
      obtain ⟨α, hα⟩ := exists_smul_pPlusVec_of_mem ha hpI uPlus.2
      obtain ⟨β, hβ⟩ := exists_smul_pMinusVec_of_mem ha hpI uMinus.2
      have hy₀_adj : (y₀ : ℓ²) ∈ (jacobiClosure a b)†.domain :=
        ((jacobiClosure_isFormalAdjoint a b).le_adjoint (dense_jacobiClosure_domain a b)).1 y₀.2
      have hsplit : (⟨y, hy'⟩ : (jacobiClosure a b)†.domain) =
          ⟨(y₀ : ℓ²), hy₀_adj⟩ + α • ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ +
            β • ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ := by
        ext n
        have hn := congrArg (fun v : ℓ² ↦ v n) hdecomp
        simpa only [Submodule.coe_add, Submodule.coe_smul, lp.coeFn_add, lp.coeFn_smul,
          Pi.add_apply, Pi.smul_apply, hα, hβ] using hn
      have h0_symm : sympForm a b ⟨vNSeed a b hpI s, vNSeed_mem_adjoint ha hpI s⟩
          ⟨(y₀ : ℓ²), hy₀_adj⟩ = 0 :=
        sympForm_eq_zero_of_mem_domain a b y₀.2 _
      have hne_coeff : (2 * Complex.I) * ((‖pPlusVec a b hpI‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have hnorm : ((‖pPlusVec a b hpI‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (by linarith [one_le_norm_pPlusVec a b hpI]))
        exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hnorm
      cases s
      · have hmk_s : (⟨vNSeed a b hpI false, vNSeed_mem_adjoint ha hpI false⟩ :
            (jacobiClosure a b)†.domain) =
            ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ +
              (-1 : ℂ) • ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ := by
          ext n; simp [vNSeed, sub_eq_add_neg]
        rw [hsplit, sympForm_add_right, sympForm_add_right, sympForm_smul_right,
          sympForm_smul_right, h0_symm, zero_add, hmk_s] at hω
        simp only [sympForm_add_left, sympForm_smul_left, sympForm_pPlus_pPlus ha hpI,
          sympForm_pPlus_pMinus ha hpI, sympForm_pMinus_pPlus ha hpI,
          sympForm_pMinus_pMinus ha hpI, star_neg, star_one, mul_zero, add_zero, zero_add] at hω
        have hsum : (2 * Complex.I) * ((‖pPlusVec a b hpI‖ ^ 2 : ℝ) : ℂ) * (-(α + β)) = 0 := by
          linear_combination hω
        have hβ_eq : β = -α := by
          have h0 := neg_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hne_coeff)
          exact eq_neg_of_add_eq_zero_right h0
        have hy_eq : y = (y₀ : ℓ²) + α • vNSeed a b hpI false := by
          rw [hdecomp, hα, hβ, hβ_eq]
          dsimp only [vNSeed]
          simp only [Bool.false_eq_true, ↓reduceIte]
          module
        rw [hy_eq]
        exact Submodule.add_mem_sup y₀.2
          (Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _)))
      · have hmk_s : (⟨vNSeed a b hpI true, vNSeed_mem_adjoint ha hpI true⟩ :
            (jacobiClosure a b)†.domain) =
            ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ +
              ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ := rfl
        rw [hsplit, sympForm_add_right, sympForm_add_right, sympForm_smul_right,
          sympForm_smul_right, h0_symm, zero_add, hmk_s] at hω
        simp only [sympForm_add_left, sympForm_pPlus_pPlus ha hpI,
          sympForm_pPlus_pMinus ha hpI, sympForm_pMinus_pPlus ha hpI,
          sympForm_pMinus_pMinus ha hpI, add_zero, zero_add] at hω
        have hsub : (2 * Complex.I) * ((‖pPlusVec a b hpI‖ ^ 2 : ℝ) : ℂ) * (β - α) = 0 := by
          linear_combination hω
        have hβ_eq : β = α := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne_coeff)
        have hy_eq : y = (y₀ : ℓ²) + α • vNSeed a b hpI true := by
          rw [hdecomp, hα, hβ, hβ_eq]
          dsimp only [vNSeed]
          simp only [↓reduceIte]
          module
        rw [hy_eq]
        exact Submodule.add_mem_sup y₀.2
          (Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _)))
    · have hx' : (y : ℓ²) ∈ (jacobiClosure a b)†.domain := hxy ▸ hadj_le.1 x.2
      change (vNExt ha hpI s)† x = (jacobiClosure a b)† ⟨(y : ℓ²), _⟩
      exact hadj_le.2 (x := x) (y := ⟨(y : ℓ²), _⟩) hxy
  exact le_antisymm hle2 hle1

private lemma vNExt_true_ne_false {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    vNExt ha hpI true ≠ vNExt ha hpI false := by
  intro heq
  have hmem : vNSeed a b hpI true ∈ (vNExt ha hpI false).domain := by
    rw [← heq]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hs_mem : vNSeed a b hpI false ∈ (vNExt ha hpI false).domain :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hsymm := (isFormalAdjoint_vNExt ha hpI false) ⟨_, hs_mem⟩ ⟨_, hmem⟩
  have hω : sympForm a b ⟨vNSeed a b hpI false, vNSeed_mem_adjoint ha hpI false⟩
      ⟨vNSeed a b hpI true, vNSeed_mem_adjoint ha hpI true⟩ = 0 := by
    rw [sympForm_def]
    exact sub_eq_zero.mpr hsymm
  have hmk_f : (⟨vNSeed a b hpI false, vNSeed_mem_adjoint ha hpI false⟩ :
      (jacobiClosure a b)†.domain) =
      ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ +
        (-1 : ℂ) • ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ := by
    ext n; simp [vNSeed, sub_eq_add_neg]
  have hmk_t : (⟨vNSeed a b hpI true, vNSeed_mem_adjoint ha hpI true⟩ :
      (jacobiClosure a b)†.domain) =
      ⟨pPlusVec a b hpI, pPlusVec_mem_adjoint ha hpI⟩ +
        ⟨pMinusVec a b hpI, pMinusVec_mem_adjoint ha hpI⟩ := rfl
  rw [hmk_f, hmk_t] at hω
  simp only [sympForm_add_left, sympForm_add_right, sympForm_smul_left,
    sympForm_pPlus_pPlus ha hpI, sympForm_pPlus_pMinus ha hpI,
    sympForm_pMinus_pPlus ha hpI, sympForm_pMinus_pMinus ha hpI,
    star_neg, star_one, zero_add] at hω
  have h4 : (-4 * Complex.I) * ((‖pPlusVec a b hpI‖ ^ 2 : ℝ) : ℂ) = 0 := by
    linear_combination hω
  have hnorm : ((‖pPlusVec a b hpI‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (by linarith [one_le_norm_pPlusVec a b hpI]))
  have h4i : (-4 * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact mul_ne_zero h4i hnorm h4

/-! ### Full Equivalence: `IsIndeterminate ↔ ¬ IsEssentiallySelfAdjoint` -/

/-- If $(p_n(i)) \in \ell^2(\mathbb{N})$, then the moment problem `(a, b)` is indeterminate. -/
theorem isIndeterminate_of_memℓp_orthoPoly_I {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2) :
    IsIndeterminate a b := by
  have hqI : Memℓp (fun n ↦ aeval Complex.I (secondKindPoly a b n)) 2 :=
    memℓp_secondKindPoly_of_memℓp_orthoPoly_at ha (by simp) hpI
  let S₁ := vNExt ha hpI true
  let S₂ := vNExt ha hpI false
  have hS₁ := isSelfAdjoint_vNExt ha hpI true
  have hS₂ := isSelfAdjoint_vNExt ha hpI false
  have hTS₁ := jacobiClosure_le_vNExt ha hpI true
  have hTS₂ := jacobiClosure_le_vNExt ha hpI false
  let μ₁ := (S₁.realSpectralPVM hS₁).diag (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
  let μ₂ := (S₂.realSpectralPVM hS₂).diag (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
  have hμ₁ : μ₁ ∈ momentSet a b :=
    diag_e0_mem_momentSet_of_jacobiClosure_le_of_isSelfAdjoint ha hpI hqI hTS₁ hS₁
  have hμ₂ : μ₂ ∈ momentSet a b :=
    diag_e0_mem_momentSet_of_jacobiClosure_le_of_isSelfAdjoint ha hpI hqI hTS₂ hS₂
  rw [isIndeterminate_def]
  intro hsub
  have hμ_eq : μ₁ = μ₂ := hsub hμ₁ hμ₂
  let e₀ : ℓ² := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have hz : (Complex.I : ℂ).im ≠ 0 := by simp
  have hu_inn : ⟪e₀, S₁.resolvent Complex.I e₀⟫_ℂ = ⟪e₀, S₂.resolvent Complex.I e₀⟫_ℂ := by
    rw [LinearPMap.resolvent_eq_integral_realSpectralPVM hS₁ hz,
      LinearPMap.resolvent_eq_integral_realSpectralPVM hS₂ hz,
      ← integral_diag_eq_inner_integral (S₁.realSpectralPVM hS₁) (resolventSymbol Complex.I hz) e₀,
      ← integral_diag_eq_inner_integral (S₂.realSpectralPVM hS₂) (resolventSymbol Complex.I hz) e₀]
    exact congrArg (fun m ↦ ∫ x : ℝ, resolventSymbol Complex.I hz x ∂m) hμ_eq
  let u₁ : ℓ² := S₁.resolvent Complex.I e₀
  let u₂ : ℓ² := S₂.resolvent Complex.I e₀
  have hu₁_dom : u₁ ∈ S₁.domain :=
    LinearPMap.resolvent_mem_domain (hS₁.mem_resolventSet_of_im_ne_zero (by simp)) e₀
  have hu₂_dom : u₂ ∈ S₂.domain :=
    LinearPMap.resolvent_mem_domain (hS₂.mem_resolventSet_of_im_ne_zero (by simp)) e₀
  have hu₁_act : Complex.I • u₁ - S₁ ⟨u₁, hu₁_dom⟩ = e₀ :=
    LinearPMap.smul_sub_apply_resolvent (hS₁.mem_resolventSet_of_im_ne_zero (by simp)) e₀
  have hu₂_act : Complex.I • u₂ - S₂ ⟨u₂, hu₂_dom⟩ = e₀ :=
    LinearPMap.smul_sub_apply_resolvent (hS₂.mem_resolventSet_of_im_ne_zero (by simp)) e₀
  have hu_diff_mem : u₁ - u₂ ∈ (jacobiClosure a b).deficiencyPlus := by
    have h₁ : u₁ ∈ (jacobiClosure a b)†.domain := vNDomain_le_adjoint ha hpI true hu₁_dom
    have h₂ : u₂ ∈ (jacobiClosure a b)†.domain := vNDomain_le_adjoint ha hpI false hu₂_dom
    rw [LinearPMap.deficiencyPlus_def, LinearPMap.mem_deficiencySubspace_iff]
    refine ⟨(jacobiClosure a b)†.domain.sub_mem h₁ h₂, ?_⟩
    have hmk : (⟨u₁ - u₂, (jacobiClosure a b)†.domain.sub_mem h₁ h₂⟩ :
        (jacobiClosure a b)†.domain) = ⟨u₁, h₁⟩ - ⟨u₂, h₂⟩ := rfl
    have hu₁_eq : (jacobiClosure a b)† ⟨u₁, h₁⟩ = S₁ ⟨u₁, hu₁_dom⟩ := rfl
    have hu₂_eq : (jacobiClosure a b)† ⟨u₂, h₂⟩ = S₂ ⟨u₂, hu₂_dom⟩ := rfl
    rw [hmk, LinearPMap.map_sub, hu₁_eq, hu₂_eq]
    linear_combination (norm := module) hu₂_act - hu₁_act
  obtain ⟨γ, hγ⟩ := exists_smul_pPlusVec_of_mem ha hpI hu_diff_mem
  have h0_diff : (u₁ - u₂) 0 = 0 := by
    have hu_eq' : u₁ 0 = u₂ 0 := by
      dsimp only [u₁, u₂, e₀] at hu_inn ⊢
      simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using hu_inn
    simp [hu_eq']
  have hγ0 : γ = 0 := by
    have h0' := congrArg (fun v : ℓ² ↦ v 0) hγ
    rw [h0_diff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, pPlusVec_apply, orthoPoly_zero,
      aeval_one, mul_one] at h0'
    exact h0'.symm
  have hu_eq : u₁ = u₂ := sub_eq_zero.mp (by rw [hγ, hγ0, zero_smul])
  have hres_single : ∀ k : ℕ, S₁.resolvent Complex.I (lp.single 2 k (1 : ℂ)) =
      S₂.resolvent Complex.I (lp.single 2 k (1 : ℂ)) := fun k ↦ by
    rw [resolvent_single_of_jacobiClosure_le_of_isSelfAdjoint ha hTS₁ hS₁ hz k,
      resolvent_single_of_jacobiClosure_le_of_isSelfAdjoint ha hTS₂ hS₂ hz k]
    change greenTail a b Complex.I k + aeval Complex.I (orthoPoly a b k) • u₁ =
      greenTail a b Complex.I k + aeval Complex.I (orthoPoly a b k) • u₂
    rw [hu_eq]
  have hres_fin : ∀ x ∈ finiteSupportSubmodule,
      S₁.resolvent Complex.I x = S₂.resolvent Complex.I x := by
    intro x hx
    rw [finiteSupportSubmodule_def] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, rfl⟩; exact hres_single k
    · simp
    · intro u v _ _ ihu ihv; simp [map_add, ihu, ihv]
    · intro c u _ ihu; simp [map_smul, ihu]
  have hres_eq : S₁.resolvent Complex.I = S₂.resolvent Complex.I :=
    DFunLike.coe_injective (Continuous.ext_on dense_finiteSupportSubmodule
      (S₁.resolvent Complex.I).continuous (S₂.resolvent Complex.I).continuous hres_fin)
  have hdom_sub : ∀ (A B : ℓ² →ₗ.[ℂ] ℓ²) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B),
      A.resolvent Complex.I = B.resolvent Complex.I → A.domain ≤ B.domain := by
    intro A B hA hB heq x hx
    let y : ℓ² := Complex.I • x - A ⟨x, hx⟩
    have hxA : x = A.resolvent Complex.I y :=
      (LinearPMap.resolvent_smul_sub_apply (lambda := Complex.I)
        (hA.mem_resolventSet_of_im_ne_zero (by simp)) ⟨x, hx⟩).symm
    rw [hxA, heq]
    exact LinearPMap.resolvent_mem_domain (hB.mem_resolventSet_of_im_ne_zero (by simp)) y
  have hdom_eq : S₁.domain = S₂.domain :=
    le_antisymm (hdom_sub S₁ S₂ hS₁ hS₂ hres_eq) (hdom_sub S₂ S₁ hS₂ hS₁ hres_eq.symm)
  have hS_eq : S₁ = S₂ := LinearPMap.ext hdom_eq fun x _ _ ↦ rfl
  exact vNExt_true_ne_false ha hpI hS_eq

/-- **Equivalence of indeterminacy and non-essential self-adjointness** (`besz10.tex:99-100`):
the Hamburger moment problem for `(a, b)` is indeterminate if and only if the minimal Jacobi
operator `(minimalHalfLineJacobi a b)` is not essentially self-adjoint. -/
theorem isIndeterminate_iff_not_isEssentiallySelfAdjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    IsIndeterminate a b ↔ ¬ (minimalHalfLineJacobi a b).IsEssentiallySelfAdjoint := by
  constructor
  · intro hind hesa
    rw [isIndeterminate_def, ← isDeterminate_def] at hind
    exact hind (isDeterminate_of_isEssentiallySelfAdjoint ha hesa)
  · intro hnesa
    have hnsa : ¬ IsSelfAdjoint (jacobiClosure a b) := fun hsa ↦
      hnesa ⟨dense_minimalHalfLineJacobi_domain a b, isClosable_minimalHalfLineJacobi a b,
        jacobiClosure_def a b ▸ hsa⟩
    have hbot : (jacobiClosure a b).deficiencyPlus ≠ ⊥ := by
      intro hplus
      have hminus := (deficiencyPlus_eq_bot_iff_deficiencyMinus_eq_bot a b).mp hplus
      exact hnsa ((LinearPMap.isSelfAdjoint_iff_deficiency_eq_bot (dense_jacobiClosure_domain a b)
        (jacobiClosure_isFormalAdjoint a b) (jacobiClosure_isClosed a b)).mpr ⟨hplus, hminus⟩)
    obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hu_form := (mem_deficiencySubspace_jacobiClosure_iff a b Complex.I u).mp huS
    have hu0_coord : u 0 ≠ 0 := by
      intro h0
      apply hu0
      ext n
      rw [eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul (fun k ↦ (ha k).ne') hu_form n, h0,
        zero_mul]
      rfl
    have heq : (fun n ↦ aeval Complex.I (orthoPoly a b n)) = ((u 0)⁻¹ • u : ℕ → ℂ) := by
      ext n
      rw [Pi.smul_apply, smul_eq_mul,
        eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul (fun k ↦ (ha k).ne') hu_form n]
      field_simp [hu0_coord]
    have hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2 := by
      rw [heq]; exact ((u 0)⁻¹ • u).2
    exact isIndeterminate_of_memℓp_orthoPoly_I ha hpI

/-- Square-summability of `(p_n(i))` is equivalent to indeterminacy of `(a, b)`. -/
theorem memℓp_orthoPoly_I_iff_isIndeterminate {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) :
    Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2 ↔ IsIndeterminate a b :=
  ⟨isIndeterminate_of_memℓp_orthoPoly_I ha,
    fun hind ↦ memℓp_orthoPoly_of_isIndeterminate ha hind Complex.I⟩

end Papers.arxiv_2510_04690

end
