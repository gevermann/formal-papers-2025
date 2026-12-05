module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.FrameBoundEquality
public import Papers.arxiv_2505_24526.VariationalFormula

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Maximal Relative Projection Constant Formula and König–Tomczak-Jaegermann Bounds

This module proves the variational formula equating `maxRelProjectionConstant 𝕜 n N` with the
tight-frame coherence supremum on `Fin N`, establishes attainment by an `n`-dimensional subspace of
`PiLp ∞ (fun _ : Fin N ↦ 𝕜)`, compares $\mu_{\mathbb{K}}(n, N) \le \lambda_{\mathbb{K}}(n, N)$,
and derives the König–Tomczak-Jaegermann upper bound and maximal-ETF equality characterizations for
$\lambda_{\mathbb{K}}(n, N)$, for Tomasz Kobos, *Spaces with the maximal projection constant
revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.maxRelProjectionConstant_eq_sSup_frame_coherence`: variational
  formula equating `maxRelProjectionConstant 𝕜 n N` with the tight-frame coherence supremum for
  `1 ≤ n ≤ N`.
- `Papers.arxiv_2505_24526.exists_isMax_maxRelProjectionConstant`: existence of an
  `n`-dimensional subspace of `PiLp ∞ (fun _ : Fin N ↦ 𝕜)` attaining `maxRelProjectionConstant`.
- `Papers.arxiv_2505_24526.maxRelProjectionConstant_zero`,
  `Papers.arxiv_2505_24526.maxRelProjectionConstant_one`: base cases `n = 0` and `n = 1`.
- `Papers.arxiv_2505_24526.quasimaxRelProjectionConstant_le_maxRelProjectionConstant`:
  comparison $\mu_{\mathbb{K}}(n, N) \le \lambda_{\mathbb{K}}(n, N)$.
- `Papers.arxiv_2505_24526.maxRelProjectionConstant_le_konigTomczakBound`,
  `Papers.arxiv_2505_24526.maxRelProjectionConstant_eq_konigTomczakBound_iff`,
  `Papers.arxiv_2505_24526.maxRelProjectionConstant_eq_konigTomczakBound_iff_ge_gerzonBound`:
  König–Tomczak-Jaegermann bound and equality characterizations for $\lambda_{\mathbb{K}}(n, N)$.

## Source correspondence

Corresponds to Remark 2.1 (`\label{remprojconst}`, lines 295–309) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

/-! ### 1. Variational Formula and Relative Attainment -/

section VariationalFormula

private lemma eq_bot_of_finrank_zero {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module.Finite 𝕜 E] {Y : Submodule 𝕜 E} (h : Module.finrank 𝕜 Y = 0) : Y = ⊥ := by
  have _ : Subsingleton Y := Module.finrank_zero_iff.mp h
  exact (Submodule.eq_bot_iff Y).mpr fun y hy ↦
    congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : Y) 0)

private lemma finrank_piLp_top_fin (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)) = N := by
  rw [(WithLp.linearEquiv ∞ 𝕜 (Fin N → 𝕜)).finrank_eq, Module.finrank_fin_fun]

private lemma trace_eq_sum_orthonormal {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {m : ℕ} {b : Fin m → E} (hb : Orthonormal 𝕜 b)
    (hspan : ⊤ ≤ Submodule.span 𝕜 (Set.range b)) (T : E →ₗ[𝕜] E) :
    LinearMap.trace 𝕜 E T = ∑ r : Fin m, ⟪b r, T (b r)⟫_𝕜 := by
  classical
  let B : Module.Basis (Fin m) 𝕜 E := Module.Basis.mk hb.linearIndependent hspan
  rw [LinearMap.trace_eq_matrix_trace 𝕜 B T, Matrix.trace]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.mk_apply]
  have hsum : T (b r) = ∑ s : Fin m, B.repr (T (b r)) s • b s := by
    conv_lhs => rw [← B.sum_repr (T (b r))]
    simp only [B, Module.Basis.mk_apply]
  conv_rhs => rw [hsum, inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.mp hb]

private lemma exists_inj_not_mem_of_finrank {𝕜 V : Type*} [DivisionRing 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {N k : ℕ} (S : Finset (Fin N))
    (res : V →ₗ[𝕜] ({i : Fin N // i ∉ S} → 𝕜)) (hres : Function.Injective res)
    (hk : k ≤ Module.finrank 𝕜 V) :
    ∃ σ : Fin k → Fin N, Function.Injective σ ∧ ∀ s, σ s ∉ S := by
  classical
  let T_set := Finset.univ.filter (· ∉ S)
  let res' : V →ₗ[𝕜] (T_set → 𝕜) :=
    { toFun := fun v i ↦ res v ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
      map_add' := fun a b ↦ by ext i; exact congrFun (res.map_add a b) _
      map_smul' := fun c a ↦ by ext i; exact congrFun (res.map_smul c a) _ }
  have hres' : Function.Injective res' := fun a b h ↦ hres <| funext fun ⟨i, hi⟩ ↦
    congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hcard : k ≤ T_set.card := by
    have hle := LinearMap.finrank_le_finrank_of_injective hres'
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at hle
    omega
  let eT : T_set ≃ Fin T_set.card :=
    (Fintype.equivFin T_set).trans (finCongr (Fintype.card_coe T_set))
  refine ⟨fun s ↦ (eT.symm (Fin.castLE hcard s)).1, fun s₁ s₂ hs ↦ ?_,
    fun s ↦ (Finset.mem_filter.mp (eT.symm (Fin.castLE hcard s)).2).2⟩
  exact Fin.ext (by simpa using congrArg Fin.val (eT.symm.injective (Subtype.ext hs)))

private lemma symmetric_orthogonal_rotation_zero {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} {v : Fin n → E} (hv : Orthonormal 𝕜 v) (M : E →ₗ[𝕜] E)
    (hM : ∀ x y, ⟪x, M y⟫_𝕜 = ⟪M x, y⟫_𝕜)
    (hmax : ∀ v' : Fin n → E, Orthonormal 𝕜 v' →
      ∑ r : Fin n, RCLike.re ⟪v' r, M (v' r)⟫_𝕜 ≤ ∑ r : Fin n, RCLike.re ⟪v r, M (v r)⟫_𝕜)
    (r₀ : Fin n) {y : E} (hy_v : ∀ r, ⟪v r, y⟫_𝕜 = 0) :
    ⟪v r₀, M y⟫_𝕜 = 0 := by
  by_cases hy0 : y = 0
  · simp [hy0]
  · let y₀ : E := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
    have hy₀_norm : ‖y₀‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    have hy₀_v : ∀ r, ⟪v r, y₀⟫_𝕜 = 0 := fun r ↦ by rw [inner_smul_right, hy_v r, mul_zero]
    let c : 𝕜 := ⟪v r₀, M y₀⟫_𝕜
    have hc0 : c = 0 := by
      by_contra hc_ne
      let η : 𝕜 := scalarSign c
      have hη_norm : ‖η‖ = 1 := norm_scalarSign c
      have hη_c : η * c = (‖c‖ : 𝕜) := scalarSign_mul_self c
      have hη1 : conj η * η = 1 := by rw [RCLike.conj_mul, hη_norm, RCLike.ofReal_one, one_pow]
      let w : ℝ → E := fun θ ↦ (Real.cos θ : 𝕜) • v r₀ + ((Real.sin θ : 𝕜) * η) • y₀
      have hw_norm (θ : ℝ) : ‖w θ‖ = 1 := by
        have hsq : ‖w θ‖ ^ 2 = 1 := by
          rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
          have h0 : ⟪(Real.cos θ : 𝕜) • v r₀, ((Real.sin θ : 𝕜) * η) • y₀⟫_𝕜 = 0 := by
            rw [inner_smul_left, inner_smul_right, hy₀_v r₀, mul_zero, mul_zero]
          have h0' : ⟪((Real.sin θ : 𝕜) * η) • y₀, (Real.cos θ : 𝕜) • v r₀⟫_𝕜 = 0 := by
            rw [← inner_conj_symm, h0, map_zero]
          have hvr0 : ⟪v r₀, v r₀⟫_𝕜 = 1 := by
            have := orthonormal_iff_ite.mp hv r₀ r₀; simpa using this
          have hyy : ⟪y₀, y₀⟫_𝕜 = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hy₀_norm]; norm_num
          have hww : ⟪w θ, w θ⟫_𝕜 = 1 := by
            dsimp [w]
            rw [inner_add_left, inner_add_right, inner_add_right, h0, h0', add_zero, zero_add,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hvr0, hyy,
              RCLike.conj_ofReal, map_mul, RCLike.conj_ofReal, mul_one, mul_one]
            calc (Real.cos θ : 𝕜) * (Real.cos θ : 𝕜) +
                  (Real.sin θ : 𝕜) * conj η * ((Real.sin θ : 𝕜) * η)
                = (Real.cos θ : 𝕜) ^ 2 + (conj η * η) * (Real.sin θ : 𝕜) ^ 2 := by ring
              _ = ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : 𝕜) := by rw [hη1]; push_cast; ring
              _ = 1 := by rw [Real.cos_sq_add_sin_sq, RCLike.ofReal_one]
          simpa using congrArg RCLike.re hww
        nlinarith [norm_nonneg (w θ)]
      have hvθ_ortho (θ : ℝ) : Orthonormal 𝕜 (Function.update v r₀ (w θ)) := by
        rw [orthonormal_iff_ite]; intro r s
        by_cases hr : r = r₀ <;> by_cases hs : s = r₀
        · subst hr hs; simp [inner_self_eq_norm_sq_to_K, hw_norm θ]
        · rw [hr, Function.update_self, Function.update_of_ne hs]
          have hy₀s : ⟪y₀, v s⟫_𝕜 = 0 := by rw [← inner_conj_symm, hy₀_v s, map_zero]
          have hne : r₀ ≠ s := fun h ↦ hs h.symm
          dsimp [w]
          rw [inner_add_left, inner_smul_left, inner_smul_left, orthonormal_iff_ite.mp hv r₀ s,
            hy₀s, mul_zero, add_zero]
          simp [hne]
        · rw [hs, Function.update_self, Function.update_of_ne hr]
          dsimp [w]
          rw [inner_add_right, inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp hv r r₀,
            hy₀_v r, mul_zero, add_zero]
          simp [hr]
        · rw [Function.update_of_ne hr, Function.update_of_ne hs]
          exact orthonormal_iff_ite.mp hv r s
      have hineq (θ : ℝ) : RCLike.re ⟪w θ, M (w θ)⟫_𝕜 - RCLike.re ⟪v r₀, M (v r₀)⟫_𝕜 ≤ 0 := by
        have hle := hmax (Function.update v r₀ (w θ)) (hvθ_ortho θ)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at hle
        conv_rhs at hle => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hrest : ∑ r ∈ Finset.univ.erase r₀, RCLike.re ⟪Function.update v r₀ (w θ) r,
              M (Function.update v r₀ (w θ) r)⟫_𝕜 =
            ∑ r ∈ Finset.univ.erase r₀, RCLike.re ⟪v r, M (v r)⟫_𝕜 :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        simp only [Function.update_self, hrest] at hle; linarith
      let D : ℝ := RCLike.re ⟪y₀, M y₀⟫_𝕜 - RCLike.re ⟪v r₀, M (v r₀)⟫_𝕜
      have hexp (θ : ℝ) : RCLike.re ⟪w θ, M (w θ)⟫_𝕜 - RCLike.re ⟪v r₀, M (v r₀)⟫_𝕜 =
          Real.sin θ * (2 * Real.cos θ * ‖c‖ + Real.sin θ * D) := by
        have h1 : ⟪y₀, M (v r₀)⟫_𝕜 = conj c := by rw [hM y₀ (v r₀), ← inner_conj_symm]
        have hwM : ⟪w θ, M (w θ)⟫_𝕜 =
            ((Real.cos θ ^ 2 : ℝ) : 𝕜) * ⟪v r₀, M (v r₀)⟫_𝕜 +
              ((Real.sin θ * Real.cos θ : ℝ) : 𝕜) * (η * c + conj (η * c)) +
              ((Real.sin θ ^ 2 : ℝ) : 𝕜) * ⟪y₀, M y₀⟫_𝕜 := by
          dsimp [w]
          simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, RCLike.conj_ofReal, h1]
          rw [map_mul, RCLike.conj_ofReal, map_mul]
          have hc' : ⟪v r₀, M y₀⟫_𝕜 = c := rfl
          rw [hc']; push_cast; linear_combination (Real.sin θ : 𝕜) ^ 2 * ⟪y₀, M y₀⟫_𝕜 * hη1
        have hre : RCLike.re ⟪w θ, M (w θ)⟫_𝕜 =
            Real.cos θ ^ 2 * RCLike.re ⟪v r₀, M (v r₀)⟫_𝕜 +
              Real.sin θ * Real.cos θ * (2 * ‖c‖) +
              Real.sin θ ^ 2 * RCLike.re ⟪y₀, M y₀⟫_𝕜 := by
          rw [hwM]
          simp only [map_add, RCLike.re_ofReal_mul]
          rw [hη_c, RCLike.conj_ofReal, RCLike.ofReal_re]
          ring
        dsimp [D]; rw [hre]
        linear_combination RCLike.re ⟪v r₀, M (v r₀)⟫_𝕜 * Real.cos_sq_add_sin_sq θ
      have hcn0 : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      let θ : ℝ := min (Real.pi / 4) (‖c‖ / (2 * (|D| + 1)))
      have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
      have hθ_le : θ ≤ Real.pi / 4 := min_le_left _ _
      have hθ_lt_pi : θ < Real.pi := hθ_le.trans_lt (by linarith [Real.pi_pos])
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
      have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
      have hcos_ge : (1 / 2 : ℝ) < Real.cos θ := by
        have hle := Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, hθ_lt_pi.le⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le
        have hsqrt2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
        rw [Real.cos_pi_div_four] at hle; linarith
      have hbound : θ * |D| ≤ ‖c‖ / 2 := calc
        θ * |D| ≤ (‖c‖ / (2 * (|D| + 1))) * |D| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg D)
        _ ≤ (‖c‖ / (2 * (|D| + 1))) * (|D| + 1) := by gcongr; linarith
        _ = ‖c‖ / 2 := by field_simp [(by positivity : 0 < |D| + 1).ne']
      have hneg := hineq θ; rw [hexp θ] at hneg
      have h1 : |Real.sin θ * D| ≤ θ * |D| := by
        rw [abs_mul, abs_of_pos hsin_pos]; exact mul_le_mul_of_nonneg_right hsin_le (abs_nonneg D)
      have h2cos : ‖c‖ < 2 * Real.cos θ * ‖c‖ := by nlinarith
      have hpos_fac : 0 < 2 * Real.cos θ * ‖c‖ + Real.sin θ * D := by linarith [(abs_le.mp h1).1]
      linarith [mul_pos hsin_pos hpos_fac]
    have hy_eq : y = ((‖y‖ : ℝ) : 𝕜) • y₀ := by
      dsimp [y₀]; rw [smul_smul, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), RCLike.ofReal_one, one_smul]
    change ⟪v r₀, M y⟫_𝕜 = 0
    rw [hy_eq, map_smul, inner_smul_right, show ⟪v r₀, M y₀⟫_𝕜 = c from rfl, hc0, mul_zero]

private lemma maxRelProjectionConstant_ge_of_isMax_frame_coherence {𝕜 : Type*} [RCLike 𝕜]
    {n N : ℕ} {u : Fin N → EuclideanSpace 𝕜 (Fin n)} {t : Fin N → ℝ}
    (hu : HasTightFrameConstant 𝕜 1 u) (ht0 : ∀ i, 0 ≤ t i) (htn : ∑ i : Fin N, (t i) ^ 2 = 1)
    (hmax : ∀ (u' : Fin N → EuclideanSpace 𝕜 (Fin n)) (t' : Fin N → ℝ),
      HasTightFrameConstant 𝕜 1 u' → (∀ i, 0 ≤ t' i) → (∑ i : Fin N, (t' i) ^ 2 = 1) →
      (∑ i : Fin N, ∑ j : Fin N, t' i * t' j * ‖⟪u' j, u' i⟫_𝕜‖) ≤
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖) :
    ∃ Y' : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)),
      Module.finrank 𝕜 Y' = n ∧
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ ≤
        Y'.relativeProjectionConstant.toReal := by
  classical
  let v : Fin n → EuclideanSpace 𝕜 (Fin N) := fun r ↦ WithLp.toLp 2 fun i : Fin N ↦ u i r
  have hv_ortho : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]; intro r s
    have hcoord := congrArg (fun z : EuclideanSpace 𝕜 (Fin n) ↦ z s)
      ((hasTightFrameConstant_fintype_iff.mp hu) (EuclideanSpace.single r (1 : 𝕜)))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, one_mul, PiLp.single_apply] at hcoord
    rw [PiLp.inner_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hcoord.trans (by simp [eq_comm]))
    have hi : ⟪u i, EuclideanSpace.single r (1 : 𝕜)⟫_𝕜 = conj (u i r) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single r (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp [RCLike.inner_apply]
    rw [hi]; simp [v, RCLike.inner_apply, mul_comm]
  let uOfV : (Fin n → EuclideanSpace 𝕜 (Fin N)) → (Fin N → EuclideanSpace 𝕜 (Fin n)) :=
    fun v' i ↦ WithLp.toLp 2 fun r : Fin n ↦ v' r i
  have huOfV_tight : ∀ {v' : Fin n → EuclideanSpace 𝕜 (Fin N)}, Orthonormal 𝕜 v' →
      HasTightFrameConstant 𝕜 1 (uOfV v') := by
    intro v' hv'; rw [hasTightFrameConstant_fintype_iff]; intro z; ext s
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, one_mul]
    have hinner_i (i : Fin N) : ⟪uOfV v' i, z⟫_𝕜 = ∑ r : Fin n, conj (v' r i) * z r := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [uOfV, RCLike.inner_apply]; ring
    simp_rw [hinner_i, Finset.sum_mul]; rw [Finset.sum_comm]
    have hcol (r : Fin n) :
        ∑ i : Fin N, conj (v' r i) * z r * uOfV v' i s = ⟪v' r, v' s⟫_𝕜 * z r := by
      rw [PiLp.inner_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [uOfV, RCLike.inner_apply]; ring
    refine (Finset.sum_congr rfl fun r _ ↦ hcol r).trans ?_
    simp_rw [orthonormal_iff_ite.mp hv']
    rw [Finset.sum_eq_single s (fun r _ hr ↦ by simp [hr]) (by simp)]; simp
  let Mmat : Fin N → Fin N → 𝕜 :=
    fun i j ↦ ((t i * t j : ℝ) : 𝕜) * scalarSign ⟪u i, u j⟫_𝕜
  have hMmat_symm (i j : Fin N) : conj (Mmat j i) = Mmat i j := by
    dsimp [Mmat]
    rw [map_mul, RCLike.conj_ofReal, ← RCLike.star_def, star_scalarSign, RCLike.star_def,
      inner_conj_symm, mul_comm (t j) (t i)]
  let M : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i : Fin N ↦ ∑ j : Fin N, Mmat i j * z j
      map_add' := fun _ _ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by
        ext i; simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hM_apply (z : EuclideanSpace 𝕜 (Fin N)) (i : Fin N) :
      (M z) i = ∑ j : Fin N, Mmat i j * z j := rfl
  have hM_symm (x y : EuclideanSpace 𝕜 (Fin N)) : ⟪x, M y⟫_𝕜 = ⟪M x, y⟫_𝕜 := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have h1 : ∑ i : Fin N, ⟪x i, (M y) i⟫_𝕜 =
        ∑ i : Fin N, ∑ j : Fin N, conj (x i) * Mmat i j * y j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, hM_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j : Fin N, ⟪(M x) j, y j⟫_𝕜 =
        ∑ j : Fin N, ∑ i : Fin N, conj (x i) * conj (Mmat j i) * y j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, hM_apply, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hMmat_symm j i]
  have hM_trace (v' : Fin n → EuclideanSpace 𝕜 (Fin N)) :
      ∑ r : Fin n, ⟪v' r, M (v' r)⟫_𝕜 =
        ∑ i : Fin N, ∑ j : Fin N, Mmat i j * ⟪uOfV v' i, uOfV v' j⟫_𝕜 := by
    have hterm (r : Fin n) : ⟪v' r, M (v' r)⟫_𝕜 =
        ∑ i : Fin N, ∑ j : Fin N, Mmat i j * (conj (v' r i) * v' r j) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, hM_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum, PiLp.inner_apply]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by simp [uOfV, RCLike.inner_apply, mul_comm]
  have hM_trace_v :
      ∑ r : Fin n, RCLike.re ⟪v r, M (v r)⟫_𝕜 =
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ := by
    have hu_eq : uOfV v = u := by ext i r; simp [uOfV, v]
    have hsum_eq : ∑ r : Fin n, ⟪v r, M (v r)⟫_𝕜 =
        (((∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ : ℝ)) : 𝕜) := by
      rw [hM_trace v, hu_eq]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [Mmat]
      rw [mul_assoc, scalarSign_mul_self, norm_inner_symm, RCLike.ofReal_mul]
    simpa only [map_sum, RCLike.ofReal_re] using congrArg RCLike.re hsum_eq
  have hM_trace_le (v' : Fin n → EuclideanSpace 𝕜 (Fin N)) (hv' : Orthonormal 𝕜 v') :
      ∑ r : Fin n, RCLike.re ⟪v' r, M (v' r)⟫_𝕜 ≤
        ∑ r : Fin n, RCLike.re ⟪v r, M (v r)⟫_𝕜 := by
    rw [hM_trace_v, ← map_sum, hM_trace v']
    refine (RCLike.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans
      (hmax (uOfV v') t (huOfV_tight hv') ht0 htn)
    rw [norm_mul, norm_inner_symm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp [Mmat]; rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (ht0 i) (ht0 j))]
    exact mul_le_of_le_one_right (mul_nonneg (ht0 i) (ht0 j)) (norm_scalarSign_le_one _)
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin N)) := Submodule.span 𝕜 (Set.range v)
  have hMW : ∀ z ∈ W, M z ∈ W := by
    intro z hz; rw [← W.orthogonal_orthogonal]; intro y hy
    change ⟪y, M z⟫_𝕜 = 0
    have h0 : ⟪z, M y⟫_𝕜 = 0 := by
      refine Submodule.span_induction (p := fun w _ ↦ ⟪w, M y⟫_𝕜 = 0) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun a b _ hb ↦ by rw [inner_smul_left, hb, mul_zero]) hz
      rintro _ ⟨r₀, rfl⟩
      refine symmetric_orthogonal_rotation_zero hv_ortho M hM_symm hM_trace_le r₀ fun r ↦ ?_
      rw [← inner_conj_symm, (W.mem_orthogonal' y).mp hy (v r) (Submodule.subset_span ⟨r, rfl⟩),
        map_zero]
    rw [hM_symm y z, ← inner_conj_symm, h0, map_zero]
  let S_pos : Finset (Fin N) := Finset.univ.filter fun i ↦ 0 < t i
  have hS_ne : S_pos.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ht_zero : ∀ i : Fin N, t i = 0 := fun i ↦ le_antisymm (not_lt.mp fun h ↦ by
      have hi : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      simp [hemp] at hi) (ht0 i)
    have hsum0 : ∑ i : Fin N, (t i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [ht_zero i, zero_pow two_ne_zero]
    linarith
  let E : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    { toFun := fun z ↦ WithLp.toLp ∞ fun j : Fin N ↦
        if j ∈ S_pos then ∑ i ∈ S_pos, ((t i ^ 2 : ℝ) : 𝕜) * scalarSign ⟪u j, u i⟫_𝕜 * z i
        else 0
      map_add' := fun x y ↦ by
        ext j; change (if j ∈ S_pos then _ else (0 : 𝕜)) =
          (if j ∈ S_pos then _ else (0 : 𝕜)) + (if j ∈ S_pos then _ else (0 : 𝕜))
        split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext j; change (if j ∈ S_pos then _ else (0 : 𝕜)) =
          c * (if j ∈ S_pos then _ else (0 : 𝕜))
        split_ifs with hj
        · simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp }
  have hE_sum : ∑ i : Fin N, ‖E (PiLp.single ∞ i (1 : 𝕜))‖ ≤ 1 := by
    have _ : Nonempty (Fin N) := ⟨hS_ne.choose⟩
    have hterm (i : Fin N) : ‖E (PiLp.single ∞ i (1 : 𝕜))‖ ≤ t i ^ 2 := by
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_
      change ‖(E (PiLp.single ∞ i (1 : 𝕜))).ofLp j‖ ≤ t i ^ 2
      dsimp [E]; split_ifs with hj
      · by_cases hi : i ∈ S_pos
        · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (fun h ↦ (h hi).elim)]
          simp only [Pi.single_eq_same, mul_one, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (sq_nonneg (t i))]
          exact mul_le_of_le_one_right (sq_nonneg (t i)) (norm_scalarSign_le_one _)
        · rw [Finset.sum_eq_zero fun k hk ↦ by
              have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
              simp [hki]]
          rw [norm_zero]; exact sq_nonneg _
      · rw [norm_zero]; exact sq_nonneg _
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq htn
  let xOf : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    { toFun := fun w ↦ WithLp.toLp ∞ fun j : Fin N ↦ if j ∈ S_pos then w j / (t j : 𝕜) else 0
      map_add' := fun x y ↦ by
        ext j; change (if j ∈ S_pos then _ else (0 : 𝕜)) =
          (if j ∈ S_pos then _ else (0 : 𝕜)) + (if j ∈ S_pos then _ else (0 : 𝕜))
        split_ifs <;> simp [add_div]
      map_smul' := fun c x ↦ by
        ext j; change (if j ∈ S_pos then _ else (0 : 𝕜)) =
          c * (if j ∈ S_pos then _ else (0 : 𝕜))
        split_ifs <;> simp [mul_div_assoc] }
  have hE_intertwine (w : EuclideanSpace 𝕜 (Fin N)) : E (xOf w) = xOf (M w) := by
    ext j; dsimp [E, xOf]; split_ifs with hj
    · have htj_k : (t j : 𝕜) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hj).2.ne'
      rw [hM_apply, Finset.sum_div, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i ↦ i ∈ S_pos)]
      have hnot : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ S_pos), Mmat j i * w i / (t j : 𝕜) =
          0 := Finset.sum_eq_zero fun i hi ↦ by
        have hti0 : t i = 0 :=
          le_antisymm (not_lt.mp (by simpa [S_pos] using (Finset.mem_filter.mp hi).2)) (ht0 i)
        simp [Mmat, hti0]
      rw [hnot, add_zero, show Finset.univ.filter (fun i ↦ i ∈ S_pos) = S_pos by ext i; simp]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hti_k : (t i : 𝕜) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi).2.ne'
      dsimp [Mmat]; push_cast; field_simp [hti_k, htj_k]
    · rfl
  let Y₀ : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)) := Submodule.map xOf W
  have hEY₀ : ∀ y ∈ Y₀, E y ∈ Y₀ := by
    rintro y ⟨w, hw, rfl⟩; exact ⟨M w, hMW w hw, (hE_intertwine w).symm⟩
  let m : ℕ := Module.finrank 𝕜 Y₀
  let L_W : W →ₗ[𝕜] Y₀ := (xOf.comp W.subtype).codRestrict Y₀ fun w ↦ ⟨w.1, w.2, rfl⟩
  have hLW_surj : Function.Surjective L_W := by rintro ⟨y, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  let V_ker : Submodule 𝕜 W := LinearMap.ker L_W
  have hW_dim : Module.finrank 𝕜 W = n := by
    rw [show W = Submodule.span 𝕜 (Set.range v) from rfl,
      finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_fin]
  have hm_add : m + Module.finrank 𝕜 V_ker = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L_W
    rw [LinearMap.range_eq_top.mpr hLW_surj, finrank_top, hW_dim] at h1; exact h1
  have hVker_ker : V_ker ≤ LinearMap.ker (M.restrict hMW) := by
    intro w hw; rw [LinearMap.mem_ker, Subtype.ext_iff]
    change (M w.1 : EuclideanSpace 𝕜 (Fin N)) = 0
    have hxw : xOf w.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
    ext i; change (M w.1).ofLp i = 0; dsimp [M]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ S_pos
    · have htj_k : (t j : 𝕜) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hj).2.ne'
      have hcoord : (if j ∈ S_pos then w.1 j / (t j : 𝕜) else 0) = 0 :=
        congrArg (fun z : PiLp ∞ (fun _ : Fin N ↦ 𝕜) ↦ z j) hxw
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), div_eq_zero_iff] at hcoord
      rw [hcoord.resolve_right htj_k, mul_zero]
    · have htj0 : t j = 0 := le_antisymm (not_lt.mp (by simpa [S_pos] using hj)) (ht0 j)
      simp [Mmat, htj0]
  have hVker_comap : V_ker ≤ V_ker.comap (M.restrict hMW) := fun w hw ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hVker_ker hw)]; exact V_ker.zero_mem
  let e_Y₀ : (W ⧸ V_ker) ≃ₗ[𝕜] Y₀ :=
    L_W.quotKerEquivRange.trans (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hLW_surj))
  have hconj_Y₀ :
      e_Y₀.conj (V_ker.mapQ V_ker (M.restrict hMW) hVker_comap) = E.restrict hEY₀ := by
    apply LinearMap.ext; intro y; obtain ⟨w, rfl⟩ := hLW_surj y; apply Subtype.ext
    have he_inv : e_Y₀.symm (L_W w) = V_ker.mkQ w := by
      apply e_Y₀.injective; rw [e_Y₀.apply_symm_apply]; rfl
    change (e_Y₀ (V_ker.mapQ V_ker (M.restrict hMW) hVker_comap (e_Y₀.symm (L_W w)))).1 = _
    rw [he_inv]
    change (e_Y₀ (V_ker.mapQ V_ker (M.restrict hMW) hVker_comap (Submodule.Quotient.mk w))).1 = _
    rw [Submodule.mapQ_apply]; exact (hE_intertwine w.1).symm
  have htr_Y₀ : LinearMap.trace 𝕜 Y₀ (E.restrict hEY₀) =
      LinearMap.trace 𝕜 W (M.restrict hMW) := by
    rw [← hconj_Y₀, LinearMap.trace_conj',
      LinearMap.trace_mapQ_eq_trace_of_le_ker V_ker (M.restrict hMW) hVker_ker hVker_comap]
  have htr_W : LinearMap.trace 𝕜 W (M.restrict hMW) = ∑ r : Fin n, ⟪v r, M (v r)⟫_𝕜 := by
    let vW : Fin n → W := fun r ↦ ⟨v r, Submodule.subset_span ⟨r, rfl⟩⟩
    have hvW_ortho : Orthonormal 𝕜 vW := by
      rw [orthonormal_iff_ite]; intro r s; exact orthonormal_iff_ite.mp hv_ortho r s
    have hvW_span : ⊤ ≤ Submodule.span 𝕜 (Set.range vW) := by
      rintro ⟨z, hz⟩ _
      refine Submodule.span_induction (p := fun w hw ↦
        (⟨w, hw⟩ : W) ∈ Submodule.span 𝕜 (Set.range vW)) ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
        (fun a _ _ hb ↦ Submodule.smul_mem _ a hb) hz
      rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨r, rfl⟩
    exact trace_eq_sum_orthonormal hvW_ortho hvW_span (M.restrict hMW)
  let res : V_ker →ₗ[𝕜] ({i : Fin N // i ∉ S_pos} → 𝕜) :=
    { toFun := fun w i ↦ w.1.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    apply Subtype.ext; apply Subtype.ext; ext i
    by_cases hi : i ∈ S_pos
    · have hti_k : (t i : 𝕜) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi).2.ne'
      have hcoord : (if i ∈ S_pos then w.1.1 i / (t i : 𝕜) else 0) = 0 :=
        congrArg (fun z : PiLp ∞ (fun _ : Fin N ↦ 𝕜) ↦ z i)
          (congrArg Subtype.val (LinearMap.mem_ker.mp w.2))
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), div_eq_zero_iff] at hcoord
      exact hcoord.resolve_right hti_k
    · exact congrFun (LinearMap.mem_ker.mp hw) ⟨i, hi⟩
  obtain ⟨σ, hσ_inj, hσ_not_mem⟩ :=
    exists_inj_not_mem_of_finrank S_pos res hres_inj (by omega : n - m ≤ Module.finrank 𝕜 V_ker)
  let pVec : Fin (n - m) → PiLp ∞ (fun _ : Fin N ↦ 𝕜) := fun s ↦ PiLp.single ∞ (σ s) (1 : 𝕜)
  have hpVec_li : LinearIndependent 𝕜 pVec := by
    rw [Fintype.linearIndependent_iff]; intro c hc s
    have hs := congrArg (fun z : PiLp ∞ (fun _ : Fin N ↦ 𝕜) ↦ z (σ s)) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, pVec] at hs
    rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hσ_inj.ne hs']) (by simp)] at hs
    simpa using hs
  let P_span : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)) := Submodule.span 𝕜 (Set.range pVec)
  have hP_supp : ∀ z ∈ P_span, ∀ i ∈ S_pos, z i = 0 := by
    intro z hz i hi
    refine Submodule.span_induction (p := fun z _ ↦ z i = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hz
    rintro _ ⟨s, rfl⟩
    have hne : i ≠ σ s := fun h ↦ hσ_not_mem s (h ▸ hi)
    simp [pVec, hne]
  have hdisj : Disjoint Y₀ P_span := by
    rw [Submodule.disjoint_def]; intro z hzY hzP; ext i
    by_cases hi : i ∈ S_pos
    · exact hP_supp z hzP i hi
    · rcases hzY with ⟨w, _, rfl⟩; simp [xOf, hi]
  let Y' : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)) := Y₀ ⊔ P_span
  have hY'_dim : Module.finrank 𝕜 Y' = n := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Y₀ P_span
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_eq_card hpVec_li, Fintype.card_fin]
      at hsum
    change Module.finrank 𝕜 Y' = m + (n - m) at hsum
    omega
  have hEP_zero : ∀ z ∈ P_span, E z = 0 := fun z hz ↦ by
    ext j; dsimp [E]; split_ifs with hj
    · exact Finset.sum_eq_zero fun i hi ↦ by rw [hP_supp z hz i hi, mul_zero]
    · rfl
  have hEY' : ∀ y ∈ Y', E y ∈ Y' := by
    intro y hy; rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, z, hz, rfl⟩
    rw [map_add, hEP_zero z hz, add_zero]; exact Submodule.mem_sup_left (hEY₀ y₀ hy₀)
  let V_pad : Submodule 𝕜 Y' := P_span.comap Y'.subtype
  have hVpad_ker : V_pad ≤ LinearMap.ker (E.restrict hEY') := fun z hz ↦ by
    rw [LinearMap.mem_ker, Subtype.ext_iff]; exact hEP_zero z.1 hz
  have hVpad_comap : V_pad ≤ V_pad.comap (E.restrict hEY') := fun z hz ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp (hVpad_ker hz)]; exact V_pad.zero_mem
  let qMap : Y₀ →ₗ[𝕜] (Y' ⧸ V_pad) :=
    { toFun := fun y ↦ V_pad.mkQ ⟨y.1, Submodule.mem_sup_left y.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hqMap_bij : Function.Bijective qMap := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
      exact Subtype.ext ((Submodule.disjoint_def.mp hdisj) y.1 y.2
        ((Submodule.Quotient.mk_eq_zero V_pad).mp (LinearMap.mem_ker.mp hy)))
    · intro q; obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective V_pad q
      rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, z, hz, rfl⟩
      refine ⟨⟨y₀, hy₀⟩, ?_⟩
      change V_pad.mkQ ⟨y₀, Submodule.mem_sup_left hy₀⟩ =
        V_pad.mkQ ⟨y₀ + z, Submodule.mem_sup.mpr ⟨y₀, hy₀, z, hz, rfl⟩⟩
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change y₀ - (y₀ + z) ∈ P_span; rw [sub_add_cancel_left]; exact P_span.neg_mem hz
  let e_pad : Y₀ ≃ₗ[𝕜] (Y' ⧸ V_pad) := LinearEquiv.ofBijective qMap hqMap_bij
  have hconj_pad : e_pad.conj (E.restrict hEY₀) =
      V_pad.mapQ V_pad (E.restrict hEY') hVpad_comap := by
    apply LinearMap.ext; intro q; obtain ⟨y, rfl⟩ := e_pad.surjective q
    dsimp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e_pad.symm_apply_apply]
    change V_pad.mkQ ⟨E y.1, Submodule.mem_sup_left (hEY₀ y.1 y.2)⟩ =
      V_pad.mapQ V_pad (E.restrict hEY') hVpad_comap
        (Submodule.Quotient.mk ⟨y.1, Submodule.mem_sup_left y.2⟩)
    rw [Submodule.mapQ_apply]; rfl
  have htr_re : RCLike.re (LinearMap.trace 𝕜 Y' (E.restrict hEY')) =
      ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ := by
    rw [← LinearMap.trace_mapQ_eq_trace_of_le_ker V_pad (E.restrict hEY') hVpad_ker hVpad_comap,
      ← hconj_pad, LinearMap.trace_conj', htr_Y₀, htr_W, map_sum, hM_trace_v]
  have hcm := Submodule.re_trace_le_relativeProjectionConstant_piLp_top Y' E hEY' hE_sum
  have hlt : Y'.relativeProjectionConstant < ⊤ :=
    Y'.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top
  rw [htr_re] at hcm
  exact ⟨Y', hY'_dim, (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hcm⟩

/-- **Variational tight-frame formula for $\lambda_{\mathbb{K}}(n, N)$** (`\label{formula2}`,
Remark 2.1): for `1 ≤ n ≤ N`, `maxRelProjectionConstant 𝕜 n N` equals the supremum of
`∑ i, ∑ j, t i * t j * ‖⟪u j, u i⟫_𝕜‖` over all `1`-tight frames `u` of length `N` in
`EuclideanSpace 𝕜 (Fin n)` and nonnegative `ℓ₂`-unit weights `t`. -/
theorem maxRelProjectionConstant_eq_sSup_frame_coherence (𝕜 : Type*) [RCLike 𝕜] {n N : ℕ}
    (hn : 1 ≤ n) (hN : n ≤ N) :
    maxRelProjectionConstant 𝕜 n N =
      sSup {r : ℝ | ∃ (u : Fin N → EuclideanSpace 𝕜 (Fin n)) (t : Fin N → ℝ),
        HasTightFrameConstant 𝕜 1 u ∧ (∀ i, 0 ≤ t i) ∧ (∑ i : Fin N, (t i) ^ 2 = 1) ∧
        r = ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖} := by
  obtain ⟨u, t, hu, ht0, htn, hmax⟩ := exists_isMax_frame_coherence 𝕜 hn hN
  rw [sSup_frame_coherence_of_isMax hu ht0 htn hmax]
  refine le_antisymm ?_ ?_
  · rw [maxRelProjectionConstant_def]
    refine csSup_le (nonempty_maxRelProjectionConstant_set 𝕜 hN) ?_
    rintro _ ⟨Y, hdim, rfl⟩
    obtain ⟨u', t', hu', ht0', htn', hle⟩ :=
      relativeProjectionConstant_piLp_top_le_frame_coherence hn Y hdim
    exact hle.trans (hmax u' t' hu' ht0' htn')
  · obtain ⟨Y', hdim', hle'⟩ :=
      maxRelProjectionConstant_ge_of_isMax_frame_coherence hu ht0 htn hmax
    exact hle'.trans (le_maxRelProjectionConstant Y' hdim')

/-- Existence of an `n`-dimensional subspace of `PiLp ∞ (fun _ : Fin N ↦ 𝕜)` attaining
`maxRelProjectionConstant 𝕜 n N` (`n ≤ N`). -/
theorem exists_isMax_maxRelProjectionConstant (𝕜 : Type*) [RCLike 𝕜] {n N : ℕ} (hN : n ≤ N) :
    ∃ Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)),
      Module.finrank 𝕜 Y = n ∧
      Y.relativeProjectionConstant.toReal = maxRelProjectionConstant 𝕜 n N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⊥, by simp, ?_⟩
    have h0 : (⊥ : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜))).relativeProjectionConstant.toReal =
        0 := by simp
    refine le_antisymm (h0 ▸ le_maxRelProjectionConstant ⊥ (by simp)) ?_
    rw [maxRelProjectionConstant_def]
    refine csSup_le (nonempty_maxRelProjectionConstant_set 𝕜 hN) ?_
    rintro _ ⟨Y, hdim, rfl⟩
    simp [eq_bot_of_finrank_zero hdim]
  · obtain ⟨u, t, hu, ht0, htn, hmax⟩ := exists_isMax_frame_coherence 𝕜 hn hN
    obtain ⟨Y', hdim', hle'⟩ :=
      maxRelProjectionConstant_ge_of_isMax_frame_coherence hu ht0 htn hmax
    have htop := maxRelProjectionConstant_eq_sSup_frame_coherence 𝕜 hn hN
    rw [sSup_frame_coherence_of_isMax hu ht0 htn hmax] at htop
    exact ⟨Y', hdim', le_antisymm (le_maxRelProjectionConstant Y' hdim') (htop.symm ▸ hle')⟩

end VariationalFormula

/-! ### 2. Consequences for $\lambda_{\mathbb{K}}(n, N)$ and $\mu_{\mathbb{K}}(n, N)$ -/

section RelativeBounds

@[simp, grind =]
theorem maxRelProjectionConstant_zero (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    maxRelProjectionConstant 𝕜 0 N = 0 := by
  obtain ⟨Y, hdim, heq⟩ := exists_isMax_maxRelProjectionConstant 𝕜 (Nat.zero_le N)
  rw [← heq, eq_bot_of_finrank_zero hdim, Submodule.relativeProjectionConstant_bot,
    ENNReal.toReal_zero]

@[simp, grind =]
theorem maxRelProjectionConstant_one (𝕜 : Type*) [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N) :
    maxRelProjectionConstant 𝕜 1 N = 1 := by
  refine le_antisymm ((maxRelProjectionConstant_le_maxProjectionConstant 𝕜 hN).trans_eq
    (maxProjectionConstant_one 𝕜)) ?_
  obtain ⟨Y, hdim, heq⟩ := exists_isMax_maxRelProjectionConstant 𝕜 hN
  have _ : Nontrivial Y := (Module.finrank_pos_iff (R := 𝕜) (M := Y)).mp (by omega)
  have hlt : Y.relativeProjectionConstant < ⊤ :=
    Y.relativeProjectionConstant_le_sqrt_finrank.trans_lt ENNReal.ofReal_lt_top
  rw [← heq]
  simpa using ENNReal.toReal_mono hlt.ne Y.one_le_relativeProjectionConstant

/-- Comparison $\mu_{\mathbb{K}}(n, N) \le \lambda_{\mathbb{K}}(n, N)$ (`1 ≤ n ≤ N`). -/
theorem quasimaxRelProjectionConstant_le_maxRelProjectionConstant (𝕜 : Type*) [RCLike 𝕜]
    {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    quasimaxRelProjectionConstant 𝕜 n N ≤ maxRelProjectionConstant 𝕜 n N := by
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [quasimaxRelProjectionConstant_def, maxRelProjectionConstant_eq_sSup_frame_coherence 𝕜 hn hN]
  refine csSup_le (nonempty_quasimaxRelProjectionConstant_set 𝕜 hN) ?_
  rintro _ ⟨u, hu, rfl⟩
  let t : Fin N → ℝ := fun _ ↦ 1 / √(N : ℝ)
  have htn : ∑ i : Fin N, (t i) ^ 2 = 1 := by
    simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      one_pow, Real.sq_sqrt hN_real.le]
    exact mul_one_div_cancel hN_real.ne'
  have hrewrite :
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖ =
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [t]
    calc (1 / (N : ℝ)) * ‖⟪u j, u i⟫_𝕜‖
        = (1 / (√(N : ℝ) * √(N : ℝ))) * ‖⟪u j, u i⟫_𝕜‖ := by rw [Real.mul_self_sqrt hN_real.le]
      _ = (1 / √(N : ℝ)) * (1 / √(N : ℝ)) * ‖⟪u j, u i⟫_𝕜‖ := by ring
  rw [hrewrite]
  exact le_csSup (bddAbove_frame_coherence 𝕜 n N) ⟨u, t, hu, fun _ ↦ by positivity, htn, rfl⟩

private lemma zero_le_konigTomczakBound_zero (𝕜 : Type*) [RCLike 𝕜] :
    0 ≤ konigTomczakBound 𝕜 0 := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · rw [konigTomczakBound_of_I_eq_zero hI]; norm_num
    have hsqrt2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  · rw [konigTomczakBound_of_I_ne_zero hI]; simp

/-- Unconditional König–Tomczak-Jaegermann upper bound
$\lambda_{\mathbb{K}}(n, N) \le \delta_{\mathbb{K}}(n)$ for all `n, N : ℕ` (covering `n = 0`,
`n = 1`, `2 ≤ n`, and `N < n`). -/
theorem maxRelProjectionConstant_le_konigTomczakBound (𝕜 : Type*) [RCLike 𝕜] (n N : ℕ) :
    maxRelProjectionConstant 𝕜 n N ≤ konigTomczakBound 𝕜 n := by
  by_cases hN : n ≤ N
  · rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · have hn : n = 0 := by omega
      subst hn; rw [maxRelProjectionConstant_zero]; exact zero_le_konigTomczakBound_zero 𝕜
    · rw [maxRelProjectionConstant_one 𝕜 hN, konigTomczakBound_one]
    · rw [maxRelProjectionConstant_eq_sSup_frame_coherence 𝕜 (by omega) hN]
      refine csSup_le (by
        obtain ⟨u, t, hu, ht0, htn, _⟩ := exists_isMax_frame_coherence 𝕜 (by omega : 1 ≤ n) hN
        exact ⟨_, u, t, hu, ht0, htn, rfl⟩) ?_
      rintro _ ⟨u, t, hu, ht0, htn, rfl⟩
      exact frame_coherence_sum_le_konigTomczakBound hn2 hu ht0 htn
  · have hemp : {r : ℝ | ∃ Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)),
        Module.finrank 𝕜 Y = n ∧ r = Y.relativeProjectionConstant.toReal} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro Y hdim
      have hle := (Submodule.finrank_le Y).trans_eq (finrank_piLp_top_fin 𝕜 N)
      omega
    rw [maxRelProjectionConstant_def, hemp, Real.sSup_empty]
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · exact zero_le_konigTomczakBound_zero 𝕜
    · exact (konigTomczakBound_pos 𝕜 hn1).le

/-- Exact characterization of when $\lambda_{\mathbb{K}}(n, N)$ attains the
König–Tomczak-Jaegermann bound (`2 ≤ n ≤ N`): $\lambda_{\mathbb{K}}(n, N) =
\delta_{\mathbb{K}}(n)$ if and only if a maximal ETF exists in $\mathbb{K}^n$ and
$d_{\mathbb{K}}(n) \le N$. -/
theorem maxRelProjectionConstant_eq_konigTomczakBound_iff (𝕜 : Type*) [RCLike 𝕜] {n N : ℕ}
    (hn : 2 ≤ n) (hN : n ≤ N) :
    maxRelProjectionConstant 𝕜 n N = konigTomczakBound 𝕜 n ↔
      ExistsMaximalETF 𝕜 n ∧ Matrix.gerzonBound 𝕜 n ≤ N := by
  constructor
  · intro heq
    obtain ⟨u, t, hu, ht0, htn, hmax⟩ := exists_isMax_frame_coherence 𝕜 (by omega) hN
    have hsup := maxRelProjectionConstant_eq_sSup_frame_coherence 𝕜 (by omega) hN
    have hco : ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪u j, u i⟫_𝕜‖ = konigTomczakBound 𝕜 n := by
      rw [← sSup_frame_coherence_of_isMax hu ht0 htn hmax, ← hsup, heq]
    have hsat := (frame_coherence_sum_eq_konigTomczakBound_iff hn hu ht0 htn).mp hco
    have hd_le := hsat.gerzonBound_le_card hn
    rw [Fintype.card_fin] at hd_le
    obtain ⟨_, ⟨w, hw, _⟩, _⟩ := satisfiesFrameBoundEquality_iff.mp hsat
    exact ⟨existsMaximalETF_iff.mpr ⟨w, hw⟩, hd_le⟩
  · rintro ⟨hex, hdN⟩
    let d : ℕ := Matrix.gerzonBound 𝕜 n
    have hnd : n ≤ d := Matrix.self_le_gerzonBound 𝕜 n
    have hmu : quasimaxRelProjectionConstant 𝕜 n d = konigTomczakBound 𝕜 n :=
      (quasimaxRelProjectionConstant_eq_konigTomczakBound_iff hex hn (by omega : 1 ≤ d)).mpr
        (dvd_refl d)
    have hge : konigTomczakBound 𝕜 n ≤ maxRelProjectionConstant 𝕜 n N :=
      hmu ▸ (quasimaxRelProjectionConstant_le_maxRelProjectionConstant 𝕜 (by omega) hnd).trans
        (maxRelProjectionConstant_mono 𝕜 hnd hdN)
    exact le_antisymm (maxRelProjectionConstant_le_konigTomczakBound 𝕜 n N) hge

/-- When a maximal ETF exists in $\mathbb{K}^n$ (`2 ≤ n`),
`maxRelProjectionConstant 𝕜 n N = konigTomczakBound 𝕜 n` (`n ≤ N`) holds if and only if
`Matrix.gerzonBound 𝕜 n ≤ N`. -/
theorem maxRelProjectionConstant_eq_konigTomczakBound_iff_ge_gerzonBound (𝕜 : Type*) [RCLike 𝕜]
    {n N : ℕ} (hex : ExistsMaximalETF 𝕜 n) (hn : 2 ≤ n) (hN : n ≤ N) :
    maxRelProjectionConstant 𝕜 n N = konigTomczakBound 𝕜 n ↔ Matrix.gerzonBound 𝕜 n ≤ N :=
  (maxRelProjectionConstant_eq_konigTomczakBound_iff 𝕜 hn hN).trans (and_iff_right hex)

end RelativeBounds

end Papers.arxiv_2505_24526
