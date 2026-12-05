module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.LatticeSumLargeAlpha

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# First-Shell Small-`α` Coercivity of `Ψ^*_{α,v}`

This module establishes the first-shell plus origin lattice-sum coercivity estimates in the
small-`α` regime (`0 < α ≤ alphaBar`): the definition and `D_6` dihedral invariance of
`psiFirstShell` (`Ψ^*_{α,v}`) and `hexVoronoiCell`, the WLOG sector reduction to polar angle
`θ ∈ [0, π / 6]`, Claim C.2 (large `|⟪u, v⟫|`), Lemma C.3 (small `|⟪u, v⟫|` and
`(π / α) * ‖u‖ ≤ muStar` via third-order Taylor expansion and smooth concavity), Lemma C.4
(small `|⟪u, v⟫|` and `(π / α) * ‖u‖ ≥ muStar` via the single good vertex `s₅ = -hexTau`,
monotonicity of `kappaC4`, positivity of the constrained prefactor, angular minimization of
`H_C4`, and the three-regime radial lower bound for `ImC4`), and the combined small-`α`
first-shell coercivity theorem.

## Main declarations

- **First shell and dihedral symmetry**: `psiFirstShell`, `psiFirstShell_def`,
  `psiFirstShell_zero`, `psiFirstShell_sub_zero_ge_sum_shell`, `planarReflX`, `planarReflX_def`,
  `planarReflX_apply`, `planarReflX_symm_apply`, `exists_dihedral_sector_reduction`.
- **Claim C.2 (`claim:uvlarge`)**: `psiFirstShell_sub_zero_ge_uv_large`.
- **Lemma C.3 (`lem:pialphauverysmall`)**: `psiFirstShell_sub_zero_ge_u_small`.
- **Lemma C.4 (`lem:uvsmallularge`)**: `alphaMaxC4`, `alphaMaxC4_def`, `claim_studykappa`,
  `claim_positivityMM`, `H_C4`, `H_C4_def`, `claim_H_C4_min_pi_div_three`, `claim_ImC4_ge`,
  `psiFirstShell_sub_zero_ge_u_large_const`, `psiFirstShell_sub_zero_ge_u_large`.
- **Combined small-`α` first-shell bound**: `psiFirstShell_sub_zero_ge_small_alpha`.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`),
Appendix C.3–C.6:
- `Psisas`, `Psisasu0`, `figures4`: `psiFirstShell`, `psiFirstShell_zero`,
  `psiFirstShell_sub_zero_ge_sum_shell`, `exists_dihedral_sector_reduction`.
- `claim:uvlarge`: `psiFirstShell_sub_zero_ge_uv_large`.
- `lem:pialphauverysmall`: `psiFirstShell_sub_zero_ge_u_small`.
- `lem:uvsmallularge`, `alphamax`, `claim:studykappa`, `claim:positivityMM`, `Hm`, Steps 5–7:
  `alphaMaxC4`, `claim_studykappa`, `claim_positivityMM`, `H_C4`,
  `claim_H_C4_min_pi_div_three`, `claim_ImC4_ge`, `psiFirstShell_sub_zero_ge_u_large_const`,
  `psiFirstShell_sub_zero_ge_u_large`.
-/

public section

namespace Papers.arxiv_2511_03353

open scoped InnerProductSpace

/-! ### Elementary real-calculus helpers -/

section CalculusHelpers

private lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : MonotoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun t ht ↦ (hf t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
  have hnn : 0 ≤ (f y - f x) / (y - x) :=
    hslope ▸ hf' c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  rw [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hnn; linarith

private lemma antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : AntitoneOn f (Set.Icc a b) := fun x hx y hy hxy ↦ by
  have h := monotoneOn_of_hasDerivAt_nonneg (f := fun t ↦ -f t) (f' := fun t ↦ -f' t)
    (fun t ht ↦ (hf t ht).neg) (fun t ht ↦ neg_nonneg.mpr (hf' t ht)) hx hy hxy
  dsimp only at h; linarith

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo a b, 0 < f' x) : StrictMonoOn f (Set.Icc a b) := fun x hx y hy hlt ↦ by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun t ht ↦ (hf t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
  have hpos : 0 < (f y - f x) / (y - x) :=
    hslope ▸ hf' c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  rw [lt_div_iff₀ (sub_pos.mpr hlt)] at hpos; linarith

private lemma nonneg_of_concave_on_Icc {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x ∈ Set.Icc a b, f'' x ≤ 0) (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    ∀ x ∈ Set.Icc a b, 0 ≤ f x := by
  have hanti : AntitoneOn f' (Set.Icc a b) :=
    antitoneOn_of_hasDerivAt_nonpos hf'' (fun t ht ↦ h2 t (Set.Ioo_subset_Icc_self ht))
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax; · exact ha
  rcases eq_or_lt_of_le hx.2 with rfl | hxb; · exact hb
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope f f' hax
    (fun t ht ↦ (hf' t ⟨ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf' t ⟨ht.1.le, ht.2.le.trans hx.2⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope f f' hxb
    (fun t ht ↦ (hf' t ⟨hx.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hf' t ⟨hx.1.trans ht.1.le, ht.2.le⟩)
  have hle : f' c₂ ≤ f' c₁ :=
    hanti ⟨hc₁.1.le, hc₁.2.le.trans hx.2⟩ ⟨hx.1.trans hc₂.1.le, hc₂.2.le⟩ (lt_trans hc₁.2 hc₂.1).le
  rw [hs₁, hs₂, div_le_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hax)] at hle
  nlinarith [sub_pos.mpr hax, sub_pos.mpr hxb]

private lemma antitone_factor_mono {h w T : ℝ → ℝ} {a b x y : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt h (w t * T t) t) (hw : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hT : AntitoneOn T (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hxy : x ≤ y) : (0 ≤ T y → h x ≤ h y) ∧ (T x ≤ 0 → h y ≤ h x) :=
  ⟨fun hTy ↦ monotoneOn_of_hasDerivAt_nonneg (fun t ht ↦ hf t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
    (fun t ht ↦ mul_nonneg (hw t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
      (hTy.trans (hT ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩ hy ht.2.le)))
    ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy,
   fun hTx ↦ antitoneOn_of_hasDerivAt_nonpos (fun t ht ↦ hf t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
    (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (hw t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
      ((hT hx ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩ ht.1.le).trans hTx))
    ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy⟩

private lemma min_endpoints_of_antitone_deriv_factor {h w T : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt h (w x * T x) x) (hw : ∀ x ∈ Set.Icc a b, 0 ≤ w x)
    (hT : AntitoneOn T (Set.Icc a b)) : ∀ x ∈ Set.Icc a b, min (h a) (h b) ≤ h x := fun x hx ↦
  (le_total 0 (T x)).elim
    (fun hTx ↦ (min_le_left _ _).trans
      ((antitone_factor_mono hf hw hT ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1).1 hTx))
    (fun hTx ↦ (min_le_right _ _).trans
      ((antitone_factor_mono hf hw hT hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2).2 hTx))

private lemma min_endpoints_of_piecewise_antitone_deriv_factor
    {h h₁ h₂ w₁ w₂ T₁ T₂ : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (heq₁ : ∀ x ∈ Set.Icc a c, h x = h₁ x) (heq₂ : ∀ x ∈ Set.Icc c b, h x = h₂ x)
    (hf₁ : ∀ x ∈ Set.Icc a c, HasDerivAt h₁ (w₁ x * T₁ x) x)
    (hf₂ : ∀ x ∈ Set.Icc c b, HasDerivAt h₂ (w₂ x * T₂ x) x)
    (hw₁ : ∀ x ∈ Set.Icc a c, 0 ≤ w₁ x) (hw₂ : ∀ x ∈ Set.Icc c b, 0 ≤ w₂ x)
    (hT₁ : AntitoneOn T₁ (Set.Icc a c)) (hT₂ : AntitoneOn T₂ (Set.Icc c b))
    (hjump : T₂ c ≤ T₁ c) : ∀ x ∈ Set.Icc a b, min (h a) (h b) ≤ h x := fun x hx ↦ by
  rcases le_total x c with hxc | hcx
  · have hx1 : x ∈ Set.Icc a c := ⟨hx.1, hxc⟩
    rcases le_total 0 (T₁ x) with hTx | hTx
    · exact (min_le_left _ _).trans <| by
        rw [heq₁ a ⟨le_rfl, hac⟩, heq₁ x hx1]
        exact (antitone_factor_mono hf₁ hw₁ hT₁ ⟨le_rfl, hac⟩ hx1 hx.1).1 hTx
    · exact (min_le_right _ _).trans <|
        (by rw [heq₂ b ⟨hcb, le_rfl⟩, heq₂ c ⟨le_rfl, hcb⟩]
            exact (antitone_factor_mono hf₂ hw₂ hT₂ ⟨le_rfl, hcb⟩ ⟨hcb, le_rfl⟩ hcb).2
              (hjump.trans ((hT₁ hx1 ⟨hac, le_rfl⟩ hxc).trans hTx)) : h b ≤ h c).trans <| by
          rw [heq₁ c ⟨hac, le_rfl⟩, heq₁ x hx1]
          exact (antitone_factor_mono hf₁ hw₁ hT₁ hx1 ⟨hac, le_rfl⟩ hxc).2 hTx
  · have hx2 : x ∈ Set.Icc c b := ⟨hcx, hx.2⟩
    rcases le_total (T₂ x) 0 with hTx | hTx
    · exact (min_le_right _ _).trans <| by
        rw [heq₂ b ⟨hcb, le_rfl⟩, heq₂ x hx2]
        exact (antitone_factor_mono hf₂ hw₂ hT₂ hx2 ⟨hcb, le_rfl⟩ hx.2).2 hTx
    · exact (min_le_left _ _).trans <|
        (by rw [heq₁ a ⟨le_rfl, hac⟩, heq₁ c ⟨hac, le_rfl⟩]
            exact (antitone_factor_mono hf₁ hw₁ hT₁ ⟨le_rfl, hac⟩ ⟨hac, le_rfl⟩ hac).1
              (hTx.trans ((hT₂ ⟨le_rfl, hcb⟩ hx2 hcx).trans hjump)) : h a ≤ h c).trans <| by
          rw [heq₂ c ⟨le_rfl, hcb⟩, heq₂ x hx2]
          exact (antitone_factor_mono hf₂ hw₂ hT₂ ⟨le_rfl, hcb⟩ hx2 hcx).1 hTx

end CalculusHelpers

/-! ### First shell plus origin `psiFirstShell`, `D_6` invariance, and sector reduction -/

section FirstShellAndSymmetry

/-- First shell and origin contribution
`Ψ^*_{α,v}(u) = ⟪u, v⟫² exp (-(π/α) ‖u‖²) + ∑_{s ∈ S*} ⟪s + u, v⟫² exp (-(π/α) ‖s + u‖²)`
from `Psisas`. -/
noncomputable def psiFirstShell (α : ℝ) (v u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖u‖ ^ 2) +
    ∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u‖ ^ 2)

theorem psiFirstShell_def (α : ℝ) (v u : EuclideanSpace ℝ (Fin 2)) :
    psiFirstShell α v u =
      ⟪u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖u‖ ^ 2) +
        ∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u‖ ^ 2) := by rfl

/-- Exact evaluation at the origin (`Psisasu0`): for unit `v`,
`psiFirstShell α v 0 = 3 * rStar ^ 2 * exp (-(π / α) * rStar ^ 2)`. -/
theorem psiFirstShell_zero {α : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    psiFirstShell α v 0 = 3 * rStar ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) := by
  rw [psiFirstShell_def]
  simp only [inner_zero_left, zero_pow two_ne_zero, zero_mul, zero_add, add_zero]
  have hsum : ∑ s ∈ firstHexShell, ⟪s, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s‖ ^ 2) =
      (∑ s ∈ firstHexShell, ⟪s, v⟫_ℝ ^ 2) * Real.exp (-(Real.pi / α) * rStar ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(mem_firstHexShell_iff.mp hs).2]
  rw [hsum, firstHexShell_def, sum_regularHexagon_inner_sq, norm_hexSigma, hv, one_pow, mul_one]

/-- Dropping the nonnegative origin term gives the shell-only lower bound on
`psiFirstShell α v u - psiFirstShell α v 0`. -/
theorem psiFirstShell_sub_zero_ge_sum_shell (α : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u‖ ^ 2) -
        3 * rStar ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      psiFirstShell α v u - psiFirstShell α v 0 := by
  rw [psiFirstShell_def, psiFirstShell_zero hv]
  linarith [show 0 ≤ ⟪u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖u‖ ^ 2) by positivity]

/-- Reflection `(x₀, x₁) ↦ (x₀, -x₁)` across the horizontal axis as a linear isometry of `ℝ²`. -/
noncomputable def planarReflX : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, -v 1]
  invFun v := WithLp.toLp 2 ![v 0, -v 1]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖WithLp.toLp 2 ![v 0, -v 1]‖ = ‖v‖
    have hsq : ‖WithLp.toLp 2 ![v 0, -v 1]‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 ![v 0, -v 1])]

theorem planarReflX_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarReflX v = WithLp.toLp 2 ![v 0, -v 1] := by rfl

@[simp, grind =]
theorem planarReflX_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarReflX v i = ![v 0, -v 1] i := by rfl

@[simp, grind =]
theorem planarReflX_symm_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarReflX.symm v i = ![v 0, -v 1] i := by rfl

private lemma planarRot60_iter_three_eq_neg (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[3]) x = -x := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  ext i; fin_cases i <;>
    simp [Function.iterate_succ_apply', EuclideanGeometry.planarRot60_apply] <;>
    ring_nf <;> rw [h3_3, h3] <;> ring

private lemma planarRot60_iter_six_eq (x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanGeometry.planarRot60^[6]) x = x := by
  change (EuclideanGeometry.planarRot60^[3 + 3]) x = x
  rw [Function.iterate_add_apply, planarRot60_iter_three_eq_neg,
    planarRot60_iter_three_eq_neg, neg_neg]

private lemma planarRot60_mem_hexSubmodule {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexSubmodule) : EuclideanGeometry.planarRot60 x ∈ hexSubmodule := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ : EuclideanGeometry.planarRot60 hexSigma = hexTau := by
    ext i; fin_cases i <;> simp [EuclideanGeometry.planarRot60_apply]; ring
  have hτ : EuclideanGeometry.planarRot60 hexTau = hexTau - hexSigma := by
    ext i; fin_cases i
    · simp [EuclideanGeometry.planarRot60_apply]; ring_nf; rw [h3]; ring
    · simp [EuclideanGeometry.planarRot60_apply]; ring
  rcases mem_hexSubmodule_iff.mp hx with ⟨z, rfl⟩
  rw [map_add, map_zsmul, map_zsmul, hσ, hτ, mem_hexSubmodule_iff]
  refine ⟨![-z 1, z 0 + z 1], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, add_smul, smul_sub]; abel

private lemma planarReflX_mem_hexSubmodule {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexSubmodule) : planarReflX x ∈ hexSubmodule := by
  rcases mem_hexSubmodule_iff.mp hx with ⟨z, rfl⟩
  have hσ : planarReflX hexSigma = hexSigma := by ext i; fin_cases i <;> simp [planarReflX_apply]
  have hτ : planarReflX hexTau = hexSigma - hexTau := by
    ext i; fin_cases i <;> simp [planarReflX_apply]; ring
  rw [map_add, map_zsmul, map_zsmul, hσ, hτ, mem_hexSubmodule_iff]
  refine ⟨![z 0 + z 1, -z 1], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_smul, neg_smul, smul_sub]; abel

private noncomputable def planarRot60Pow :
    ℕ → (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  | 0 => LinearIsometryEquiv.refl ℝ _
  | n + 1 => (planarRot60Pow n).trans EuclideanGeometry.planarRot60

private lemma planarRot60Pow_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot60Pow n x = (EuclideanGeometry.planarRot60^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [planarRot60Pow, LinearIsometryEquiv.trans_apply, ih, Function.iterate_succ_apply']

private lemma planarRot60Pow_mem_hexSubmodule (n : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ hexSubmodule) : planarRot60Pow n x ∈ hexSubmodule := by
  induction n with
  | zero => exact hx
  | succ n ih => exact planarRot60_mem_hexSubmodule ih

private lemma latticeSymm_preserves_all
    {T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hT : ∀ x ∈ hexSubmodule, T x ∈ hexSubmodule)
    (hTs : ∀ x ∈ hexSubmodule, T.symm x ∈ hexSubmodule) :
    (∀ u ∈ hexVoronoiCell, T u ∈ hexVoronoiCell) ∧
      (∀ α v u, psiFirstShell α (T v) (T u) = psiFirstShell α v u) := by
  have himg : firstHexShell.image T = firstHexShell := by
    ext s; rw [Finset.mem_image]
    exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ mem_firstHexShell_iff.mpr ⟨hT x (mem_firstHexShell_iff.mp hx).1,
      by rw [T.norm_map, (mem_firstHexShell_iff.mp hx).2]⟩,
      fun hs ↦ ⟨T.symm s, mem_firstHexShell_iff.mpr ⟨hTs s (mem_firstHexShell_iff.mp hs).1,
        by rw [T.symm.norm_map, (mem_firstHexShell_iff.mp hs).2]⟩, T.apply_symm_apply s⟩⟩
  refine ⟨fun u hu ↦ ?_, fun α v u ↦ ?_⟩
  · rw [ZLattice.mem_voronoiCell_iff] at hu ⊢
    intro y hy
    have hle := hu (T.symm y) (hTs y hy)
    rwa [T.norm_map, show T u - y = T (u - T.symm y) by rw [map_sub, T.apply_symm_apply],
      T.norm_map]
  · rw [psiFirstShell_def, psiFirstShell_def, T.inner_map_map, T.norm_map]
    congr 1; conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ T.injective h)]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← map_add, T.inner_map_map, T.norm_map]

/-- WLOG `D_6` dihedral sector reduction (`figures4`, L1866): for any `u ∈ hexVoronoiCell` and
unit vector `v`, there is an orthogonal lattice symmetry `T` (a composition of `60°` rotations and
at most one horizontal reflection) preserving `hexVoronoiCell`, norms, inner products, and
`psiFirstShell` while rotating `u` into the sector `θ ∈ [0, π / 6]` with radius
`ρ = ‖u‖ ∈ [0, rStar / √3]`. -/
theorem exists_dihedral_sector_reduction (α : ℝ) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ hexVoronoiCell) (hv : ‖v‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      T u ∈ hexVoronoiCell ∧ ‖T u‖ = ‖u‖ ∧ ‖T v‖ = 1 ∧ ⟪T u, T v⟫_ℝ = ⟪u, v⟫_ℝ ∧
        psiFirstShell α (T v) (T u) = psiFirstShell α v u ∧
        ∃ ρ ∈ Set.Icc (0 : ℝ) (rStar / Real.sqrt 3),
          ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 6),
            ρ = ‖u‖ ∧ T u = WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] := by
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6))
    (fun j : Fin 6 ↦ (planarRot60Pow j.val u) 0) Finset.univ_nonempty
  let w : EuclideanSpace ℝ (Fin 2) := planarRot60Pow j₀.val u
  have hw_step1 : (EuclideanGeometry.planarRot60 w) 0 ≤ w 0 := by
    let j₁ : Fin 6 := ⟨(j₀.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩
    have hle := hj₀_max j₁ (Finset.mem_univ j₁)
    have heq : planarRot60Pow j₁.val u = EuclideanGeometry.planarRot60 w := by
      rw [planarRot60Pow_apply, show w = (EuclideanGeometry.planarRot60^[j₀.val]) u from
        planarRot60Pow_apply j₀.val u, ← Function.iterate_succ_apply' EuclideanGeometry.planarRot60]
      dsimp only [j₁]; have hj := j₀.2
      by_cases h5 : j₀.val = 5
      · rw [h5]; exact (planarRot60_iter_six_eq u).symm
      · rw [Nat.mod_eq_of_lt (by omega)]
    rwa [heq] at hle
  have hw_step5 : ((EuclideanGeometry.planarRot60^[5]) w) 0 ≤ w 0 := by
    let j₅ : Fin 6 := ⟨(j₀.val + 5) % 6, Nat.mod_lt _ (by norm_num)⟩
    have hle := hj₀_max j₅ (Finset.mem_univ j₅)
    have heq : planarRot60Pow j₅.val u = (EuclideanGeometry.planarRot60^[5]) w := by
      rw [planarRot60Pow_apply, show w = (EuclideanGeometry.planarRot60^[j₀.val]) u from
        planarRot60Pow_apply j₀.val u, ← Function.iterate_add_apply]
      dsimp only [j₅]; have hj := j₀.2
      by_cases h0 : j₀.val = 0
      · rw [h0]
      · have hmod : (j₀.val + 5) % 6 + 6 = 5 + j₀.val := by omega
        rw [← hmod, Function.iterate_add_apply, planarRot60_iter_six_eq]
    rwa [heq] at hle
  have hsector_w : Real.sqrt 3 * |w 1| ≤ w 0 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (EuclideanGeometry.planarRot60 w) 0 = w 0 / 2 - (Real.sqrt 3 / 2) * w 1 := by
      simp [EuclideanGeometry.planarRot60_apply]
    have h5 : ((EuclideanGeometry.planarRot60^[5]) w) 0 = w 0 / 2 + (Real.sqrt 3 / 2) * w 1 := by
      have h2 : ((EuclideanGeometry.planarRot60^[2]) w) 0 = -w 0 / 2 - (Real.sqrt 3 / 2) * w 1 := by
        simp [Function.iterate_succ_apply', EuclideanGeometry.planarRot60_apply]
        ring_nf; rw [h3]; ring
      change ((EuclideanGeometry.planarRot60^[3 + 2]) w) 0 = _
      rw [Function.iterate_add_apply, planarRot60_iter_three_eq_neg, PiLp.neg_apply, h2]; ring
    rw [h1] at hw_step1; rw [h5] at hw_step5
    rcases le_total 0 (w 1) with hw1 | hw1
    · rw [abs_of_nonneg hw1]; linarith
    · rw [abs_of_nonpos hw1]; linarith
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    if 0 ≤ w 1 then planarRot60Pow j₀.val else (planarRot60Pow j₀.val).trans planarReflX
  have hrot_symm : ∀ x ∈ hexSubmodule,
      (planarRot60Pow j₀.val).symm x ∈ hexSubmodule := fun x hx ↦ by
    have hinv : (planarRot60Pow j₀.val).symm x = planarRot60Pow (6 - j₀.val % 6) x := by
      apply (planarRot60Pow j₀.val).injective
      rw [(planarRot60Pow j₀.val).apply_symm_apply, planarRot60Pow_apply, planarRot60Pow_apply,
        ← Function.iterate_add_apply]
      have hj := j₀.2; rw [Nat.mod_eq_of_lt hj, show j₀.val + (6 - j₀.val) = 6 by omega]
      exact (planarRot60_iter_six_eq x).symm
    rw [hinv]; exact planarRot60Pow_mem_hexSubmodule _ hx
  have hT_mem : ∀ x ∈ hexSubmodule, T x ∈ hexSubmodule := fun x hx ↦ by
    dsimp only [T]; split_ifs
    · exact planarRot60Pow_mem_hexSubmodule j₀.val hx
    · exact planarReflX_mem_hexSubmodule (planarRot60Pow_mem_hexSubmodule j₀.val hx)
  have hTs_mem : ∀ x ∈ hexSubmodule, T.symm x ∈ hexSubmodule := fun x hx ↦ by
    dsimp only [T]; split_ifs
    · exact hrot_symm x hx
    · change (planarRot60Pow j₀.val).symm (planarReflX.symm x) ∈ hexSubmodule
      rw [show planarReflX.symm x = planarReflX x from by
        ext i; fin_cases i <;> simp [planarReflX_apply, planarReflX_symm_apply]]
      exact hrot_symm _ (planarReflX_mem_hexSubmodule hx)
  obtain ⟨hT_vor, hT_psi⟩ := latticeSymm_preserves_all hT_mem hTs_mem
  have hTu1_nn : 0 ≤ (T u) 1 := by
    dsimp only [T]; split_ifs with h
    · exact h
    · change -(w 1) ≥ 0; linarith
  have hTu_sec : Real.sqrt 3 * (T u) 1 ≤ (T u) 0 := by
    dsimp only [T]; split_ifs with h
    · change Real.sqrt 3 * w 1 ≤ w 0; rwa [abs_of_nonneg h] at hsector_w
    · change Real.sqrt 3 * (-(w 1)) ≤ w 0; rwa [abs_of_nonpos (le_of_not_ge h)] at hsector_w
  refine ⟨T, hT_vor u hu, T.norm_map u, by rw [T.norm_map, hv], T.inner_map_map u v,
    hT_psi α v u, ‖u‖, ⟨norm_nonneg u, norm_le_of_mem_hexVoronoiCell hu⟩, ?_⟩
  by_cases hu0 : ‖u‖ = 0
  · refine ⟨0, ⟨le_rfl, by positivity [Real.pi_pos]⟩, rfl, ?_⟩
    have hTu0 : T u = 0 := norm_eq_zero.mp (by rw [T.norm_map, hu0])
    ext i; fin_cases i <;> simp [hTu0, hu0]
  · have hρ_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hTu_sq : (T u) 0 ^ 2 + (T u) 1 ^ 2 = ‖u‖ ^ 2 := by
      have hn := EuclideanSpace.norm_sq_eq (T u)
      rw [T.norm_map, Fin.sum_univ_two] at hn; simp only [Real.norm_eq_abs, sq_abs] at hn
      exact hn.symm
    have hTu0_nn : 0 ≤ (T u) 0 := le_trans (by positivity) hTu_sec
    have hratio_le : (T u) 1 / ‖u‖ ≤ 1 / 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hTu_sec 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; rw [div_le_iff₀ hρ_pos]; nlinarith
    let θ : ℝ := Real.arcsin ((T u) 1 / ‖u‖)
    have hθ_lo : 0 ≤ θ := by
      rw [← Real.arcsin_zero]; exact Real.arcsin_le_arcsin (div_nonneg hTu1_nn hρ_pos.le)
    have hθ_hi : θ ≤ Real.pi / 6 := by
      have hpi6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
        rw [← Real.sin_pi_div_six]
        exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rw [← hpi6]; exact Real.arcsin_le_arcsin hratio_le
    refine ⟨θ, ⟨hθ_lo, hθ_hi⟩, rfl, ?_⟩
    have hsin : Real.sin θ = (T u) 1 / ‖u‖ :=
      Real.sin_arcsin (by linarith [div_nonneg hTu1_nn hρ_pos.le]) (by linarith)
    have hcos : Real.cos θ = (T u) 0 / ‖u‖ := by
      rw [Real.cos_arcsin, show 1 - ((T u) 1 / ‖u‖) ^ 2 = ((T u) 0 / ‖u‖) ^ 2 by
        field_simp [hu0]; linarith [hTu_sq], Real.sqrt_sq (div_nonneg hTu0_nn hρ_pos.le)]
    ext i; fin_cases i
    · change (T u) 0 = ‖u‖ * Real.cos θ; rw [hcos]; field_simp [hu0]
    · change (T u) 1 = ‖u‖ * Real.sin θ; rw [hsin]; field_simp [hu0]

end FirstShellAndSymmetry

/-! ### Claim C.2 (`claim:uvlarge`): large `|⟪u, v⟫|` -/

section ClaimC2

/-- Claim C.2 (`claim:uvlarge`): when `|⟪u, v⟫|` exceeds the large-inner-product threshold on
`hexVoronoiCell`, the origin contribution alone yields the coercivity bound with constant
`3 / 100`. -/
theorem psiFirstShell_sub_zero_ge_uv_large {α : ℝ} (hα : 0 < α)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ hexVoronoiCell)
    (huv : Real.sqrt (301 / 100) * rStar *
        Real.exp (Real.pi / (2 * α) * (‖u‖ ^ 2 - rStar ^ 2)) ≤ |⟪u, v⟫_ℝ|) :
    (3 / 100 : ℝ) * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      psiFirstShell α v u - psiFirstShell α v 0 := by
  have hshell_nn :
      0 ≤ ∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u‖ ^ 2) :=
    Finset.sum_nonneg fun s _ ↦ by positivity
  have horig : ⟪u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖u‖ ^ 2) -
      3 * rStar ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      psiFirstShell α v u - psiFirstShell α v 0 := by
    rw [psiFirstShell_def, psiFirstShell_zero hv]; linarith
  have hsq : (301 / 100 : ℝ) * rStar ^ 2 *
      Real.exp ((Real.pi / α) * (‖u‖ ^ 2 - rStar ^ 2)) ≤ ⟪u, v⟫_ℝ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity [rStar_pos]) huv 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul] at hpow
    have harg : (2 : ℕ) * (Real.pi / (2 * α) * (‖u‖ ^ 2 - rStar ^ 2)) =
        (Real.pi / α) * (‖u‖ ^ 2 - rStar ^ 2) := by push_cast; field_simp [hα.ne']
    rwa [harg] at hpow
  have hmul : (301 / 100 : ℝ) * rStar ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      ⟪u, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖u‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(Real.pi / α) * ‖u‖ ^ 2)).le
    rw [mul_assoc, ← Real.exp_add] at h
    have hexp : (Real.pi / α) * (‖u‖ ^ 2 - rStar ^ 2) + -(Real.pi / α) * ‖u‖ ^ 2 =
        -(Real.pi / α) * rStar ^ 2 := by ring
    rwa [hexp] at h
  have hu_sq : 3 * ‖u‖ ^ 2 ≤ rStar ^ 2 := by
    have hsq' := pow_le_pow_left₀ (norm_nonneg u) (norm_le_of_mem_hexVoronoiCell hu) 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq'; linarith
  have hexp_nn : 0 ≤ Real.exp (-(Real.pi / α) * rStar ^ 2) := (Real.exp_pos _).le
  nlinarith

end ClaimC2

/-! ### Lemma C.3 (`lem:pialphauverysmall`): small `|⟪u, v⟫|` and `(π / α) * ‖u‖ ≤ muStar` -/

section LemmaC3

private lemma sum_firstHexShell_odd {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ s, f (-s) = -f s) : ∑ s ∈ firstHexShell, f s = 0 := by
  have himg : firstHexShell.image Neg.neg = firstHexShell := by
    ext s; rw [Finset.mem_image]
    refine ⟨fun ⟨x, hx, he⟩ ↦ ?_,
      fun hs ↦ ⟨-s, firstHexShell_def ▸ neg_mem_regularHexagon (firstHexShell_def ▸ hs), neg_neg s⟩⟩
    exact he ▸ firstHexShell_def ▸ neg_mem_regularHexagon (firstHexShell_def ▸ hx)
  have hneg : ∑ s ∈ firstHexShell, f s = -(∑ s ∈ firstHexShell, f s) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]; simp_rw [hf, Finset.sum_neg_distrib]
  linarith

private lemma firstHexShell_cubic_taylor_ge {K : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    3 * rStar ^ 2 + (3 / 2) * K ^ 2 * rStar ^ 4 * ‖u‖ ^ 2 +
        ⟪u, v⟫_ℝ ^ 2 * (6 + 3 * K ^ 2 * rStar ^ 4 * (1 - 2 * K * ‖u‖ ^ 2) +
          6 * K * rStar ^ 2 * (K * ‖u‖ ^ 2 - 2)) ≤
      ∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-2 * K * ⟪s, u⟫_ℝ) := by
  refine le_trans ?_ (Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (cubic_taylor_le_exp (-2 * K * ⟪s, u⟫_ℝ)) (sq_nonneg _))
  let ev : EuclideanSpace ℝ (Fin 2) → ℝ := fun s ↦
    ⟪u, v⟫_ℝ ^ 2 + ⟪s, v⟫_ℝ ^ 2 + (-4 * K * ⟪u, v⟫_ℝ) * (⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ) +
      (2 * K ^ 2 * ⟪u, v⟫_ℝ ^ 2) * ⟪s, u⟫_ℝ ^ 2 + (2 * K ^ 2) * (⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 2) +
      (-(8 / 3) * K ^ 3 * ⟪u, v⟫_ℝ) * (⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ ^ 3)
  let od : EuclideanSpace ℝ (Fin 2) → ℝ := fun s ↦
    2 * ⟪s, v⟫_ℝ * ⟪u, v⟫_ℝ - 2 * K * ⟪u, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ -
      2 * K * ⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ + 4 * K ^ 2 * ⟪u, v⟫_ℝ * ⟪s, v⟫_ℝ * ⟪s, u⟫_ℝ ^ 2 -
      (4 / 3) * K ^ 3 * ⟪u, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 3 -
      (4 / 3) * K ^ 3 * ⟪s, v⟫_ℝ ^ 2 * ⟪s, u⟫_ℝ ^ 3
  have hdecomp : ∀ s, ⟪s + u, v⟫_ℝ ^ 2 * (1 + (-2 * K * ⟪s, u⟫_ℝ) + (-2 * K * ⟪s, u⟫_ℝ) ^ 2 / 2 +
      (-2 * K * ⟪s, u⟫_ℝ) ^ 3 / 6) = ev s + od s := fun s ↦ by
    rw [inner_add_left]; dsimp only [ev, od]; ring
  simp_rw [hdecomp, Finset.sum_add_distrib]
  rw [sum_firstHexShell_odd (f := od) fun s ↦ by dsimp only [od]; simp; ring, add_zero]
  dsimp only [ev]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_const, card_firstHexShell, nsmul_eq_mul, firstHexShell_def,
    sum_regularHexagon_inner_sq, sum_regularHexagon_inner_mul_inner, sum_regularHexagon_inner_sq,
    sum_regularHexagon_inner_sq_mul_inner_sq, sum_regularHexagon_inner_mul_inner_cube,
    norm_hexSigma, hv]
  norm_num; ring_nf; exact le_rfl

private noncomputable def gammaC3 (K y : ℝ) : ℝ :=
  6 + 3 * K ^ 2 * rStar ^ 4 * (1 - 2 * K * y) + 6 * K * rStar ^ 2 * (K * y - 2)

private noncomputable def AC3 (K y : ℝ) : ℝ :=
  (301 / 100) * rStar ^ 2 * Real.exp (K * (y - rStar ^ 2))

private noncomputable def phi1C3 (K y : ℝ) : ℝ :=
  3 * rStar ^ 2 + (3 / 2) * K ^ 2 * rStar ^ 4 * y -
    3 * rStar ^ 2 * Real.exp (K * y) - (1 / 100) * y * Real.exp (K * y)

private noncomputable def phi2C3 (K y : ℝ) : ℝ := phi1C3 K y + AC3 K y * gammaC3 K y

private lemma AC3_hasDerivAt (K y : ℝ) : HasDerivAt (AC3 K) (K * AC3 K y) y :=
  (((Real.hasDerivAt_exp (K * (y - rStar ^ 2))).comp y
    (((hasDerivAt_id y).sub_const (rStar ^ 2)).const_mul K)).const_mul
    ((301 / 100) * rStar ^ 2)).congr_deriv (by dsimp only [AC3]; ring)

private lemma phi1C3_hasDerivAt (K y : ℝ) :
    HasDerivAt (phi1C3 K) ((3 / 2) * K ^ 2 * rStar ^ 4 -
      (3 * K * rStar ^ 2 + 1 / 100 + (1 / 100) * K * y) * Real.exp (K * y)) y := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (K * t)) (K * Real.exp (K * y)) y :=
    ((Real.hasDerivAt_exp (K * y)).comp y ((hasDerivAt_id y).const_mul K)).congr_deriv (by ring)
  have hlin := ((hasDerivAt_id y).const_mul ((3 / 2) * K ^ 2 * rStar ^ 4)).const_add (3 * rStar ^ 2)
  exact ((hlin.sub (hexp.const_mul (3 * rStar ^ 2))).sub
    (((hasDerivAt_id y).const_mul (1 / 100 : ℝ)).mul hexp)).congr_deriv (by dsimp only [id]; ring)

private lemma phi1C3_deriv_hasDerivAt (K y : ℝ) :
    HasDerivAt (fun t ↦ (3 / 2) * K ^ 2 * rStar ^ 4 -
        (3 * K * rStar ^ 2 + 1 / 100 + (1 / 100) * K * t) * Real.exp (K * t))
      (-(3 * K ^ 2 * rStar ^ 2 + (2 / 100) * K + (1 / 100) * K ^ 2 * y) * Real.exp (K * y)) y := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (K * t)) (K * Real.exp (K * y)) y :=
    ((Real.hasDerivAt_exp (K * y)).comp y ((hasDerivAt_id y).const_mul K)).congr_deriv (by ring)
  have hcoef := ((hasDerivAt_id y).const_mul ((1 / 100) * K)).const_add
    (3 * K * rStar ^ 2 + 1 / 100)
  exact ((hcoef.mul hexp).const_sub ((3 / 2) * K ^ 2 * rStar ^ 4)).congr_deriv
    (by dsimp only [id]; ring)

private lemma phi2C3_endpoint_nonneg {K : ℝ} (hK : K0 ≤ K) :
    0 ≤ phi1C3 K (muStar ^ 2 / K ^ 2) ∧ 0 ≤ phi2C3 K (muStar ^ 2 / K ^ 2) := by
  have hK_pos : 0 < K := lt_of_lt_of_le K0_pos hK
  let B : ℝ := 3 * (2 + 2 * rStar ^ 2 * muStar ^ 2 + rStar ^ 4 * muStar ^ 4)
  have hB_pos : 0 < B := by dsimp only [B]; positivity [rStar_pos, muStar_pos]
  have hG_lb : -B ≤ gammaC3 K (muStar ^ 2 / K ^ 2) := by
    have hid : gammaC3 K (muStar ^ 2 / K ^ 2) + B =
        3 * (K * rStar ^ 2 - 2 - rStar ^ 2 * muStar ^ 2) ^ 2 := by
      dsimp only [gammaC3, B]; field_simp [hK_pos.ne']; ring
    nlinarith [sq_nonneg (K * rStar ^ 2 - 2 - rStar ^ 2 * muStar ^ 2)]
  have hA_pos : 0 < AC3 K (muStar ^ 2 / K ^ 2) := by dsimp only [AC3]; positivity [rStar_pos]
  have hdiv : muStar ^ 2 / K ≤ muStar ^ 2 / K0 := div_le_div_of_nonneg_left (sq_nonneg _) K0_pos hK
  have hA_le : AC3 K (muStar ^ 2 / K ^ 2) ≤
      (301 / 100) * rStar ^ 2 * Real.exp (muStar ^ 2 / K0 - K0 * rStar ^ 2) := by
    dsimp only [AC3]
    rw [show K * (muStar ^ 2 / K ^ 2 - rStar ^ 2) = muStar ^ 2 / K - K * rStar ^ 2 by
      field_simp [hK_pos.ne']]
    have hmul : K0 * rStar ^ 2 ≤ K * rStar ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    gcongr
  have hexp_le : Real.exp (K * (muStar ^ 2 / K ^ 2)) ≤ Real.exp (muStar ^ 2 / K0) := by
    rw [show K * (muStar ^ 2 / K ^ 2) = muStar ^ 2 / K by field_simp [hK_pos.ne']]
    exact Real.exp_le_exp.mpr hdiv
  have hinv_le : muStar ^ 2 / K ^ 2 ≤ muStar ^ 2 / K0 ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos K0_pos) (pow_le_pow_left₀ K0_pos.le hK 2)
  have hmain : 0 ≤ phi1C3 K (muStar ^ 2 / K ^ 2) - AC3 K (muStar ^ 2 / K ^ 2) * B := by
    have hnum := lemmaC3_endpoint_nonneg
    have ht1 := mul_le_mul_of_nonneg_right hA_le hB_pos.le
    have ht2 : 3 * rStar ^ 2 * Real.exp (K * (muStar ^ 2 / K ^ 2)) ≤
        3 * rStar ^ 2 * Real.exp (muStar ^ 2 / K0) := by gcongr
    have ht3 : (1 / 100) * (muStar ^ 2 / K ^ 2) * Real.exp (K * (muStar ^ 2 / K ^ 2)) ≤
        (1 / 100) * (muStar ^ 2 / K0 ^ 2) * Real.exp (muStar ^ 2 / K0) := by gcongr
    dsimp only [phi1C3]
    rw [show (3 / 2) * K ^ 2 * rStar ^ 4 * (muStar ^ 2 / K ^ 2) = (3 / 2) * rStar ^ 4 * muStar ^ 2
      by field_simp [hK_pos.ne']]
    dsimp only [B] at ht1 hnum ⊢; linarith
  exact ⟨by nlinarith, by dsimp only [phi2C3]; nlinarith⟩

/-- Lemma C.3 (`lem:pialphauverysmall`): in the small-`α` regime `0 < α ≤ alphaBar`, if
`|⟪u, v⟫|` is below the large-inner-product threshold and `(π / α) * ‖u‖ ≤ muStar` (which
automatically implies `‖u‖ ≤ rho0 ≤ rStar / 2` and hence `u ∈ hexVoronoiCell`), then
`(1 / 100) * ‖u‖² * exp (-(π / α) * r_*²) ≤ psiFirstShell α v u - psiFirstShell α v 0`. -/
theorem psiFirstShell_sub_zero_ge_u_small {α : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) {u : EuclideanSpace ℝ (Fin 2)}
    (huv : |⟪u, v⟫_ℝ| ≤ Real.sqrt (301 / 100) * rStar *
        Real.exp (Real.pi / (2 * α) * (‖u‖ ^ 2 - rStar ^ 2)))
    (hu_small : (Real.pi / α) * ‖u‖ ≤ muStar) :
    (1 / 100 : ℝ) * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      psiFirstShell α v u - psiFirstShell α v 0 := by
  let K : ℝ := Real.pi / α; let y : ℝ := ‖u‖ ^ 2; let ymax : ℝ := muStar ^ 2 / K ^ 2
  have hK_ge : K0 ≤ K := by rw [K0_def]; exact div_le_div_of_nonneg_left Real.pi_pos.le hα0 hα
  have hK_pos : 0 < K := lt_of_lt_of_le K0_pos hK_ge
  have hy_le : y ≤ ymax := by
    have hsq := pow_le_pow_left₀ (by positivity) hu_small 2; rw [mul_pow] at hsq
    exact (le_div_iff₀ (sq_pos_of_pos hK_pos)).mpr (by dsimp only [K, y] at hsq ⊢; linarith)
  have huv_sq : ⟪u, v⟫_ℝ ^ 2 ≤ AC3 K y := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) huv 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul] at hsq
    rwa [show (2 : ℕ) * (Real.pi / (2 * α) * (‖u‖ ^ 2 - rStar ^ 2)) = K * (y - rStar ^ 2) by
      dsimp only [K, y]; push_cast; field_simp [hα0.ne']] at hsq
  obtain ⟨hphi1_end, hphi2_end⟩ := phi2C3_endpoint_nonneg hK_ge
  have hphi1_nn : ∀ t ∈ Set.Icc 0 ymax, 0 ≤ phi1C3 K t :=
    nonneg_of_concave_on_Icc (fun t _ ↦ phi1C3_hasDerivAt K t)
      (fun t _ ↦ phi1C3_deriv_hasDerivAt K t)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := ht.1
        linarith [show 0 ≤ (3 * K ^ 2 * rStar ^ 2 + (2 / 100) * K + (1 / 100) * K ^ 2 * t) *
          Real.exp (K * t) by positivity])
      (by simp [phi1C3]) hphi1_end
  have hphi_at_y : 0 ≤ 3 * rStar ^ 2 + (3 / 2) * K ^ 2 * rStar ^ 4 * y +
      ⟪u, v⟫_ℝ ^ 2 * gammaC3 K y - 3 * rStar ^ 2 * Real.exp (K * y) -
      (1 / 100) * y * Real.exp (K * y) := by
    rcases le_total 0 (gammaC3 K y) with hG | hG
    · have h1 := hphi1_nn y ⟨sq_nonneg _, hy_le⟩
      dsimp only [phi1C3] at h1; linarith [mul_nonneg (sq_nonneg ⟪u, v⟫_ℝ) hG]
    · have hKr : 2 + Real.sqrt 2 < K * rStar ^ 2 := by
        nlinarith [K0_mul_rStar_sq_gt_two_add_sqrt_two, sq_nonneg rStar]
      let c₀ : ℝ := 6 + 3 * K ^ 2 * rStar ^ 4 - 12 * K * rStar ^ 2
      let c₁ : ℝ := 6 * K ^ 2 * rStar ^ 2 * (K * rStar ^ 2 - 1)
      have hG_eq : ∀ t : ℝ, gammaC3 K t = c₀ - c₁ * t := fun t ↦ by
        dsimp only [gammaC3, c₀, c₁]; ring
      have hc₀_pos : 0 < c₀ := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hid : c₀ = 3 * ((K * rStar ^ 2 - 2) ^ 2 - 2) := by dsimp only [c₀]; ring
        nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
      have hc₁_pos : 0 < c₁ := by
        have h1 : 0 < K * rStar ^ 2 - 1 := by
          linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
        dsimp only [c₁]; positivity [rStar_pos]
      let y₀ : ℝ := c₀ / c₁
      have hy₀_pos : 0 < y₀ := div_pos hc₀_pos hc₁_pos
      have hGy₀ : gammaC3 K y₀ = 0 := by rw [hG_eq]; dsimp only [y₀]; field_simp [hc₁_pos.ne']; ring
      have hy₀_le_y : y₀ ≤ y := (div_le_iff₀ hc₁_pos).mpr (by rw [hG_eq] at hG; linarith)
      have hG_deriv : ∀ t : ℝ, HasDerivAt (gammaC3 K) (-c₁) t := fun t ↦ by
        rw [show gammaC3 K = fun s ↦ c₀ - c₁ * s from funext hG_eq]
        exact (((hasDerivAt_id t).const_mul c₁).const_sub c₀).congr_deriv (by ring)
      have hphi2_y0 : 0 ≤ phi2C3 K y₀ := by
        rw [phi2C3, hGy₀, mul_zero, add_zero]
        exact hphi1_nn y₀ ⟨hy₀_pos.le, hy₀_le_y.trans hy_le⟩
      have hphi2_nn : 0 ≤ phi2C3 K y := nonneg_of_concave_on_Icc (f := phi2C3 K)
        (f' := fun t ↦ (3 / 2) * K ^ 2 * rStar ^ 4 -
          (3 * K * rStar ^ 2 + 1 / 100 + (1 / 100) * K * t) * Real.exp (K * t) +
          (K * gammaC3 K t - c₁) * AC3 K t)
        (f'' := fun t ↦
          -(3 * K ^ 2 * rStar ^ 2 + (2 / 100) * K + (1 / 100) * K ^ 2 * t) * Real.exp (K * t) +
          K * AC3 K t * (K * gammaC3 K t - 2 * c₁)) (a := y₀) (b := ymax)
        (fun t _ ↦ ((phi1C3_hasDerivAt K t).add
          ((AC3_hasDerivAt K t).mul (hG_deriv t))).congr_deriv (by ring))
        (fun t _ ↦ ((phi1C3_deriv_hasDerivAt K t).add
          ((((hG_deriv t).const_mul K).sub_const c₁).mul (AC3_hasDerivAt K t))).congr_deriv
            (by ring))
        (fun t ht ↦ by
          have ht0 : 0 ≤ t := hy₀_pos.le.trans ht.1
          have hGt : gammaC3 K t ≤ 0 := by rw [hG_eq]; linarith [(div_le_iff₀ hc₁_pos).mp ht.1]
          have hAt : 0 < AC3 K t := by dsimp only [AC3]; positivity [rStar_pos]
          have h1 : 0 ≤ (3 * K ^ 2 * rStar ^ 2 + (2 / 100) * K + (1 / 100) * K ^ 2 * t) *
              Real.exp (K * t) := by positivity
          have h2 : K * AC3 K t * (K * gammaC3 K t - 2 * c₁) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK_pos.le hAt.le) (by nlinarith)
          linarith)
        hphi2_y0 hphi2_end y ⟨hy₀_le_y, hy_le⟩
      dsimp only [phi2C3, phi1C3] at hphi2_nn
      linarith [mul_le_mul_of_nonpos_right huv_sq hG]
  have hsum_ge := firstHexShell_cubic_taylor_ge (K := K) hv u
  have hcomb : (3 * rStar ^ 2 + (1 / 100) * y) * Real.exp (K * y) ≤
      ∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-2 * K * ⟪s, u⟫_ℝ) := by
    dsimp only [gammaC3, y] at hphi_at_y ⊢; linarith
  have hfactor : ∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s + u‖ ^ 2) =
      (∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-2 * K * ⟪s, u⟫_ℝ)) *
        Real.exp (-K * y - K * rStar ^ 2) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [mul_assoc, ← Real.exp_add, norm_add_sq_real, (mem_firstHexShell_iff.mp hs).2]
    congr 2; dsimp only [y]; ring
  have hshell_lb : (3 * rStar ^ 2 + (1 / 100) * y) * Real.exp (-K * rStar ^ 2) ≤
      ∑ s ∈ firstHexShell, ⟪s + u, v⟫_ℝ ^ 2 * Real.exp (-K * ‖s + u‖ ^ 2) := by
    rw [hfactor]
    have h := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-K * y - K * rStar ^ 2)).le
    rw [mul_assoc, ← Real.exp_add] at h
    rwa [show K * y + (-K * y - K * rStar ^ 2) = -K * rStar ^ 2 by ring] at h
  have hge := psiFirstShell_sub_zero_ge_sum_shell α hv u
  have hKneg : ∀ t : ℝ, -(Real.pi / α) * t = -K * t := fun _ ↦ rfl
  simp_rw [hKneg] at hge ⊢; dsimp only [y] at hshell_lb; linarith

end LemmaC3

/-! ### Lemma C.4 (`lem:uvsmallularge`): small `|⟪u, v⟫|` and `(π / α) * ‖u‖ ≥ muStar` -/

section LemmaC4

/-- Maximal admissible parameter `α_max(ρ) = min (ᾱ, π ρ / μ_*)` from `alphamax`. -/
noncomputable def alphaMaxC4 (ρ : ℝ) : ℝ := min alphaBar (Real.pi * ρ / muStar)

theorem alphaMaxC4_def (ρ : ℝ) : alphaMaxC4 ρ = min alphaBar (Real.pi * ρ / muStar) := by rfl

private lemma alphaMaxC4_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < alphaMaxC4 ρ :=
  lt_min alphaBar_pos (div_pos (mul_pos Real.pi_pos hρ) muStar_pos)

private lemma alphaMaxC4_eq_of_le_rho0 {ρ : ℝ} (hρ : ρ ≤ rho0) :
    alphaMaxC4 ρ = Real.pi * ρ / muStar := by
  rw [alphaMaxC4_def]; refine min_eq_right ?_
  rw [rho0_def, le_div_iff₀ Real.pi_pos] at hρ; rw [div_le_iff₀ muStar_pos]; linarith

private lemma alphaMaxC4_eq_of_rho0_le {ρ : ℝ} (hρ : rho0 ≤ ρ) : alphaMaxC4 ρ = alphaBar := by
  rw [alphaMaxC4_def]; refine min_eq_left ?_
  rw [rho0_def, div_le_iff₀ Real.pi_pos] at hρ; rw [le_div_iff₀ muStar_pos]; linarith

private noncomputable def kappaBranch1 (ρ : ℝ) : ℝ :=
  Real.sqrt (301 / 100) * rStar * ρ⁻¹ * Real.exp ((muStar / 2) * (ρ - rStar ^ 2 * ρ⁻¹))

private noncomputable def kappaBranch2 (ρ : ℝ) : ℝ :=
  Real.sqrt (301 / 100) * rStar * ρ⁻¹ * Real.exp ((K0 / 2) * (ρ ^ 2 - rStar ^ 2))

private lemma kappaC4_eq_branch1 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ rho0) :
    kappaC4 ρ = kappaBranch1 ρ := by
  rw [kappaC4_def, ← alphaMaxC4_def, alphaMaxC4_eq_of_le_rho0 hρ, kappaBranch1,
    show Real.pi / (2 * (Real.pi * ρ / muStar)) * (ρ ^ 2 - rStar ^ 2) =
      (muStar / 2) * (ρ - rStar ^ 2 * ρ⁻¹) by
      field_simp [Real.pi_ne_zero, muStar_pos.ne', hρ0.ne'], div_eq_mul_inv]
  ring

private lemma kappaC4_eq_branch2 {ρ : ℝ} (hρ : rho0 ≤ ρ) : kappaC4 ρ = kappaBranch2 ρ := by
  rw [kappaC4_def, ← alphaMaxC4_def, alphaMaxC4_eq_of_rho0_le hρ, kappaBranch2, K0_def,
    div_eq_mul_inv]
  congr 1; · ring
  · congr 1; field_simp [alphaBar_pos.ne']

private lemma kappaBranch1_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt kappaBranch1
      (kappaBranch1 ρ * ((muStar / 2) * ρ ^ 2 - ρ + (muStar / 2) * rStar ^ 2) / ρ ^ 2) ρ := by
  have hinv := hasDerivAt_inv hρ.ne'
  have harg : HasDerivAt (fun t : ℝ ↦ (muStar / 2) * (t - rStar ^ 2 * t⁻¹))
      ((muStar / 2) * (1 + rStar ^ 2 * (ρ ^ 2)⁻¹)) ρ :=
    (((hasDerivAt_id ρ).sub (hinv.const_mul (rStar ^ 2))).const_mul (muStar / 2)).congr_deriv
      (by ring)
  refine ((hinv.const_mul (Real.sqrt (301 / 100) * rStar)).mul harg.exp).congr_deriv ?_
  dsimp only [kappaBranch1]; field_simp [hρ.ne']; ring

private lemma kappaBranch2_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt kappaBranch2 (kappaBranch2 ρ * (K0 * ρ ^ 2 - 1) / ρ) ρ := by
  have hinv := hasDerivAt_inv hρ.ne'
  have harg : HasDerivAt (fun t : ℝ ↦ (K0 / 2) * (t ^ 2 - rStar ^ 2)) (K0 * ρ) ρ :=
    (((hasDerivAt_pow 2 ρ).sub_const (rStar ^ 2)).const_mul (K0 / 2)).congr_deriv (by ring)
  refine ((hinv.const_mul (Real.sqrt (301 / 100) * rStar)).mul harg.exp).congr_deriv ?_
  dsimp only [kappaBranch2]; field_simp [hρ.ne']; ring

private lemma kappaBranch1_deriv_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < kappaBranch1 ρ * ((muStar / 2) * ρ ^ 2 - ρ + (muStar / 2) * rStar ^ 2) / ρ ^ 2 := by
  have hb_pos : 0 < kappaBranch1 ρ := by dsimp only [kappaBranch1]; positivity [rStar_pos]
  have hμr : 1 < muStar * rStar := by rw [muStar_def]; nlinarith [rStar_gt]
  have hquad : 0 < (muStar / 2) * ρ ^ 2 - ρ + (muStar / 2) * rStar ^ 2 := by
    have : 0 ≤ (muStar / 2) * (ρ - rStar) ^ 2 := by positivity [muStar_pos]
    nlinarith [show (muStar / 2) * ρ ^ 2 - ρ + (muStar / 2) * rStar ^ 2 =
      (muStar / 2) * (ρ - rStar) ^ 2 + (muStar * rStar - 1) * ρ by ring]
  positivity

private lemma K0_mul_rho0_sq_ge_one : 1 ≤ K0 * rho0 ^ 2 := by
  have hsq : K0 ≤ muStar ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg K0) sqrt_K0_le_muStar 2
    rwa [Real.sq_sqrt K0_pos.le] at h
  rw [show K0 * rho0 ^ 2 = muStar ^ 2 / K0 by
    rw [K0_def, rho0_def]; field_simp [Real.pi_ne_zero, alphaBar_pos.ne'], one_le_div K0_pos]
  exact hsq

/-- Claim C.4.3 (`claim:studykappa`): `kappaC4` is strictly increasing on `(0, rStar / √3]` and
bounded above by `337 / 1000`. -/
theorem claim_studykappa :
    StrictMonoOn kappaC4 (Set.Ioc 0 (rStar / Real.sqrt 3)) ∧
      ∀ ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3), kappaC4 ρ ≤ 337 / 1000 := by
  have hmono : StrictMonoOn kappaC4 (Set.Ioi 0) := by
    intro x hx y hy hxy
    have h1 : ∀ a b, 0 < a → a < b → b ≤ rho0 → kappaC4 a < kappaC4 b := fun a b ha hab hb ↦ by
      rw [kappaC4_eq_branch1 ha (hab.le.trans hb), kappaC4_eq_branch1 (ha.trans hab) hb]
      exact strictMonoOn_of_hasDerivAt_pos (a := a) (b := b)
        (fun t ht ↦ kappaBranch1_hasDerivAt (lt_of_lt_of_le ha ht.1))
        (fun t ht ↦ kappaBranch1_deriv_pos (lt_trans ha ht.1)) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    have h2 : ∀ a b, rho0 ≤ a → a < b → kappaC4 a < kappaC4 b := fun a b ha hab ↦ by
      rw [kappaC4_eq_branch2 ha, kappaC4_eq_branch2 (ha.trans hab.le)]
      exact strictMonoOn_of_hasDerivAt_pos (a := a) (b := b)
        (fun t ht ↦ kappaBranch2_hasDerivAt (lt_of_lt_of_le (lt_of_lt_of_le rho0_pos ha) ht.1))
        (fun t ht ↦ by
          have ht_gt : rho0 < t := lt_of_le_of_lt ha ht.1
          have ht0 : 0 < t := lt_trans rho0_pos ht_gt
          have hb : 0 < kappaBranch2 t := by dsimp only [kappaBranch2]; positivity [rStar_pos]
          have hK_gt : 1 < K0 * t ^ 2 := by nlinarith [K0_mul_rho0_sq_ge_one, K0_pos, rho0_pos]
          exact div_pos (mul_pos hb (sub_pos.mpr hK_gt)) ht0) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    rcases le_total y rho0 with hyr | hry; · exact h1 x y hx hxy hyr
    rcases le_total rho0 x with hrx | hxr; · exact h2 x y hrx hxy
    rcases eq_or_lt_of_le hxr with rfl | hxl; · exact h2 rho0 y le_rfl hxy
    rcases eq_or_lt_of_le hry with rfl | hyl; · exact h1 x rho0 hx hxy le_rfl
    exact lt_trans (h1 x rho0 hx hxl le_rfl) (h2 rho0 y le_rfl hyl)
  have hmono_Ioc := hmono.mono (fun _ (h : _ ∈ Set.Ioc 0 (rStar / Real.sqrt 3)) ↦ h.1)
  exact ⟨hmono_Ioc, fun ρ hρ ↦ (hmono_Ioc.monotoneOn hρ
    ⟨div_pos rStar_pos (Real.sqrt_pos.mpr (by norm_num)), le_rfl⟩ hρ.2).trans kappaC4_vertex_le⟩

private lemma sqrt_three_mul_lt_sqrt_one_sub_sq {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 337 / 1000) :
    Real.sqrt 3 * κ < Real.sqrt (1 - κ ^ 2) :=
  Real.lt_sqrt_of_sq_lt (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith)

/-- Claim C.4.4 (`claim:positivityMM`): the constrained prefactor
`r_* sin φ √(1 - κ(ρ)²) - |ρ - r_* cos φ| κ(ρ)` is strictly positive for all
`ρ ∈ (0, r_* / √3]` and `φ ∈ [π / 6, π / 3]`. -/
theorem claim_positivityMM {ρ φ : ℝ}
    (hρ : ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3))
    (hφ : φ ∈ Set.Icc (Real.pi / 6) (Real.pi / 3)) :
    0 < rStar * Real.sin φ * Real.sqrt (1 - kappaC4 ρ ^ 2) -
      |ρ - rStar * Real.cos φ| * kappaC4 ρ := by
  have hκ_pos : 0 < kappaC4 ρ := kappaC4_pos hρ.1
  have hsin_ge : 1 / 2 ≤ Real.sin φ := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [hφ.2, Real.pi_pos]) hφ.1
  have hcos_ge : 1 / 2 ≤ Real.cos φ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ.1, Real.pi_pos])
      (by linarith [Real.pi_pos]) hφ.2
  have hcos_le : Real.cos φ ≤ Real.sqrt 3 / 2 := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [hφ.2, Real.pi_pos]) hφ.1
  have hρ_le : ρ ≤ Real.sqrt 3 / 2 * rStar := hρ.2.trans
    ((div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
      (by nlinarith [rStar_pos, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]))
  have habs_le : |ρ - rStar * Real.cos φ| ≤ Real.sqrt 3 / 2 * rStar :=
    abs_le.mpr ⟨by nlinarith [hρ.1, rStar_pos], by nlinarith [rStar_pos]⟩
  have hsqrt_gt := sqrt_three_mul_lt_sqrt_one_sub_sq hκ_pos.le (claim_studykappa.2 ρ hρ)
  have hterm1 := mul_le_mul_of_nonneg_right (by nlinarith [rStar_pos] :
    (1 / 2) * rStar ≤ rStar * Real.sin φ) (Real.sqrt_nonneg (1 - kappaC4 ρ ^ 2))
  have hterm2 := mul_le_mul_of_nonneg_right habs_le hκ_pos.le
  nlinarith [rStar_pos]

/-- Angular single-vertex lower-bound function `H(ρ, φ)` (`Hm`, L2124) from Lemma C.4. -/
noncomputable def H_C4 (ρ φ : ℝ) : ℝ :=
  (rStar * Real.sin φ * Real.sqrt (1 - kappaC4 ρ ^ 2) -
      |ρ - rStar * Real.cos φ| * kappaC4 ρ) ^ 2 *
    Real.exp (Real.pi / alphaMaxC4 ρ * (2 * rStar * ρ * Real.cos φ - ρ ^ 2))

theorem H_C4_def (ρ φ : ℝ) :
    H_C4 ρ φ =
      (rStar * Real.sin φ * Real.sqrt (1 - kappaC4 ρ ^ 2) -
          |ρ - rStar * Real.cos φ| * kappaC4 ρ) ^ 2 *
        Real.exp (Real.pi / alphaMaxC4 ρ * (2 * rStar * ρ * Real.cos φ - ρ ^ 2)) := by rfl

private lemma H_C4_pi_div_three (ρ : ℝ) : H_C4 ρ (Real.pi / 3) = ImC4 ρ := by
  rw [H_C4_def, ImC4_def, MTildeC4_def, alphaMaxC4_def, Real.sin_pi_div_three,
    Real.cos_pi_div_three]
  congr 1; · congr 1; ring_nf
  · congr 2; ring

private lemma antitoneOn_T_branch {A c d a b : ℝ} (hA : 0 < A)
    (ha : 0 ≤ a) (hb : b ≤ Real.pi / 2) (hac : 0 ≤ a + c) (hbc : b + c ≤ Real.pi / 2)
    (hM_nn : ∀ t ∈ Set.Icc a b, 0 ≤ rStar * Real.sin (t + c) + d) :
    AntitoneOn (fun t ↦ rStar * Real.cos (t + c) - A * (rStar * Real.sin (t + c) + d) * Real.sin t)
      (Set.Icc a b) := by
  intro x hx y hy hxy
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1])
    (by linarith [hy.2, Real.pi_pos]) (by linarith : x + c ≤ y + c)
  have hsin_c := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos])
    (by linarith [hy.2]) (by linarith : x + c ≤ y + c)
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos])
    (by linarith [hy.2]) hxy
  have hsinx_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
    (by linarith [hx.2, Real.pi_pos])
  have hM_le : rStar * Real.sin (x + c) + d ≤ rStar * Real.sin (y + c) + d := by
    nlinarith [rStar_pos]
  nlinarith [rStar_pos, mul_le_mul hM_le hsin hsinx_nn ((hM_nn x hx).trans hM_le)]

private lemma H_C4_endpoints_le {ρ φ : ℝ}
    (hρ : ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3))
    (hφ : φ ∈ Set.Icc (Real.pi / 6) (Real.pi / 3)) :
    min (H_C4 ρ (Real.pi / 6)) (H_C4 ρ (Real.pi / 3)) ≤ H_C4 ρ φ := by
  set κ := kappaC4 ρ
  have hκ_pos : 0 < κ := kappaC4_pos hρ.1
  have hκ_le : κ ≤ 337 / 1000 := claim_studykappa.2 ρ hρ
  set δ := Real.arcsin κ
  have hδ_pos : 0 < δ := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hκ_pos (by linarith)
  have hδ_lt : δ < Real.pi / 6 := by
    have hpi6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← hpi6]; exact Real.arcsin_lt_arcsin (by linarith) (by linarith) (by norm_num)
  have hsinδ : Real.sin δ = κ := Real.sin_arcsin (by linarith) (by linarith)
  have hcosδ : Real.cos δ = Real.sqrt (1 - κ ^ 2) := Real.cos_arcsin κ
  set A := Real.pi * rStar * ρ / alphaMaxC4 ρ
  have hA_pos : 0 < A :=
    div_pos (mul_pos (mul_pos Real.pi_pos rStar_pos) hρ.1) (alphaMaxC4_pos hρ.1)
  let E : ℝ → ℝ := fun t ↦ Real.exp (Real.pi / alphaMaxC4 ρ * (2 * rStar * ρ * Real.cos t - ρ ^ 2))
  let M₁ : ℝ → ℝ := fun t ↦ rStar * Real.sin (t + (-δ)) + ρ * κ
  let M₂ : ℝ → ℝ := fun t ↦ rStar * Real.sin (t + δ) + (-(ρ * κ))
  let H₁ : ℝ → ℝ := fun t ↦ M₁ t ^ 2 * E t; let H₂ : ℝ → ℝ := fun t ↦ M₂ t ^ 2 * E t
  let w₁ : ℝ → ℝ := fun t ↦ 2 * M₁ t * E t; let w₂ : ℝ → ℝ := fun t ↦ 2 * M₂ t * E t
  let T₁ : ℝ → ℝ := fun t ↦ rStar * Real.cos (t + (-δ)) - A * M₁ t * Real.sin t
  let T₂ : ℝ → ℝ := fun t ↦ rStar * Real.cos (t + δ) - A * M₂ t * Real.sin t
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (-2 * A * Real.sin t * E t) t := fun t ↦
    ((((Real.hasDerivAt_cos t).const_mul (2 * rStar * ρ)).sub_const (ρ ^ 2)).const_mul
      (Real.pi / alphaMaxC4 ρ)).exp.congr_deriv (by dsimp only [A, E]; ring)
  have hH_deriv : ∀ (c d t : ℝ),
      HasDerivAt (fun s ↦ (rStar * Real.sin (s + c) + d) ^ 2 * E s)
        ((2 * (rStar * Real.sin (t + c) + d) * E t) *
          (rStar * Real.cos (t + c) - A * (rStar * Real.sin (t + c) + d) * Real.sin t)) t := by
    intro c d t
    have hM := (((Real.hasDerivAt_sin (t + c)).comp t ((hasDerivAt_id t).add_const c)).const_mul
      rStar).add_const d
    exact ((hM.pow 2).mul (hE_deriv t)).congr_deriv
      (by dsimp only [Pi.pow_apply, Function.comp_apply, id_eq]; ring)
  have hH_eq_H₁ : ∀ t, ρ ≤ rStar * Real.cos t → H_C4 ρ t = H₁ t := fun t ht ↦ by
    rw [H_C4_def]; dsimp only [H₁, M₁, E]
    rw [abs_of_nonpos (sub_nonpos.mpr ht), show t + -δ = t - δ by ring, Real.sin_sub, hcosδ, hsinδ]
    congr 2; ring
  have hH_eq_H₂ : ∀ t, rStar * Real.cos t ≤ ρ → H_C4 ρ t = H₂ t := fun t ht ↦ by
    rw [H_C4_def]; dsimp only [H₂, M₂, E]
    rw [abs_of_nonneg (sub_nonneg.mpr ht), Real.sin_add, hcosδ, hsinδ]; congr 2; ring
  have hM₁_pos : ∀ t ∈ Set.Icc (Real.pi / 6) (Real.pi / 3), 0 < M₁ t := fun t ht ↦ by
    have hsin_nn : 0 ≤ Real.sin (t + (-δ)) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [ht.1, hδ_lt]) (by linarith [ht.2, hδ_pos, Real.pi_pos])
    dsimp only [M₁]; nlinarith [rStar_pos, hρ.1, hκ_pos]
  have hT₁_anti : AntitoneOn T₁ (Set.Icc (Real.pi / 6) (Real.pi / 3)) :=
    antitoneOn_T_branch hA_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith) (by linarith [Real.pi_pos]) (fun t ht ↦ (hM₁_pos t ht).le)
  rcases le_or_gt ρ (rStar / 2) with hρ_lo | hρ_hi
  · have hall : ∀ t ∈ Set.Icc (Real.pi / 6) (Real.pi / 3), H_C4 ρ t = H₁ t := fun t ht ↦
      hH_eq_H₁ t (by
        have hcos : 1 / 2 ≤ Real.cos t := by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos])
            (by linarith [Real.pi_pos]) ht.2
        nlinarith [rStar_pos])
    rw [hall _ ⟨le_rfl, by linarith [Real.pi_pos]⟩, hall _ ⟨by linarith [Real.pi_pos], le_rfl⟩,
      hall φ hφ]
    exact min_endpoints_of_antitone_deriv_factor (fun t _ ↦ hH_deriv (-δ) (ρ * κ) t)
      (fun t ht ↦ by dsimp only [w₁, E]; positivity [hM₁_pos t ht]) hT₁_anti φ hφ
  · set φ₀ := Real.arccos (ρ / rStar)
    have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrat_gt : 1 / 2 < ρ / rStar := by rw [lt_div_iff₀ rStar_pos]; linarith
    have hrat_le1 : ρ / rStar ≤ 1 / Real.sqrt 3 :=
      (div_le_div_iff₀ rStar_pos h3pos).mpr (by linarith [(le_div_iff₀ h3pos).mp hρ.2])
    have hrat_lt2 : 1 / Real.sqrt 3 < Real.sqrt 3 / 2 :=
      (div_lt_div_iff₀ h3pos (by norm_num)).mpr (by nlinarith)
    have hrat_lt : ρ / rStar < Real.sqrt 3 / 2 := hrat_le1.trans_lt hrat_lt2
    have hφ₀_gt : Real.pi / 6 < φ₀ := by
      rw [← show Real.arccos (Real.sqrt 3 / 2) = Real.pi / 6 by
        rw [← Real.cos_pi_div_six]
        exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      exact Real.arccos_lt_arccos (by linarith) hrat_lt (by linarith [sqrt_three_lt])
    have hφ₀_lt : φ₀ < Real.pi / 3 := by
      rw [← show Real.arccos (1 / 2) = Real.pi / 3 by
        rw [← Real.cos_pi_div_three]
        exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      exact Real.arccos_lt_arccos (by norm_num) hrat_gt (by linarith [sqrt_three_lt])
    have hcosφ₀ : Real.cos φ₀ = ρ / rStar :=
      Real.cos_arccos (by linarith) (by linarith [sqrt_three_lt])
    have hcos₂ : ∀ t ∈ Set.Icc φ₀ (Real.pi / 3), rStar * Real.cos t ≤ ρ := fun t ht ↦ by
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ₀_gt, Real.pi_pos])
        (by linarith [ht.2, Real.pi_pos]) ht.1
      rw [hcosφ₀, le_div_iff₀ rStar_pos] at h; linarith
    have heq₁ : ∀ t ∈ Set.Icc (Real.pi / 6) φ₀, H_C4 ρ t = H₁ t := fun t ht ↦ hH_eq_H₁ t (by
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos])
        (by linarith [hφ₀_lt, Real.pi_pos]) ht.2
      rw [hcosφ₀, div_le_iff₀ rStar_pos] at h; linarith)
    have hM₂_pos : ∀ t ∈ Set.Icc φ₀ (Real.pi / 3), 0 < M₂ t := fun t ht ↦ by
      have hpos := claim_positivityMM hρ ⟨hφ₀_gt.le.trans ht.1, ht.2⟩
      have hEq : rStar * Real.sin t * Real.sqrt (1 - κ ^ 2) - |ρ - rStar * Real.cos t| * κ =
          M₂ t := by
        dsimp only [M₂]
        rw [abs_of_nonneg (sub_nonneg.mpr (hcos₂ t ht)), Real.sin_add, hcosδ, hsinδ]; ring
      rwa [← hEq]
    have hM_eq : M₁ φ₀ = M₂ φ₀ := by
      have hrc : rStar * Real.cos φ₀ = ρ := by rw [hcosφ₀]; field_simp [rStar_ne_zero]
      dsimp only [M₁, M₂]
      rw [show φ₀ + -δ = φ₀ - δ by ring, Real.sin_sub, Real.sin_add, hsinδ, hcosδ]
      linear_combination -2 * κ * hrc
    have hjump : T₂ φ₀ ≤ T₁ φ₀ := by
      dsimp only [T₁, T₂]; rw [hM_eq, show φ₀ + -δ = φ₀ - δ by ring]
      nlinarith [rStar_pos, Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ₀_gt])
        (by linarith [hφ₀_lt, Real.pi_pos]) (show φ₀ - δ ≤ φ₀ + δ by linarith)]
    exact min_endpoints_of_piecewise_antitone_deriv_factor hφ₀_gt.le hφ₀_lt.le heq₁
      (fun t ht ↦ hH_eq_H₂ t (hcos₂ t ht)) (fun t _ ↦ hH_deriv (-δ) (ρ * κ) t)
      (fun t _ ↦ hH_deriv δ (-(ρ * κ)) t)
      (fun t ht ↦ by dsimp only [w₁, E]; positivity [hM₁_pos t ⟨ht.1, ht.2.trans hφ₀_lt.le⟩])
      (fun t ht ↦ by dsimp only [w₂, E]; positivity [hM₂_pos t ht])
      (hT₁_anti.mono fun t ht ↦ ⟨ht.1, ht.2.trans hφ₀_lt.le⟩)
      (antitoneOn_T_branch hA_pos (by linarith [hφ₀_gt, Real.pi_pos]) (by linarith [Real.pi_pos])
        (by linarith [hφ₀_gt, Real.pi_pos]) (by linarith [Real.pi_pos])
        (fun t ht ↦ (hM₂_pos t ht).le)) hjump φ hφ

private lemma ratio_sq_exp_low_rho {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3))
    (hρ9 : ρ ≤ 9 * rStar / 20) :
    1 ≤ ((rStar * (1 / 2) * Real.sqrt (1 - kappaC4 ρ ^ 2) -
          ((Real.sqrt 3 / 2) * rStar - ρ) * kappaC4 ρ) /
        (rStar * (Real.sqrt 3 / 2) * Real.sqrt (1 - kappaC4 ρ ^ 2) -
          |ρ - rStar / 2| * kappaC4 ρ)) ^ 2 *
      Real.exp (muStar * rStar * (Real.sqrt 3 - 1)) := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 1 < Real.sqrt 3 := by linarith [sqrt_three_gt]
  set κ := kappaC4 ρ; set u := Real.sqrt (1 - κ ^ 2)
  set κ₁ := kappaC4 (9 * rStar / 20); set u₁ := Real.sqrt (1 - κ₁ ^ 2)
  have h9_mem : 9 * rStar / 20 ∈ Set.Ioc 0 (rStar / Real.sqrt 3) :=
    ⟨by positivity [rStar_pos], (le_div_iff₀ h3pos).mpr (by nlinarith [rStar_pos, sqrt_three_lt])⟩
  have hκ_pos : 0 < κ := kappaC4_pos hρ.1
  have hκ₁_pos : 0 < κ₁ := kappaC4_pos h9_mem.1
  have hκ_le₁ : κ ≤ κ₁ := claim_studykappa.1.monotoneOn hρ h9_mem hρ9
  have hu_gt := sqrt_three_mul_lt_sqrt_one_sub_sq hκ_pos.le (claim_studykappa.2 ρ hρ)
  have hu₁_gt := sqrt_three_mul_lt_sqrt_one_sub_sq hκ₁_pos.le (claim_studykappa.2 _ h9_mem)
  have hu_pos : 0 < u := lt_trans (mul_pos h3pos hκ_pos) hu_gt
  have hu₁_pos : 0 < u₁ := lt_trans (mul_pos h3pos hκ₁_pos) hu₁_gt
  have hu₁_le : u₁ ≤ u := Real.sqrt_le_sqrt (by nlinarith [hκ_pos])
  have hd : 0 < Real.sqrt 3 * u - κ := by nlinarith [mul_lt_mul_of_pos_left hu_gt h3pos]
  have hd₁ : 0 < Real.sqrt 3 * u₁ - κ₁ := by nlinarith [mul_lt_mul_of_pos_left hu₁_gt h3pos]
  rw [show |ρ - rStar / 2| = rStar / 2 - ρ by rw [abs_of_nonpos (by linarith [rStar_pos])]; ring]
  have hd_M3 : 0 < rStar * (Real.sqrt 3 / 2) * u - (rStar / 2 - ρ) * κ := by
    rw [show rStar * (Real.sqrt 3 / 2) * u - (rStar / 2 - ρ) * κ =
      (1 / 2) * rStar * (Real.sqrt 3 * u - κ) + ρ * κ by ring]; positivity [rStar_pos, hρ.1]
  have hmed : (u - Real.sqrt 3 * κ) / (Real.sqrt 3 * u - κ) ≤
      (rStar * (1 / 2) * u - ((Real.sqrt 3 / 2) * rStar - ρ) * κ) /
        (rStar * (Real.sqrt 3 / 2) * u - (rStar / 2 - ρ) * κ) := by
    rw [div_le_div_iff₀ hd hd_M3, ← sub_nonneg,
      show (rStar * (1 / 2) * u - ((Real.sqrt 3 / 2) * rStar - ρ) * κ) * (Real.sqrt 3 * u - κ) -
        (u - Real.sqrt 3 * κ) * (rStar * (Real.sqrt 3 / 2) * u - (rStar / 2 - ρ) * κ) =
        ρ * κ * ((Real.sqrt 3 - 1) * (u + κ)) by ring]
    have : 0 ≤ Real.sqrt 3 - 1 := by linarith
    positivity [hρ.1]
  have hstep : (u₁ - Real.sqrt 3 * κ₁) / (Real.sqrt 3 * u₁ - κ₁) ≤
      (u - Real.sqrt 3 * κ) / (Real.sqrt 3 * u - κ) := by
    rw [div_le_div_iff₀ hd₁ hd, ← sub_nonneg,
      show (u - Real.sqrt 3 * κ) * (Real.sqrt 3 * u₁ - κ₁) -
        (u₁ - Real.sqrt 3 * κ₁) * (Real.sqrt 3 * u - κ) =
        (Real.sqrt 3 ^ 2 - 1) * (u * κ₁ - u₁ * κ) by ring, h3sq]
    nlinarith
  exact lemmaC4_endpoint_ratio_9_20.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (by linarith) hd₁.le) (hstep.trans hmed) 2) (Real.exp_pos _).le)

private lemma ratio_sq_exp_high_rho {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3))
    (hρ9 : 9 * rStar / 20 ≤ ρ) :
    1 ≤ ((rStar * (1 / 2) * Real.sqrt (1 - kappaC4 ρ ^ 2) -
          ((Real.sqrt 3 / 2) * rStar - ρ) * kappaC4 ρ) /
        (rStar * (Real.sqrt 3 / 2) * Real.sqrt (1 - kappaC4 ρ ^ 2) -
          |ρ - rStar / 2| * kappaC4 ρ)) ^ 2 *
      Real.exp (muStar * rStar * (Real.sqrt 3 - 1)) := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set κ := kappaC4 ρ; set u := Real.sqrt (1 - κ ^ 2)
  set κv := kappaC4 (rStar / Real.sqrt 3); set uv := Real.sqrt (1 - κv ^ 2)
  have hv_mem : rStar / Real.sqrt 3 ∈ Set.Ioc 0 (rStar / Real.sqrt 3) :=
    ⟨div_pos rStar_pos h3pos, le_rfl⟩
  have hκ_pos : 0 < κ := kappaC4_pos hρ.1
  have hκv_pos : 0 < κv := kappaC4_pos hv_mem.1
  have hκ_lev : κ ≤ κv := claim_studykappa.1.monotoneOn hρ hv_mem hρ.2
  have hu_gt := sqrt_three_mul_lt_sqrt_one_sub_sq hκ_pos.le (claim_studykappa.2 ρ hρ)
  have huv_gt := sqrt_three_mul_lt_sqrt_one_sub_sq hκv_pos.le kappaC4_vertex_le
  have hu_pos : 0 < u := lt_trans (mul_pos h3pos hκ_pos) hu_gt
  have huv_pos : 0 < uv := lt_trans (mul_pos h3pos hκv_pos) huv_gt
  have huv_le : uv ≤ u := Real.sqrt_le_sqrt (by nlinarith)
  have hM3_pos : 0 < rStar * (Real.sqrt 3 / 2) * u - |ρ - rStar / 2| * κ := by
    have h := claim_positivityMM hρ ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [Real.sin_pi_div_three, Real.cos_pi_div_three] at h
    rw [show ρ - rStar / 2 = ρ - rStar * (1 / 2) by ring]; linarith
  have hmed : (u - (Real.sqrt 3 - 9 / 10) * κ) / (Real.sqrt 3 * u) ≤
      (rStar * (1 / 2) * u - ((Real.sqrt 3 / 2) * rStar - ρ) * κ) /
        (rStar * (Real.sqrt 3 / 2) * u - |ρ - rStar / 2| * κ) := by
    rw [← mul_div_mul_left _ _ (show (1 / 2) * rStar ≠ 0 by positivity [rStar_pos])]
    have hM6_ge : (1 / 2) * rStar * (u - (Real.sqrt 3 - 9 / 10) * κ) ≤
        rStar * (1 / 2) * u - ((Real.sqrt 3 / 2) * rStar - ρ) * κ := by nlinarith
    exact div_le_div₀ (le_trans (mul_nonneg (by positivity [rStar_pos]) (by nlinarith)) hM6_ge)
      hM6_ge hM3_pos (by nlinarith [abs_nonneg (ρ - rStar / 2)])
  have hstep : (uv - (Real.sqrt 3 - 9 / 10) * κv) / (Real.sqrt 3 * uv) ≤
      (u - (Real.sqrt 3 - 9 / 10) * κ) / (Real.sqrt 3 * u) := by
    rw [div_le_div_iff₀ (mul_pos h3pos huv_pos) (mul_pos h3pos hu_pos), ← sub_nonneg,
      show (u - (Real.sqrt 3 - 9 / 10) * κ) * (Real.sqrt 3 * uv) -
        (uv - (Real.sqrt 3 - 9 / 10) * κv) * (Real.sqrt 3 * u) =
        Real.sqrt 3 * (Real.sqrt 3 - 9 / 10) * (u * κv - uv * κ) by ring]
    have : 0 < Real.sqrt 3 - 9 / 10 := by linarith [sqrt_three_gt]
    have : 0 ≤ u * κv - uv * κ := by nlinarith
    positivity
  exact lemmaC4_endpoint_ratio_max.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (by nlinarith) (mul_pos h3pos huv_pos).le) (hstep.trans hmed) 2)
    (Real.exp_pos _).le)

private lemma H_C4_pi_div_three_le_pi_div_six {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3)) :
    H_C4 ρ (Real.pi / 3) ≤ H_C4 ρ (Real.pi / 6) := by
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set κ := kappaC4 ρ; set u := Real.sqrt (1 - κ ^ 2)
  set M6 := rStar * (1 / 2) * u - ((Real.sqrt 3 / 2) * rStar - ρ) * κ
  set M3 := rStar * (Real.sqrt 3 / 2) * u - |ρ - rStar / 2| * κ
  have hρ_le : ρ ≤ Real.sqrt 3 / 2 * rStar := hρ.2.trans ((div_le_iff₀ h3pos).mpr
    (by nlinarith [rStar_pos, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]))
  have hM6_eq : rStar * Real.sin (Real.pi / 6) * u - |ρ - rStar * Real.cos (Real.pi / 6)| * κ =
      M6 := by
    rw [Real.sin_pi_div_six, Real.cos_pi_div_six, abs_of_nonpos (by nlinarith)]
    dsimp only [M6]; ring
  have hM3_eq : rStar * Real.sin (Real.pi / 3) * u - |ρ - rStar * Real.cos (Real.pi / 3)| * κ =
      M3 := by
    rw [Real.sin_pi_div_three, Real.cos_pi_div_three]; dsimp only [M3]; ring_nf
  have hM3_sq : 0 < M3 ^ 2 := sq_pos_of_pos (by
    rw [← hM3_eq]; exact claim_positivityMM hρ ⟨by linarith [Real.pi_pos], le_rfl⟩)
  have hexp_ge : Real.exp (muStar * rStar * (Real.sqrt 3 - 1)) ≤
      Real.exp (Real.pi / alphaMaxC4 ρ * rStar * ρ * (Real.sqrt 3 - 1)) := by
    apply Real.exp_le_exp.mpr
    have hμ_le : muStar ≤ Real.pi / alphaMaxC4 ρ * ρ := by
      have h := (le_div_iff₀ muStar_pos).mp (min_le_right alphaBar (Real.pi * ρ / muStar))
      rw [← alphaMaxC4_def] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (alphaMaxC4_pos hρ.1)]; linarith
    linarith [mul_le_mul_of_nonneg_right hμ_le
      (mul_pos rStar_pos (by linarith [sqrt_three_gt] : 0 < Real.sqrt 3 - 1)).le]
  have hratio_ge : 1 ≤ (M6 / M3) ^ 2 * Real.exp (muStar * rStar * (Real.sqrt 3 - 1)) :=
    (le_or_gt ρ (9 * rStar / 20)).elim (ratio_sq_exp_low_rho hρ)
      (fun h ↦ ratio_sq_exp_high_rho hρ h.le)
  have hmul : M3 ^ 2 ≤ M6 ^ 2 *
      Real.exp (Real.pi / alphaMaxC4 ρ * rStar * ρ * (Real.sqrt 3 - 1)) := by
    have h := mul_le_mul_of_nonneg_left
      (hratio_ge.trans (mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _))) hM3_sq.le
    rwa [mul_one, ← mul_assoc, div_pow, mul_div_cancel₀ _ hM3_sq.ne'] at h
  rw [H_C4_def, H_C4_def, hM3_eq, hM6_eq, Real.cos_pi_div_three, Real.cos_pi_div_six]
  have h := mul_le_mul_of_nonneg_right hmul
    (Real.exp_pos (Real.pi / alphaMaxC4 ρ * (2 * rStar * ρ * (1 / 2) - ρ ^ 2))).le
  rw [mul_assoc (M6 ^ 2), ← Real.exp_add,
      show Real.pi / alphaMaxC4 ρ * rStar * ρ * (Real.sqrt 3 - 1) +
        Real.pi / alphaMaxC4 ρ * (2 * rStar * ρ * (1 / 2) - ρ ^ 2) =
        Real.pi / alphaMaxC4 ρ * (2 * rStar * ρ * (Real.sqrt 3 / 2) - ρ ^ 2) by ring] at h
  exact h.trans_eq (by ring)

/-- Claim C.4.5 (Step 5, L2128): for every `ρ ∈ (0, rStar / √3]` and `φ ∈ [π / 6, π / 3]`,
`H_C4 ρ φ` is minimized at `φ = π / 3`, where `H_C4 ρ (π / 3) = ImC4 ρ`. -/
theorem claim_H_C4_min_pi_div_three {ρ φ : ℝ}
    (hρ : ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3))
    (hφ : φ ∈ Set.Icc (Real.pi / 6) (Real.pi / 3)) :
    ImC4 ρ ≤ H_C4 ρ φ := by
  rw [← H_C4_pi_div_three ρ]
  exact (le_min (H_C4_pi_div_three_le_pi_div_six hρ) le_rfl).trans (H_C4_endpoints_le hρ hφ)

private lemma MTildeC4_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3)) :
    0 < MTildeC4 ρ := by
  have h := claim_positivityMM hρ ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [Real.sin_pi_div_three, Real.cos_pi_div_three] at h; rw [MTildeC4_def]
  rw [show ρ - rStar / 2 = ρ - rStar * (1 / 2) by ring]; linarith

private lemma hasDerivAt_MTilde_branch_pos {κ : ℝ → ℝ} {κ' t : ℝ}
    (hκd : HasDerivAt κ κ' t) (h1k : 0 < 1 - κ t ^ 2) :
    HasDerivAt
      (fun s ↦ (Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - κ s ^ 2) - (rStar / 2 - s) * κ s)
      ((Real.sqrt 3 / 2) * rStar * (-(κ t * κ') / Real.sqrt (1 - κ t ^ 2)) +
        κ t - (rStar / 2 - t) * κ') t := by
  have hsqrtd := (Real.hasDerivAt_sqrt h1k.ne').comp t ((hκd.pow 2).const_sub 1)
  have hlin : HasDerivAt (fun s ↦ (rStar / 2 - s) * κ s) (-κ t + (rStar / 2 - t) * κ') t :=
    (((hasDerivAt_id t).const_sub (rStar / 2)).mul hκd).congr_deriv (by dsimp only [id]; ring)
  refine ((hsqrtd.const_mul ((Real.sqrt 3 / 2) * rStar)).sub hlin).congr_deriv ?_
  have hs : Real.sqrt (1 - κ t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1k).ne'
  field_simp [hs]; ring

private lemma claim_ImC4_ge_regime1 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ rho0) :
    3 * rStar ^ 2 + 1 / 10 ≤ ImC4 ρ := by
  have hr0_le : rho0 ≤ rStar / Real.sqrt 3 := rho0_le_rStar_div_two.trans
    ((div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr
      (by nlinarith [rStar_pos, sqrt_three_lt]))
  let M₁ : ℝ → ℝ := fun t ↦ (Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - kappaBranch1 t ^ 2) -
    (rStar / 2 - t) * kappaBranch1 t
  let I₁ : ℝ → ℝ := fun t ↦ M₁ t ^ 2 * Real.exp (muStar * (rStar - t))
  have hI₁_eq : ∀ t ∈ Set.Icc ρ rho0, ImC4 t = I₁ t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le hρ0 ht.1
    rw [ImC4_def, MTildeC4_def, kappaC4_eq_branch1 ht0 ht.2, ← alphaMaxC4_def,
      alphaMaxC4_eq_of_le_rho0 ht.2,
      abs_of_nonpos (by linarith [ht.2, rho0_le_rStar_div_two] : t - rStar / 2 ≤ 0)]
    dsimp only [I₁, M₁]; congr 1
    · congr 1; ring
    · congr 1; field_simp [Real.pi_ne_zero, ht0.ne', muStar_pos.ne']
  let κ₁' : ℝ → ℝ := fun t ↦
    kappaBranch1 t * ((muStar / 2) * t ^ 2 - t + (muStar / 2) * rStar ^ 2) / t ^ 2
  let M₁' : ℝ → ℝ := fun t ↦
    (Real.sqrt 3 / 2) * rStar * (-(kappaBranch1 t * κ₁' t) / Real.sqrt (1 - kappaBranch1 t ^ 2)) +
      kappaBranch1 t - (rStar / 2 - t) * κ₁' t
  have hI₁_anti : AntitoneOn I₁ (Set.Icc ρ rho0) := antitoneOn_of_hasDerivAt_nonpos
    (f' := fun t ↦ M₁ t * (2 * M₁' t - muStar * M₁ t) * Real.exp (muStar * (rStar - t)))
    (fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le hρ0 ht.1
      have hκ_eq := kappaC4_eq_branch1 ht0 ht.2
      have hκ_le : kappaBranch1 t ≤ 337 / 1000 :=
        hκ_eq ▸ claim_studykappa.2 t ⟨ht0, ht.2.trans hr0_le⟩
      have hκ_nn : 0 ≤ kappaBranch1 t := hκ_eq ▸ (kappaC4_pos ht0).le
      have hMd := hasDerivAt_MTilde_branch_pos (kappaBranch1_hasDerivAt ht0) (by nlinarith)
      have hEd : HasDerivAt (fun s ↦ Real.exp (muStar * (rStar - s)))
          (-muStar * Real.exp (muStar * (rStar - t))) t :=
        ((((hasDerivAt_id t).const_sub rStar).const_mul muStar).exp).congr_deriv
          (by dsimp only [id]; ring)
      exact ((hMd.pow 2).mul hEd).congr_deriv (by dsimp only [Pi.pow_apply, M₁, M₁']; ring))
    (fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hρ0 ht.1
      have ht_mem : t ∈ Set.Ioc 0 (rStar / Real.sqrt 3) := ⟨ht0, ht.2.le.trans hr0_le⟩
      have hκ_eq := kappaC4_eq_branch1 ht0 ht.2.le
      have hκ_pos : 0 < kappaBranch1 t := hκ_eq ▸ kappaC4_pos ht0
      have hκ_le : kappaBranch1 t ≤ 337 / 1000 := hκ_eq ▸ claim_studykappa.2 t ht_mem
      have hκ'_pos : 0 < κ₁' t := kappaBranch1_deriv_pos ht0
      have hM_pos : 0 < M₁ t := by
        have hm := MTildeC4_pos ht_mem
        rw [MTildeC4_def, hκ_eq,
          abs_of_nonpos (by linarith [ht.2.le, rho0_le_rStar_div_two])] at hm
        dsimp only [M₁]; linarith
      have hM'_le : M₁' t ≤ kappaBranch1 t := by
        have hs1 : 0 ≤ (Real.sqrt 3 / 2) * rStar *
            (kappaBranch1 t * κ₁' t / Real.sqrt (1 - kappaBranch1 t ^ 2)) := by
          positivity [rStar_pos]
        have hs2 : 0 ≤ (rStar / 2 - t) * κ₁' t :=
          mul_nonneg (by linarith [ht.2.le, rho0_le_rStar_div_two]) hκ'_pos.le
        dsimp only [M₁']; rw [neg_div]; linarith
      have hM_ge : (Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - kappaBranch1 t ^ 2) -
          (1 / 2) * rStar * kappaBranch1 t ≤ M₁ t := by dsimp only [M₁]; nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hM_pos.le
        (by nlinarith [muStar_pos, lemmaC4_quad_deriv_nonpos hκ_pos.le hκ_le])) (Real.exp_pos _).le)
  exact lemmaC4_Im_at_rho0_ge.trans <| by
    rw [hI₁_eq rho0 ⟨hρ1, le_rfl⟩, hI₁_eq ρ ⟨le_rfl, hρ1⟩]
    exact hI₁_anti ⟨le_rfl, hρ1⟩ ⟨hρ1, le_rfl⟩ hρ1

private lemma claim_ImC4_ge_regime2 {ρ : ℝ} (hρ1 : rho0 ≤ ρ) (hρ2 : ρ ≤ rStar / 2) :
    3 * rStar ^ 2 + 1 / 10 ≤ ImC4 ρ := by
  have hhalf_mem : rStar / 2 ∈ Set.Ioc 0 (rStar / Real.sqrt 3) :=
    ⟨by positivity [rStar_pos],
      (div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr
        (by nlinarith [rStar_pos, sqrt_three_lt])⟩
  have hr0_mem : rho0 ∈ Set.Ioc 0 (rStar / Real.sqrt 3) :=
    ⟨rho0_pos, rho0_le_rStar_div_two.trans hhalf_mem.2⟩
  let M₂ : ℝ → ℝ := fun t ↦ (Real.sqrt 3 / 2) * rStar * Real.sqrt (1 - kappaBranch2 t ^ 2) -
    (rStar / 2 - t) * kappaBranch2 t
  have hM₂_eq : ∀ t ∈ Set.Icc rho0 (rStar / 2), MTildeC4 t = M₂ t := fun t ht ↦ by
    rw [MTildeC4_def, kappaC4_eq_branch2 ht.1, abs_of_nonpos (by linarith [ht.2])]
    dsimp only [M₂]; ring
  let κ₂' : ℝ → ℝ := fun t ↦ kappaBranch2 t * (K0 * t ^ 2 - 1) / t
  let M₂' : ℝ → ℝ := fun t ↦
    (Real.sqrt 3 / 2) * rStar * (-(kappaBranch2 t * κ₂' t) / Real.sqrt (1 - kappaBranch2 t ^ 2)) +
      kappaBranch2 t - (rStar / 2 - t) * κ₂' t
  have hM₂_mono : MonotoneOn M₂ (Set.Icc rho0 (rStar / 2)) := monotoneOn_of_hasDerivAt_nonneg
    (f' := M₂')
    (fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le rho0_pos ht.1
      have hκ_eq := kappaC4_eq_branch2 ht.1
      have hκ_le : kappaBranch2 t ≤ 337 / 1000 :=
        hκ_eq ▸ claim_studykappa.2 t ⟨ht0, ht.2.trans hhalf_mem.2⟩
      have hκ_nn : 0 ≤ kappaBranch2 t := hκ_eq ▸ (kappaC4_pos ht0).le
      exact hasDerivAt_MTilde_branch_pos (kappaBranch2_hasDerivAt ht0) (by nlinarith))
    (fun t ht ↦ by
      have ht0 : 0 < t := lt_trans rho0_pos ht.1
      have ht_mem : t ∈ Set.Ioc 0 (rStar / Real.sqrt 3) := ⟨ht0, ht.2.le.trans hhalf_mem.2⟩
      have hκ_eq := kappaC4_eq_branch2 ht.1.le
      have hκ_pos : 0 < kappaBranch2 t := hκ_eq ▸ kappaC4_pos ht0
      have hκ_le_half : kappaBranch2 t ≤ kappaC4 (rStar / 2) :=
        hκ_eq ▸ claim_studykappa.1.monotoneOn ht_mem hhalf_mem ht.2.le
      have hκh_le : kappaC4 (rStar / 2) ≤ 337 / 1000 := claim_studykappa.2 _ hhalf_mem
      have hκh_pos : 0 < kappaC4 (rStar / 2) := kappaC4_pos hhalf_mem.1
      have hu_pos : 0 < Real.sqrt (1 - kappaBranch2 t ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hκ_le_half, hκh_le])
      have huh_pos : 0 < Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hfrac_le : kappaBranch2 t / Real.sqrt (1 - kappaBranch2 t ^ 2) ≤
          kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2) :=
        div_le_div₀ hκh_pos.le hκ_le_half huh_pos (Real.sqrt_le_sqrt (by nlinarith [hκ_pos]))
      have hK_nn : 0 ≤ K0 * t ^ 2 - 1 := by
        nlinarith [K0_mul_rho0_sq_ge_one, K0_pos, rho0_pos, ht.1]
      have ht_sq_le : t ^ 2 ≤ (rStar / 2) ^ 2 := by nlinarith [ht0, ht.2]
      have hK_le : K0 * t ^ 2 - 1 ≤ K0 * (rStar / 2) ^ 2 - 1 := by nlinarith [K0_pos, ht_sq_le]
      have htail_nn : 0 ≤ rStar / 2 - t + (Real.sqrt 3 * rStar / 2) *
          (kappaBranch2 t / Real.sqrt (1 - kappaBranch2 t ^ 2)) := by
        have : 0 ≤ rStar / 2 - t := by linarith [ht.2]
        positivity [rStar_pos]
      have htail_le : rStar / 2 - t + (Real.sqrt 3 * rStar / 2) *
          (kappaBranch2 t / Real.sqrt (1 - kappaBranch2 t ^ 2)) ≤
          rStar / 2 - rho0 + (Real.sqrt 3 * rStar / 2) *
            (kappaC4 (rStar / 2) / Real.sqrt (1 - kappaC4 (rStar / 2) ^ 2)) := by
        linarith [ht.1, mul_le_mul_of_nonneg_left hfrac_le
          (show 0 ≤ Real.sqrt 3 * rStar / 2 by positivity [rStar_pos])]
      have hprod1 : (1 / t) * (K0 * t ^ 2 - 1) ≤ (1 / rho0) * (K0 * (rStar / 2) ^ 2 - 1) :=
        mul_le_mul (one_div_le_one_div_of_le rho0_pos ht.1.le) hK_le hK_nn
          (by positivity [rho0_pos])
      have hprod2 := mul_le_mul hprod1 htail_le htail_nn
        (mul_nonneg (by positivity [rho0_pos]) (hK_nn.trans hK_le))
      have hM'_eq : M₂' t = kappaBranch2 t * (1 - (1 / t) * (K0 * t ^ 2 - 1) *
          (rStar / 2 - t + (Real.sqrt 3 * rStar / 2) *
            (kappaBranch2 t / Real.sqrt (1 - kappaBranch2 t ^ 2)))) := by
        dsimp only [M₂', κ₂']; field_simp [ht0.ne', hu_pos.ne']; ring
      rw [hM'_eq]; exact mul_nonneg hκ_pos.le (by linarith [lemmaC4_mid_deriv_nonneg]))
  have hMT_le : MTildeC4 rho0 ≤ MTildeC4 ρ := by
    rw [hM₂_eq rho0 ⟨le_rfl, rho0_le_rStar_div_two⟩, hM₂_eq ρ ⟨hρ1, hρ2⟩]
    exact hM₂_mono ⟨le_rfl, rho0_le_rStar_div_two⟩ ⟨hρ1, hρ2⟩ hρ1
  have hexp_le : Real.exp (Real.pi / min alphaBar (Real.pi * rho0 / muStar) *
        (rStar * rho0 - rho0 ^ 2)) ≤
      Real.exp (Real.pi / min alphaBar (Real.pi * ρ / muStar) * (rStar * ρ - ρ ^ 2)) := by
    rw [← alphaMaxC4_def, ← alphaMaxC4_def, alphaMaxC4_eq_of_rho0_le le_rfl,
      alphaMaxC4_eq_of_rho0_le hρ1]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [rho0_le_rStar_div_two])
      (div_pos Real.pi_pos alphaBar_pos).le)
  refine lemmaC4_Im_at_rho0_ge.trans ?_; rw [ImC4_def, ImC4_def]
  exact mul_le_mul (pow_le_pow_left₀ (MTildeC4_pos hr0_mem).le hMT_le 2) hexp_le
    (Real.exp_pos _).le (sq_nonneg _)

/-- Claim C.4.6 (Step 6, L2240): for every `ρ ∈ (0, rStar / √3]`,
`3 * rStar ^ 2 + 1 / 10 ≤ ImC4 ρ`. -/
theorem claim_ImC4_ge {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 (rStar / Real.sqrt 3)) :
    3 * rStar ^ 2 + 1 / 10 ≤ ImC4 ρ := by
  rcases le_total ρ rho0 with hρ1 | hρ1; · exact claim_ImC4_ge_regime1 hρ.1 hρ1
  rcases le_total ρ (rStar / 2) with hρ2 | hρ2; · exact claim_ImC4_ge_regime2 hρ1 hρ2
  set v := rStar / Real.sqrt 3
  have hv_mem : v ∈ Set.Ioc 0 v := ⟨div_pos rStar_pos (Real.sqrt_pos.mpr (by norm_num)), le_rfl⟩
  have hκ_le : kappaC4 ρ ≤ kappaC4 v := claim_studykappa.1.monotoneOn hρ hv_mem hρ.2
  have hMT_le : MTildeC4 v ≤ MTildeC4 ρ := by
    rw [MTildeC4_def, MTildeC4_def, abs_of_nonneg (sub_nonneg.mpr hρ2),
      abs_of_nonneg (sub_nonneg.mpr (hρ2.trans hρ.2))]
    have h1_le : 1 - kappaC4 v ^ 2 ≤ 1 - kappaC4 ρ ^ 2 := by nlinarith [kappaC4_pos hρ.1, hκ_le]
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1_le)
      (show 0 ≤ (Real.sqrt 3 / 2) * rStar by positivity [rStar_pos])
    have h2 := mul_le_mul (by linarith [hρ.2] : ρ - rStar / 2 ≤ v - rStar / 2) hκ_le
      (kappaC4_pos hρ.1).le (by linarith [hρ2, hρ.2])
    linarith
  have hexp_le : Real.exp (Real.pi / min alphaBar (Real.pi * v / muStar) * (rStar * v - v ^ 2)) ≤
      Real.exp (Real.pi / min alphaBar (Real.pi * ρ / muStar) * (rStar * ρ - ρ ^ 2)) := by
    rw [← alphaMaxC4_def, ← alphaMaxC4_def,
      alphaMaxC4_eq_of_rho0_le (rho0_le_rStar_div_two.trans (hρ2.trans hρ.2)),
      alphaMaxC4_eq_of_rho0_le (rho0_le_rStar_div_two.trans hρ2)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [hρ2, hρ.2])
      (div_pos Real.pi_pos alphaBar_pos).le)
  refine lemmaC4_Im_at_vertex_ge.trans ?_; rw [ImC4_def, ImC4_def]
  exact mul_le_mul (pow_le_pow_left₀ (MTildeC4_pos hv_mem).le hMT_le 2) hexp_le
    (Real.exp_pos _).le (sq_nonneg _)

/-- Step 7 of Lemma C.4 (`lem:uvsmallularge`, L2308): under `0 < α ≤ alphaBar`, `‖v‖ = 1`,
`u ∈ hexVoronoiCell`, small `|⟪u, v⟫|`, and `muStar ≤ (π / α) * ‖u‖`, the single good vertex
`s₅ = -hexTau` yields the uniform lower bound
`(1 / 10) * exp (-(π / α) * r_*²) ≤ psiFirstShell α v u - psiFirstShell α v 0`. -/
theorem psiFirstShell_sub_zero_ge_u_large_const {α : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ hexVoronoiCell)
    (huv : |⟪u, v⟫_ℝ| ≤ Real.sqrt (301 / 100) * rStar *
        Real.exp (Real.pi / (2 * α) * (‖u‖ ^ 2 - rStar ^ 2)))
    (hu_large : muStar ≤ (Real.pi / α) * ‖u‖) :
    (1 / 10 : ℝ) * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      psiFirstShell α v u - psiFirstShell α v 0 := by
  have hu_pos : 0 < ‖u‖ := by nlinarith [div_pos Real.pi_pos hα0, muStar_pos]
  obtain ⟨T, _, hTu_norm, hTv_norm, hT_inner, hT_psi, ρ, hρ_Icc, θ, hθ, rfl, hTu_eq⟩ :=
    exists_dihedral_sector_reduction α hu hv
  let u' : EuclideanSpace ℝ (Fin 2) := T u; let v' : EuclideanSpace ℝ (Fin 2) := T v
  have hρ_mem : ‖u‖ ∈ Set.Ioc 0 (rStar / Real.sqrt 3) := ⟨hu_pos, hρ_Icc.2⟩
  have hu'_ne : u' ≠ 0 := by rw [← norm_ne_zero_iff, hTu_norm]; exact hu_pos.ne'
  have hα_le_max : α ≤ alphaMaxC4 ‖u‖ := by
    rw [alphaMaxC4_def]; refine le_min hα ((le_div_iff₀ muStar_pos).mpr ?_)
    have h := mul_le_mul_of_nonneg_right hu_large hα0.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hα0.ne'] at h; linarith
  have hαmax_pos : 0 < alphaMaxC4 ‖u‖ := alphaMaxC4_pos hu_pos
  have huv' : |⟪u', v'⟫_ℝ| ≤ kappaC4 ‖u‖ * ‖u'‖ := by
    rw [hT_inner, show kappaC4 ‖u‖ * ‖u'‖ = Real.sqrt (301 / 100) * rStar *
      Real.exp (Real.pi / (2 * alphaMaxC4 ‖u‖) * (‖u‖ ^ 2 - rStar ^ 2)) by
      rw [hTu_norm, kappaC4_def, ← alphaMaxC4_def]; field_simp [hu_pos.ne']]
    have hρ_sq : ‖u‖ ^ 2 - rStar ^ 2 ≤ 0 := by
      have hsq := pow_le_pow_left₀ hu_pos.le hρ_Icc.2 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith [sq_nonneg rStar]
    exact huv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)) hρ_sq))
      (by positivity [rStar_pos]))
  let s₅ : EuclideanSpace ℝ (Fin 2) := -hexTau
  have hs₅_mem : s₅ ∈ firstHexShell :=
    mem_firstHexShell_iff.mpr ⟨mem_hexSubmodule_iff.mpr ⟨![0, -1], by simp [s₅]⟩, by simp [s₅]⟩
  let φ : ℝ := Real.pi / 3 - θ
  have hφ_mem : φ ∈ Set.Icc (Real.pi / 6) (Real.pi / 3) :=
    ⟨by dsimp only [φ]; linarith [hθ.2], by dsimp only [φ]; linarith [hθ.1]⟩
  have hcosφ : Real.cos φ = (1 / 2) * Real.cos θ + (Real.sqrt 3 / 2) * Real.sin θ := by
    dsimp only [φ]; rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsinφ : Real.sin φ = (Real.sqrt 3 / 2) * Real.cos θ - (1 / 2) * Real.sin θ := by
    dsimp only [φ]; rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  have hs₅_dot_u' : ⟪s₅, u'⟫_ℝ = -rStar * ‖u‖ * Real.cos φ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, hcosφ]
    simp only [s₅, PiLp.neg_apply, hexTau_apply, show u' = WithLp.toLp 2 ![‖u‖ * Real.cos θ,
      ‖u‖ * Real.sin θ] from hTu_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]; ring
  have ha₁ : ⟪s₅ + u', ‖u'‖⁻¹ • u'⟫_ℝ = ‖u‖ - rStar * Real.cos φ := by
    rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hTu_norm, hs₅_dot_u']; field_simp [hu_pos.ne']; ring
  have ha₂ : |⟪s₅ + u', perpUnitVec u'⟫_ℝ| = rStar * Real.sin φ := by
    rw [inner_add_left, inner_perpUnitVec_right, add_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [s₅, PiLp.neg_apply, hexTau_apply, perpUnitVec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    rw [show ‖u'‖ = ‖u‖ from hTu_norm,
      show u' 0 = ‖u‖ * Real.cos θ from congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hTu_eq,
      show u' 1 = ‖u‖ * Real.sin θ from congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hTu_eq,
      show -(‖u‖ * Real.sin θ) / ‖u‖ * -(rStar / 2) +
          ‖u‖ * Real.cos θ / ‖u‖ * -(rStar * Real.sqrt 3 / 2) = -(rStar * Real.sin φ) by
        rw [hsinφ]; field_simp [hu_pos.ne']; ring,
      abs_neg, abs_of_pos (mul_pos rStar_pos (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hφ_mem.1, Real.pi_pos]) (by linarith [hφ_mem.2, Real.pi_pos])))]
  have hmin := abs_inner_unit_ge_of_abs_inner_le hu'_ne (s₅ + u')
    ⟨(kappaC4_pos hu_pos).le, (claim_studykappa.2 ‖u‖ hρ_mem).trans (by norm_num)⟩ hTv_norm huv'
  rw [ha₁, ha₂] at hmin
  have hM_sq : (rStar * Real.sin φ * Real.sqrt (1 - kappaC4 ‖u‖ ^ 2) -
      |‖u‖ - rStar * Real.cos φ| * kappaC4 ‖u‖) ^ 2 ≤ ⟪s₅ + u', v'⟫_ℝ ^ 2 := by
    have h := pow_le_pow_left₀ (claim_positivityMM hρ_mem hφ_mem).le
      ((le_max_right _ _).trans hmin) 2
    rwa [sq_abs] at h
  have hexp_nn : 0 ≤ 2 * rStar * ‖u‖ * Real.cos φ - ‖u‖ ^ 2 := by
    have hcos_ge : 1 / 2 ≤ Real.cos φ := Real.cos_pi_div_three ▸
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ_mem.1, Real.pi_pos])
        (by linarith [Real.pi_pos]) hφ_mem.2
    have hρ_le_r : ‖u‖ ≤ rStar :=
      hρ_Icc.2.trans (div_le_self rStar_pos.le (by linarith [sqrt_three_gt]))
    nlinarith [mul_le_mul_of_nonneg_left hcos_ge
      (show 0 ≤ 2 * rStar * ‖u‖ by positivity [rStar_pos])]
  have hH_le : H_C4 ‖u‖ φ ≤
      ⟪s₅ + u', v'⟫_ℝ ^ 2 * Real.exp (Real.pi / α * (2 * rStar * ‖u‖ * Real.cos φ - ‖u‖ ^ 2)) := by
    rw [H_C4_def]
    exact mul_le_mul hM_sq (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left Real.pi_pos.le hα0 hα_le_max) hexp_nn))
      (Real.exp_pos _).le (sq_nonneg _)
  have hterm_ge : (3 * rStar ^ 2 + 1 / 10) * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      ⟪s₅ + u', v'⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s₅ + u'‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_right
      ((claim_ImC4_ge hρ_mem).trans ((claim_H_C4_min_pi_div_three hρ_mem hφ_mem).trans hH_le))
      (Real.exp_pos (-(Real.pi / α) * rStar ^ 2)).le
    rw [mul_assoc, ← Real.exp_add] at h
    have hnsq : ‖s₅ + u'‖ ^ 2 = rStar ^ 2 - (2 * rStar * ‖u‖ * Real.cos φ - ‖u‖ ^ 2) := by
      rw [norm_add_sq_real, show ‖s₅‖ = rStar by simp [s₅], hs₅_dot_u', hTu_norm]; ring
    rwa [show Real.pi / α * (2 * rStar * ‖u‖ * Real.cos φ - ‖u‖ ^ 2) +
      -(Real.pi / α) * rStar ^ 2 = -(Real.pi / α) * ‖s₅ + u'‖ ^ 2 by rw [hnsq]; ring] at h
  have hsingle := Finset.single_le_sum
    (f := fun s ↦ ⟪s + u', v'⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖s + u'‖ ^ 2))
    (fun s _ ↦ by positivity) hs₅_mem
  have hge := psiFirstShell_sub_zero_ge_sum_shell α hTv_norm u'
  have hpsi_eq : psiFirstShell α v' u' - psiFirstShell α v' 0 =
      psiFirstShell α v u - psiFirstShell α v 0 := by
    rw [hT_psi, psiFirstShell_zero hTv_norm, psiFirstShell_zero hv]
  linarith

/-- Lemma C.4 (`lem:uvsmallularge`): under `0 < α ≤ alphaBar`, `‖v‖ = 1`, `u ∈ hexVoronoiCell`,
small `|⟪u, v⟫|`, and `muStar ≤ (π / α) * ‖u‖`, we have
`(1 / 5) * ‖u‖² * exp (-(π / α) * r_*²) ≤ psiFirstShell α v u - psiFirstShell α v 0`. -/
theorem psiFirstShell_sub_zero_ge_u_large {α : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ hexVoronoiCell)
    (huv : |⟪u, v⟫_ℝ| ≤ Real.sqrt (301 / 100) * rStar *
        Real.exp (Real.pi / (2 * α) * (‖u‖ ^ 2 - rStar ^ 2)))
    (hu_large : muStar ≤ (Real.pi / α) * ‖u‖) :
    (1 / 5 : ℝ) * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      psiFirstShell α v u - psiFirstShell α v 0 := by
  have hu_sq : ‖u‖ ^ 2 ≤ rStar ^ 2 / 3 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg u) (norm_le_of_mem_hexVoronoiCell hu) 2
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  exact (mul_le_mul_of_nonneg_right (by linarith [rStar_sq_lt] : (1 / 5 : ℝ) * ‖u‖ ^ 2 ≤ 1 / 10)
    (Real.exp_pos _).le).trans (psiFirstShell_sub_zero_ge_u_large_const hα0 hα hv hu huv hu_large)

end LemmaC4

/-- Combined small-`α` first-shell coercivity bound (Claim C.2 + Lemma C.3 + Lemma C.4): for all
`0 < α ≤ alphaBar`, unit `v`, and `u ∈ hexVoronoiCell`,
`(1 / 100) * ‖u‖² * exp (-(π / α) * r_*²) ≤ psiFirstShell α v u - psiFirstShell α v 0`. -/
theorem psiFirstShell_sub_zero_ge_small_alpha {α : ℝ} (hα0 : 0 < α) (hα : α ≤ alphaBar)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ hexVoronoiCell) :
    (1 / 100 : ℝ) * ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) ≤
      psiFirstShell α v u - psiFirstShell α v 0 := by
  have hnn : 0 ≤ ‖u‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2) := by positivity
  rcases le_total
      (Real.sqrt (301 / 100) * rStar * Real.exp (Real.pi / (2 * α) * (‖u‖ ^ 2 - rStar ^ 2)))
      |⟪u, v⟫_ℝ| with huv | huv
  · linarith [psiFirstShell_sub_zero_ge_uv_large hα0 hv hu huv]
  · rcases le_total ((Real.pi / α) * ‖u‖) muStar with hus | hul
    · exact psiFirstShell_sub_zero_ge_u_small hα0 hα hv huv hus
    · linarith [psiFirstShell_sub_zero_ge_u_large hα0 hα hv hu huv hul]

end Papers.arxiv_2511_03353
