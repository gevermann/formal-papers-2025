module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Compactification
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Cross-Ratio, Geodesic Angles, and Busemann Cocycle

Formalization of the hyperbolic-geometry preliminaries on the Poincaré upper half-plane `ℍ` and
its ideal boundary `∂ℍ = OnePoint ℝ` from Amadou Sy and Masseye Gaye (listed as Masseye Gaye et
Amadou Sy in the manuscript), *R\'ecurrence ou non minimalit\'e des adh\'erences des orbites
irr\'eguli\`eres du flot horocyclique de finesse infinie* (`arXiv:2512.13519v2`, `Minimality.tex`,
Sections 2.2 and 2.5).

## Main declarations

- **`PSL(2, ℝ)` boundary formulas**:
  - `Papers.arxiv_2512_13519.mk_smul_infty_eq_div`,
    `Papers.arxiv_2512_13519.mk_smul_coe_eq_div`,
    `Papers.arxiv_2512_13519.pslS_smul_coe_of_ne_zero`,
    `Papers.arxiv_2512_13519.rotation_smul_zero`,
    `Papers.arxiv_2512_13519.rotation_smul_infty`.
- **Cross-ratio on `∂ℍ = OnePoint ℝ`**:
  - `Papers.arxiv_2512_13519.crossRatio`,
    `Papers.arxiv_2512_13519.crossRatio_coe_coe_coe_coe`,
    `Papers.arxiv_2512_13519.crossRatio_coe_coe_coe_infty`,
    `Papers.arxiv_2512_13519.crossRatio_coe_coe_infty_coe`,
    `Papers.arxiv_2512_13519.crossRatio_coe_infty_coe_coe`,
    `Papers.arxiv_2512_13519.crossRatio_infty_coe_coe_coe`,
    `Papers.arxiv_2512_13519.crossRatio_smul`.
- **Cyclic ordering and angle between intersecting geodesics**:
  - `Papers.arxiv_2512_13519.IsCyclicallyOrdered`,
    `Papers.arxiv_2512_13519.isCyclicallyOrdered_smul`,
    `Papers.arxiv_2512_13519.isCyclicallyOrdered_iff_of_fin`,
    `Papers.arxiv_2512_13519.isCyclicallyOrdered_coe_coe_coe_infty_iff`,
    `Papers.arxiv_2512_13519.crossRatio_eq_cos_geodesicAngle_add_one_div_two`.
- **Busemann cocycle on `ℍ`**:
  - `Papers.arxiv_2512_13519.busemannCocycle`,
    `Papers.arxiv_2512_13519.busemannCocycle_self`,
    `Papers.arxiv_2512_13519.busemannCocycle_add`,
    `Papers.arxiv_2512_13519.busemannCocycle_symm`,
    `Papers.arxiv_2512_13519.busemannCocycle_smul`,
    `Papers.arxiv_2512_13519.busemannCocycle_geodesicLine`,
    `Papers.arxiv_2512_13519.busemannCocycle_infty_smul_I`.

## Source correspondence

- `Minimality.tex` (`arXiv:2512.13519v2`):
  - Section 2.2, Definition 2.2: `crossRatio` and `crossRatio_smul`.
  - Section 2.2, Lemma 2.3: `IsCyclicallyOrdered` and
    `crossRatio_eq_cos_geodesicAngle_add_one_div_two`.
  - Section 2.5: `busemannCocycle`, `busemannCocycle_add`, `busemannCocycle_symm`,
    `busemannCocycle_smul`, `busemannCocycle_geodesicLine`, and `busemannCocycle_infty_smul_I`.
-/

public section

noncomputable section

open Topology Filter UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty mk_smul_infty_eq_infty_iff)
open Matrix.SpecialLinearGroup (dilation rotation)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero geodesicLine_one_apply
  smul_geodesicLine geodesicAngle geodesicAngle_mul geodesicAngle_one_rotation
  dilation_smul_zero dilation_smul_infty dilation_smul_coe coe_dilation_smul
  pslS_smul_zero pslS_smul_infty pslS_smul upperRightHom_smul
  exists_eq_upperRightHom_mul_dilation)
open scoped MatrixGroups OnePoint

namespace Papers.arxiv_2512_13519

/-! ### `PSL(2, ℝ)` boundary formulas -/

/-- When `A 1 0 ≠ 0`, the class of `A : SL(2, ℝ)` in `PSL(2, ℝ)` sends `∞` to `A 0 0 / A 1 0`. -/
theorem mk_smul_infty_eq_div {A : SL(2, ℝ)} (h : A 1 0 ≠ 0) :
    (A : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ((A 0 0 / A 1 0 : ℝ) : OnePoint ℝ) := by
  simp [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite, h]

/-- When `A 1 0 * x + A 1 1 ≠ 0`, the class of `A : SL(2, ℝ)` in `PSL(2, ℝ)` sends `x : ℝ` to
`(A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)`. -/
theorem mk_smul_coe_eq_div {A : SL(2, ℝ)} {x : ℝ} (h : A 1 0 * x + A 1 1 ≠ 0) :
    (A : PSL(2, ℝ)) • (x : OnePoint ℝ) =
      (((A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) : ℝ) : OnePoint ℝ) := by
  simp [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, h]

/-- The inversion `TauCeti.pslS` sends a nonzero real point `x` to `-1 / x`. -/
theorem pslS_smul_coe_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    TauCeti.pslS • (x : OnePoint ℝ) = ((-1 / x : ℝ) : OnePoint ℝ) := by
  have hS : TauCeti.pslS =
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S : SL(2, ℝ)) :
        PSL(2, ℝ)) := by
    rw [TauCeti.pslS_def, psl2zToPSL2R_mk, sl2zToPSL2R_apply]
  rw [hS, mk_smul_coe_eq_div]
  · simp [ModularGroup.coe_S]
  · simp [ModularGroup.coe_S, hx]

/-- When `cos θ ≠ 0`, the rotation `rotation θ` sends the ideal point `0` to `tan θ`. -/
theorem rotation_smul_zero {θ : ℝ} (h : Real.cos θ ≠ 0) :
    (↑(rotation θ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = ((Real.tan θ : ℝ) : OnePoint ℝ) := by
  rw [mk_smul_coe_eq_div]
  · simp [Real.tan_eq_sin_div_cos]
  · simpa using h

private theorem rotation_smul_zero_of_cos_eq_zero {θ : ℝ} (h : Real.cos θ = 0) :
    (↑(rotation θ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
  simp [OnePoint.pslMk_smul, h]

/-- When `sin θ ≠ 0`, the rotation `rotation θ` sends the ideal point `∞` to `-cos θ / sin θ`. -/
theorem rotation_smul_infty {θ : ℝ} (h : Real.sin θ ≠ 0) :
    (↑(rotation θ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) =
      ((-Real.cos θ / Real.sin θ : ℝ) : OnePoint ℝ) := by
  rw [mk_smul_infty_eq_div]
  · simp [div_neg, neg_div]
  · simpa using h

/-! ### Cross-ratio on `∂ℍ = OnePoint ℝ` -/

/-- Cross-ratio `[a; b; c; d]` of four points on the ideal boundary `∂ℍ = OnePoint ℝ`. -/
@[expose] def crossRatio (a b c d : OnePoint ℝ) : ℝ :=
  match a, b, c, d with
  | some a, some b, some c, some d => ((a - c) * (b - d)) / ((a - d) * (b - c))
  | some a, some b, some c, none => (a - c) / (b - c)
  | some a, some b, none, some d => (b - d) / (a - d)
  | some a, none, some c, some d => (a - c) / (a - d)
  | none, some b, some c, some d => (b - d) / (b - c)
  | _, _, _, _ => 0

/-- Unfolding equation for `crossRatio`. -/
theorem crossRatio_def (a b c d : OnePoint ℝ) :
    crossRatio a b c d = match a, b, c, d with
      | some a, some b, some c, some d => ((a - c) * (b - d)) / ((a - d) * (b - c))
      | some a, some b, some c, none => (a - c) / (b - c)
      | some a, some b, none, some d => (b - d) / (a - d)
      | some a, none, some c, some d => (a - c) / (a - d)
      | none, some b, some c, some d => (b - d) / (b - c)
      | _, _, _, _ => 0 :=
  rfl

/-- Cross-ratio of four finite boundary points. -/
@[simp]
theorem crossRatio_coe_coe_coe_coe (a b c d : ℝ) :
    crossRatio (a : OnePoint ℝ) (b : OnePoint ℝ) (c : OnePoint ℝ) (d : OnePoint ℝ) =
      ((a - c) * (b - d)) / ((a - d) * (b - c)) :=
  rfl

/-- Cross-ratio `[a; b; c; ∞] = (a - c) / (b - c)`. -/
@[simp]
theorem crossRatio_coe_coe_coe_infty (a b c : ℝ) :
    crossRatio (a : OnePoint ℝ) (b : OnePoint ℝ) (c : OnePoint ℝ) ∞ = (a - c) / (b - c) :=
  rfl

/-- Cross-ratio `[a; b; ∞; d] = (b - d) / (a - d)`. -/
@[simp]
theorem crossRatio_coe_coe_infty_coe (a b d : ℝ) :
    crossRatio (a : OnePoint ℝ) (b : OnePoint ℝ) ∞ (d : OnePoint ℝ) = (b - d) / (a - d) :=
  rfl

/-- Cross-ratio `[a; ∞; c; d] = (a - c) / (a - d)`. -/
@[simp]
theorem crossRatio_coe_infty_coe_coe (a c d : ℝ) :
    crossRatio (a : OnePoint ℝ) ∞ (c : OnePoint ℝ) (d : OnePoint ℝ) = (a - c) / (a - d) :=
  rfl

/-- Cross-ratio `[∞; b; c; d] = (b - d) / (b - c)`. -/
@[simp]
theorem crossRatio_infty_coe_coe_coe (b c d : ℝ) :
    crossRatio ∞ (b : OnePoint ℝ) (c : OnePoint ℝ) (d : OnePoint ℝ) = (b - d) / (b - c) :=
  rfl

/-- Bruhat decomposition of `PSL(2, ℝ)` into translations, dilations, and `pslS`. -/
private theorem exists_bruhat_decomposition (g : PSL(2, ℝ)) :
    (∃ a s : ℝ, g = upperRightHom a * ↑(dilation s)) ∨
      ∃ x a s : ℝ, g = upperRightHom x * TauCeti.pslS * upperRightHom a * ↑(dilation s) := by
  induction hinf : g • (∞ : OnePoint ℝ) using OnePoint.rec with
  | infty => exact Or.inl (exists_eq_upperRightHom_mul_dilation hinf)
  | coe x =>
    have hfix : (TauCeti.pslS * upperRightHom (-x) * g) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, mul_smul, hinf, upperRightHom_smul_coe, add_neg_cancel, pslS_smul_zero]
    obtain ⟨a, s, has⟩ := exists_eq_upperRightHom_mul_dilation hfix
    refine Or.inr ⟨x, a, s, ?_⟩
    have hS2 : TauCeti.pslS * TauCeti.pslS = 1 := by
      conv_lhs => rhs; rw [← TauCeti.pslS_inv]
      rw [mul_inv_cancel]
    have hT2 : upperRightHom x * upperRightHom (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    calc g = 1 * g := (one_mul g).symm
      _ = (upperRightHom x * upperRightHom (-x)) * g := by rw [hT2]
      _ = upperRightHom x * (1 * (upperRightHom (-x) * g)) := by rw [mul_assoc, one_mul]
      _ = upperRightHom x * ((TauCeti.pslS * TauCeti.pslS) * (upperRightHom (-x) * g)) := by
          rw [hS2]
      _ = upperRightHom x * (TauCeti.pslS * (TauCeti.pslS * upperRightHom (-x) * g)) := by
          simp only [mul_assoc]
      _ = upperRightHom x * TauCeti.pslS * upperRightHom a * ↑(dilation s) := by
          rw [has]
          simp only [mul_assoc]

/-- Bridge between the real-valued `crossRatio a b c d` and TauCeti's projective
`OnePoint.crossRatio c b d a` for pairwise distinct ideal points. -/
private theorem coe_crossRatio_eq_onePoint {a b c d : OnePoint ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (crossRatio a b c d : OnePoint ℝ) = OnePoint.crossRatio c b d a := by
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => exact False.elim (hab rfl)
    | coe b =>
      induction c using OnePoint.rec with
      | infty => exact False.elim (hac rfl)
      | coe c =>
        induction d using OnePoint.rec with
        | infty => exact False.elim (had rfl)
        | coe d =>
          simp only [ne_eq, OnePoint.coe_eq_coe] at *
          rw [crossRatio_infty_coe_coe_coe,
            OnePoint.crossRatio_coe_coe_coe_infty (Ne.symm hbc) hcd hbd]
  | coe a =>
    induction b using OnePoint.rec with
    | infty =>
      induction c using OnePoint.rec with
      | infty => exact False.elim (hbc rfl)
      | coe c =>
        induction d using OnePoint.rec with
        | infty => exact False.elim (hbd rfl)
        | coe d =>
          simp only [ne_eq, OnePoint.coe_eq_coe] at *
          have had' : a - d ≠ 0 := sub_ne_zero.mpr had
          have hdc' : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
          have h1 : (a - c) / (d - c) ≠ 1 := by
            intro heq
            apply had
            have := (div_eq_one_iff_eq hdc').mp heq
            linarith
          have hswap := OnePoint.crossRatio_swap_second_third
            (OnePoint.crossRatio_coe_coe_infty_coe hcd a) h1
          rw [hswap, crossRatio_coe_infty_coe_coe]
          congr 1
          field_simp [hdc', had']
          ring
    | coe b =>
      induction c using OnePoint.rec with
      | infty =>
        induction d using OnePoint.rec with
        | infty => exact False.elim (hcd rfl)
        | coe d =>
          simp only [ne_eq, OnePoint.coe_eq_coe] at *
          have hne0 : (a - d) / (b - d) ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbd)
          have hswap := OnePoint.crossRatio_swap_first_third
            (OnePoint.crossRatio_coe_coe_infty_coe (Ne.symm hbd) a) hne0
          rw [hswap, crossRatio_coe_coe_infty_coe, inv_div]
      | coe c =>
        induction d using OnePoint.rec with
        | infty =>
          simp only [ne_eq, OnePoint.coe_eq_coe] at *
          rw [crossRatio_coe_coe_coe_infty, OnePoint.crossRatio_coe_coe_infty_coe (Ne.symm hbc)]
        | coe d =>
          simp only [ne_eq, OnePoint.coe_eq_coe] at *
          rw [crossRatio_coe_coe_coe_coe, OnePoint.crossRatio_coe (Ne.symm hbc) hcd hbd had]

/-- **Möbius invariance of the cross-ratio**: for any `g : PSL(2, ℝ)` and four pairwise distinct
points `a, b, c, d ∈ OnePoint ℝ`, `[g • a; g • b; g • c; g • d] = [a; b; c; d]`. -/
theorem crossRatio_smul (g : PSL(2, ℝ)) {a b c d : OnePoint ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatio (g • a) (g • b) (g • c) (g • d) = crossRatio a b c d := by
  have hinj := MulAction.injective (β := OnePoint ℝ) g
  apply OnePoint.coe_injective
  rw [coe_crossRatio_eq_onePoint (hinj.ne hab) (hinj.ne hac) (hinj.ne had)
      (hinj.ne hbc) (hinj.ne hbd) (hinj.ne hcd),
    OnePoint.crossRatio_psl_smul,
    ← coe_crossRatio_eq_onePoint hab hac had hbc hbd hcd]

/-! ### Cyclic ordering and angle between intersecting geodesics -/

/-- Four points `(a; c; b; d)` on `∂ℍ = OnePoint ℝ` lie in cyclic order around the boundary circle,
characterized by pairwise distinctness and `0 < [a; c; d; b] < 1`. -/
@[expose] def IsCyclicallyOrdered (a c b d : OnePoint ℝ) : Prop :=
  a ≠ c ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧ b ≠ d ∧
    0 < crossRatio a c d b ∧ crossRatio a c d b < 1

/-- Unfolding equation for `IsCyclicallyOrdered`. -/
theorem isCyclicallyOrdered_def (a c b d : OnePoint ℝ) :
    IsCyclicallyOrdered a c b d ↔
      a ≠ c ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧ b ≠ d ∧
        0 < crossRatio a c d b ∧ crossRatio a c d b < 1 :=
  Iff.rfl

/-- `PSL(2, ℝ)` preserves cyclic ordering of four boundary points. -/
theorem isCyclicallyOrdered_smul (g : PSL(2, ℝ)) {a c b d : OnePoint ℝ} :
    IsCyclicallyOrdered (g • a) (g • c) (g • b) (g • d) ↔ IsCyclicallyOrdered a c b d := by
  have hinj := MulAction.injective (β := OnePoint ℝ) g
  simp only [isCyclicallyOrdered_def, ne_eq, hinj.eq_iff]
  refine ⟨fun ⟨hac, hab, had, hcb, hcd, hbd, h0, h1⟩ ↦ ?_,
    fun ⟨hac, hab, had, hcb, hcd, hbd, h0, h1⟩ ↦ ?_⟩
  · have hcr := crossRatio_smul g hac had hab hcd hcb (Ne.symm hbd)
    exact ⟨hac, hab, had, hcb, hcd, hbd, hcr ▸ h0, hcr ▸ h1⟩
  · have hcr := crossRatio_smul g hac had hab hcd hcb (Ne.symm hbd)
    exact ⟨hac, hab, had, hcb, hcd, hbd, hcr.symm ▸ h0, hcr.symm ▸ h1⟩

/-- Helper characterizing `0 < x / y ∧ x / y < 1` via products with the denominator. -/
private theorem div_mem_Ioo_zero_one_iff {x y : ℝ} (hy : y ≠ 0) :
    (0 < x / y ∧ x / y < 1) ↔ 0 < x * y ∧ 0 < (y - x) * y := by
  rcases lt_or_gt_of_ne hy with hyneg | hypos
  · rw [div_pos_iff, div_lt_iff_of_neg hyneg, one_mul]
    constructor
    · rintro ⟨⟨_, hy0⟩ | ⟨hx, _⟩, hyx⟩
      · linarith
      · exact ⟨mul_pos_of_neg_of_neg hx hyneg, mul_pos_of_neg_of_neg (sub_neg.2 hyx) hyneg⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr ⟨by nlinarith, hyneg⟩, sub_neg.1 (by nlinarith)⟩
  · rw [div_pos_iff, div_lt_iff₀ hypos, one_mul]
    constructor
    · rintro ⟨⟨hx, _⟩ | ⟨_, hy0⟩, hxy⟩
      · exact ⟨mul_pos hx hypos, mul_pos (sub_pos.2 hxy) hypos⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl ⟨by nlinarith, hypos⟩, sub_pos.1 (by nlinarith)⟩

/-- Helper: `a < c < b < d` on `ℝ` implies `IsCyclicallyOrdered a c b d`. -/
private theorem isCyclicallyOrdered_of_lt_lt_lt {a c b d : ℝ}
    (h1 : a < c) (h2 : c < b) (h3 : b < d) :
    IsCyclicallyOrdered (a : OnePoint ℝ) (c : OnePoint ℝ) (b : OnePoint ℝ) (d : OnePoint ℝ) := by
  simp only [isCyclicallyOrdered_def, ne_eq, OnePoint.coe_eq_coe, crossRatio_coe_coe_coe_coe]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hy : (a - b) * (c - d) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (by linarith)) (sub_ne_zero.2 (by linarith))
  rw [div_mem_Ioo_zero_one_iff hy]
  have hsub : (a - b) * (c - d) - (a - d) * (c - b) = (a - c) * (b - d) := by ring
  rw [hsub]
  exact ⟨mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (mul_pos_of_neg_of_neg (by linarith) (by linarith)),
    mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))⟩

/-- Helper: cyclic rotation of four finite reals preserves `IsCyclicallyOrdered`. -/
private theorem isCyclicallyOrdered_of_fin_rotate {a c b d : ℝ}
    (h : IsCyclicallyOrdered (c : OnePoint ℝ) (b : OnePoint ℝ) (d : OnePoint ℝ) (a : OnePoint ℝ)) :
    IsCyclicallyOrdered (a : OnePoint ℝ) (c : OnePoint ℝ) (b : OnePoint ℝ) (d : OnePoint ℝ) := by
  simp only [isCyclicallyOrdered_def, ne_eq, OnePoint.coe_eq_coe,
    crossRatio_coe_coe_coe_coe] at h ⊢
  obtain ⟨hcb, hcd, hca, hbd, hba, hda, h0, h1⟩ := h
  have h1' : c - d ≠ 0 := sub_ne_zero.2 hcd
  have h2' : b - a ≠ 0 := sub_ne_zero.2 hba
  have h3' : a - b ≠ 0 := sub_ne_zero.2 (Ne.symm hba)
  have hsum : (c - a) * (b - d) / ((c - d) * (b - a)) +
      (a - d) * (c - b) / ((a - b) * (c - d)) = 1 := by
    field_simp
    ring
  refine ⟨Ne.symm hca, Ne.symm hba, Ne.symm hda, hcb, hcd, hbd, ?_, ?_⟩ <;> linarith

/-- Helper: reversal of four finite reals preserves `IsCyclicallyOrdered`. -/
private theorem isCyclicallyOrdered_of_fin_rev {a c b d : ℝ}
    (h : IsCyclicallyOrdered (d : OnePoint ℝ) (b : OnePoint ℝ) (c : OnePoint ℝ) (a : OnePoint ℝ)) :
    IsCyclicallyOrdered (a : OnePoint ℝ) (c : OnePoint ℝ) (b : OnePoint ℝ) (d : OnePoint ℝ) := by
  simp only [isCyclicallyOrdered_def, ne_eq, OnePoint.coe_eq_coe,
    crossRatio_coe_coe_coe_coe] at h ⊢
  obtain ⟨hdb, hdc, hda, hbc, hba, hca, h0, h1⟩ := h
  have h1' : d - c ≠ 0 := sub_ne_zero.2 hdc
  have h2' : b - a ≠ 0 := sub_ne_zero.2 hba
  have h3' : a - b ≠ 0 := sub_ne_zero.2 (Ne.symm hba)
  have h4' : c - d ≠ 0 := sub_ne_zero.2 (Ne.symm hdc)
  have heq : (d - a) * (b - c) / ((d - c) * (b - a)) =
      (a - d) * (c - b) / ((a - b) * (c - d)) := by
    field_simp
    ring
  exact ⟨Ne.symm hca, Ne.symm hba, Ne.symm hda, Ne.symm hbc, Ne.symm hdc, Ne.symm hdb,
    heq ▸ h0, heq ▸ h1⟩

/-- On four finite reals `a, c, b, d`, `IsCyclicallyOrdered a c b d` holds if and only if
`(a; c; b; d)` is cyclically ordered (with either orientation) on `ℝ`. -/
theorem isCyclicallyOrdered_iff_of_fin (a c b d : ℝ) :
    IsCyclicallyOrdered (a : OnePoint ℝ) (c : OnePoint ℝ) (b : OnePoint ℝ) (d : OnePoint ℝ) ↔
      ((a < c ∧ c < b ∧ b < d) ∨ (c < b ∧ b < d ∧ d < a) ∨
        (b < d ∧ d < a ∧ a < c) ∨ (d < a ∧ a < c ∧ c < b)) ∨
      ((d < b ∧ b < c ∧ c < a) ∨ (b < c ∧ c < a ∧ a < d) ∨
        (c < a ∧ a < d ∧ d < b) ∨ (a < d ∧ d < b ∧ b < c)) := by
  constructor
  · simp only [isCyclicallyOrdered_def, ne_eq, OnePoint.coe_eq_coe, crossRatio_coe_coe_coe_coe]
    rintro ⟨hac, hab, had, hcb, hcd, hbd, h0, h1⟩
    have hy : (a - b) * (c - d) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hcd)
    obtain ⟨hp1, hp2⟩ := (div_mem_Ioo_zero_one_iff hy).1 ⟨h0, h1⟩
    have hsub : (a - b) * (c - d) - (a - d) * (c - b) = (a - c) * (b - d) := by ring
    rw [hsub] at hp2
    rcases lt_or_gt_of_ne hab with hab' | hab' <;> rcases lt_or_gt_of_ne hcd with hcd' | hcd'
    · have hyd : 0 < (a - b) * (c - d) := mul_pos_of_neg_of_neg (sub_neg.2 hab') (sub_neg.2 hcd')
      have hnum1 : 0 < (a - d) * (c - b) := pos_of_mul_pos_left hp1 hyd.le
      have hnum2 : 0 < (a - c) * (b - d) := pos_of_mul_pos_left hp2 hyd.le
      rcases lt_or_gt_of_ne had with had' | had' <;> rcases lt_or_gt_of_ne hac with hac' | hac'
      · have hcb' : c < b := by nlinarith
        have hbd' : b < d := by nlinarith
        exact Or.inl (Or.inl ⟨hac', hcb', hbd'⟩)
      · have hcb' : c < b := by nlinarith
        have hbd' : d < b := by nlinarith
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hac', had', hbd'⟩)))
      · have hcb' : b < c := by nlinarith
        linarith
      · have hcb' : b < c := by nlinarith
        have hbd' : d < b := by nlinarith
        exact Or.inr (Or.inl ⟨hbd', hcb', hac'⟩)
    · have hyd : (a - b) * (c - d) < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hab') (sub_pos.2 hcd')
      have hnum1 : (a - d) * (c - b) < 0 := neg_of_mul_pos_left hp1 hyd.le
      have hnum2 : (a - c) * (b - d) < 0 := neg_of_mul_pos_left hp2 hyd.le
      rcases lt_or_gt_of_ne had with had' | had' <;> rcases lt_or_gt_of_ne hac with hac' | hac'
      · have hcb' : b < c := by nlinarith
        have hbd' : d < b := by nlinarith
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨had', hbd', hcb'⟩)))
      · have hcb' : b < c := by nlinarith
        have hbd' : b < d := by nlinarith
        linarith
      · have hcb' : c < b := by nlinarith
        have hbd' : d < b := by nlinarith
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨had', hac', hcb'⟩)))
      · have hcb' : c < b := by nlinarith
        have hbd' : b < d := by nlinarith
        linarith
    · have hyd : (a - b) * (c - d) < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hab') (sub_neg.2 hcd')
      have hnum1 : (a - d) * (c - b) < 0 := neg_of_mul_pos_left hp1 hyd.le
      have hnum2 : (a - c) * (b - d) < 0 := neg_of_mul_pos_left hp2 hyd.le
      rcases lt_or_gt_of_ne had with had' | had' <;> rcases lt_or_gt_of_ne hac with hac' | hac'
      · have hcb' : b < c := by nlinarith
        have hbd' : d < b := by nlinarith
        linarith
      · have hcb' : b < c := by nlinarith
        have hbd' : b < d := by nlinarith
        exact Or.inr (Or.inr (Or.inl ⟨hcb', hac', had'⟩))
      · have hcb' : c < b := by nlinarith
        linarith
      · have hcb' : c < b := by nlinarith
        have hbd' : b < d := by nlinarith
        exact Or.inl (Or.inr (Or.inl ⟨hcb', hbd', had'⟩))
    · have hyd : 0 < (a - b) * (c - d) := mul_pos (sub_pos.2 hab') (sub_pos.2 hcd')
      have hnum1 : 0 < (a - d) * (c - b) := pos_of_mul_pos_left hp1 hyd.le
      have hnum2 : 0 < (a - c) * (b - d) := pos_of_mul_pos_left hp2 hyd.le
      rcases lt_or_gt_of_ne had with had' | had' <;> rcases lt_or_gt_of_ne hac with hac' | hac'
      · have hcb' : c < b := by nlinarith
        linarith
      · have hcb' : c < b := by nlinarith
        have hbd' : d < b := by nlinarith
        linarith
      · have hcb' : b < c := by nlinarith
        have hbd' : b < d := by nlinarith
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hbd', had', hac'⟩)))
      · have hcb' : b < c := by nlinarith
        have hbd' : d < b := by nlinarith
        exact Or.inr (Or.inl ⟨hbd', hcb', hac'⟩)
  · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) |
      (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩))
    · exact isCyclicallyOrdered_of_lt_lt_lt h1 h2 h3
    · exact isCyclicallyOrdered_of_fin_rotate (isCyclicallyOrdered_of_lt_lt_lt h1 h2 h3)
    · exact isCyclicallyOrdered_of_fin_rotate
        (isCyclicallyOrdered_of_fin_rotate (isCyclicallyOrdered_of_lt_lt_lt h1 h2 h3))
    · exact isCyclicallyOrdered_of_fin_rotate (isCyclicallyOrdered_of_fin_rotate
        (isCyclicallyOrdered_of_fin_rotate (isCyclicallyOrdered_of_lt_lt_lt h1 h2 h3)))
    · exact isCyclicallyOrdered_of_fin_rev (isCyclicallyOrdered_of_lt_lt_lt h1 h2 h3)
    · exact isCyclicallyOrdered_of_fin_rev
        (isCyclicallyOrdered_of_fin_rotate (isCyclicallyOrdered_of_lt_lt_lt h1 h2 h3))
    · exact isCyclicallyOrdered_of_fin_rev (isCyclicallyOrdered_of_fin_rotate
        (isCyclicallyOrdered_of_fin_rotate (isCyclicallyOrdered_of_lt_lt_lt h1 h2 h3)))
    · exact isCyclicallyOrdered_of_fin_rev (isCyclicallyOrdered_of_fin_rotate
        (isCyclicallyOrdered_of_fin_rotate
          (isCyclicallyOrdered_of_fin_rotate (isCyclicallyOrdered_of_lt_lt_lt h1 h2 h3))))

/-- On three finite reals `a, c, b` with `d = ∞`, `IsCyclicallyOrdered a c b ∞` holds if and
only if `c` lies strictly between `a` and `b`. -/
theorem isCyclicallyOrdered_coe_coe_coe_infty_iff (a c b : ℝ) :
    IsCyclicallyOrdered (a : OnePoint ℝ) (c : OnePoint ℝ) (b : OnePoint ℝ) ∞ ↔
      (a < c ∧ c < b) ∨ (b < c ∧ c < a) := by
  simp only [isCyclicallyOrdered_def, ne_eq, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty,
    not_false_eq_true, true_and, crossRatio_coe_coe_infty_coe]
  constructor
  · rintro ⟨hac, hab, hcb, h0, h1⟩
    have hy : a - b ≠ 0 := sub_ne_zero.2 hab
    obtain ⟨hp1, hp2⟩ := (div_mem_Ioo_zero_one_iff hy).1 ⟨h0, h1⟩
    have hsub : a - b - (c - b) = a - c := by ring
    rw [hsub] at hp2
    rcases lt_or_gt_of_ne hab with hab' | hab'
    · have hcb' : c < b := sub_neg.1 (neg_of_mul_pos_left hp1 (sub_neg.2 hab').le)
      have hac' : a < c := sub_neg.1 (neg_of_mul_pos_left hp2 (sub_neg.2 hab').le)
      exact Or.inl ⟨hac', hcb'⟩
    · have hcb' : b < c := sub_pos.1 (pos_of_mul_pos_left hp1 (sub_pos.2 hab').le)
      have hac' : c < a := sub_pos.1 (pos_of_mul_pos_left hp2 (sub_pos.2 hab').le)
      exact Or.inr ⟨hcb', hac'⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [div_mem_Ioo_zero_one_iff (sub_ne_zero.2 (by linarith))]
      have hsub : a - b - (c - b) = a - c := by ring
      rw [hsub]
      exact ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith),
        mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    · refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [div_mem_Ioo_zero_one_iff (sub_ne_zero.2 (by linarith))]
      have hsub : a - b - (c - b) = a - c := by ring
      rw [hsub]
      exact ⟨mul_pos (by linarith) (by linarith), mul_pos (by linarith) (by linarith)⟩

/-- Shifting the angle of a rotation by `π` negates the matrix in `SL(2, ℝ)`. -/
private theorem rotation_add_pi (θ : ℝ) :
    rotation (θ + Real.pi) = -rotation θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Shifting the angle of a rotation by a natural multiple of `π` preserves its `PSL(2, ℝ)`
class. -/
private theorem pslMk_rotation_add_nat_mul_pi (θ : ℝ) (n : ℕ) :
    (↑(rotation (θ + n * Real.pi)) : PSL(2, ℝ)) = ↑(rotation θ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : θ + ((k + 1 : ℕ) : ℝ) * Real.pi = (θ + k * Real.pi) + Real.pi := by
      push_cast
      ring
    rw [h, rotation_add_pi, Matrix.ProjectiveSpecialLinearGroup.mk_neg, ih]

/-- Shifting the angle of a rotation by an integer multiple of `π` preserves its `PSL(2, ℝ)`
class. -/
private theorem pslMk_rotation_add_int_mul_pi (θ : ℝ) (n : ℤ) :
    (↑(rotation (θ + n * Real.pi)) : PSL(2, ℝ)) = ↑(rotation θ) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using pslMk_rotation_add_nat_mul_pi θ k
  · have h := pslMk_rotation_add_nat_mul_pi (θ - k * Real.pi) k
    have h1 : θ - (k : ℝ) * Real.pi + (k : ℝ) * Real.pi = θ := by ring
    have h2 : θ + ((-(k : ℤ) : ℤ) : ℝ) * Real.pi = θ - (k : ℝ) * Real.pi := by
      push_cast
      ring
    rw [h1] at h
    rw [h2, ← h]

/-- Every element of `PSL(2, ℝ)` fixing `I` is represented by `rotation φ` with `|φ| ≤ π / 2`. -/
private theorem exists_rotation_abs_le_pi_div_two {k : PSL(2, ℝ)}
    (hk : k • UpperHalfPlane.I = UpperHalfPlane.I) :
    ∃ φ : ℝ, |φ| ≤ Real.pi / 2 ∧ k = ↑(rotation φ) := by
  obtain ⟨θ, rfl⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hk
  let m : ℤ := ⌊(θ + Real.pi / 2) / Real.pi⌋
  refine ⟨θ + (-m : ℤ) * Real.pi, ?_, (pslMk_rotation_add_int_mul_pi θ (-m)).symm⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : (m : ℝ) * Real.pi ≤ θ + Real.pi / 2 := (le_div_iff₀ hpi).1 (Int.floor_le _)
  have hlt : θ + Real.pi / 2 < ((m : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one _)
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-- **Angle and cross-ratio of intersecting geodesics (Lemma 2.3)**: if the geodesic lines
`geodesicLine g₁` and `geodesicLine g₂` intersect at parameter `0` and their ideal endpoints are
cyclically ordered as `(g₁ • 0; g₂ • 0; g₁ • ∞; g₂ • ∞)`, then the cross-ratio
`[g₁ • 0; g₂ • 0; g₂ • ∞; g₁ • ∞]` equals `(cos(geodesicAngle g₁ g₂) + 1) / 2`. -/
theorem crossRatio_eq_cos_geodesicAngle_add_one_div_two {g₁ g₂ : PSL(2, ℝ)}
    (h0 : geodesicLine g₁ 0 = geodesicLine g₂ 0)
    (hord : IsCyclicallyOrdered (g₁ • ((0 : ℝ) : OnePoint ℝ)) (g₂ • ((0 : ℝ) : OnePoint ℝ))
      (g₁ • (∞ : OnePoint ℝ)) (g₂ • (∞ : OnePoint ℝ))) :
    crossRatio (g₁ • ((0 : ℝ) : OnePoint ℝ)) (g₂ • ((0 : ℝ) : OnePoint ℝ))
      (g₂ • (∞ : OnePoint ℝ)) (g₁ • (∞ : OnePoint ℝ)) =
      (Real.cos (geodesicAngle g₁ g₂) + 1) / 2 := by
  have hkI : (g₁⁻¹ * g₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, ← geodesicLine_zero, ← h0, geodesicLine_zero, inv_smul_smul]
  obtain ⟨φ, hφ, hk⟩ := exists_rotation_abs_le_pi_div_two hkI
  have hg₂ : g₂ = g₁ * ↑(rotation φ) := by
    rw [← hk, mul_inv_cancel_left]
  have hangle : geodesicAngle g₁ g₂ = 2 * |φ| := by
    calc geodesicAngle g₁ g₂
        = geodesicAngle (g₁ * 1) (g₁ * ↑(rotation φ)) := by rw [mul_one, hg₂]
      _ = geodesicAngle 1 (↑(rotation φ)) := geodesicAngle_mul g₁ 1 (↑(rotation φ)) (by
          rw [geodesicLine_zero, geodesicLine_zero, one_smul, UpperHalfPlane.pslMk_smul,
            TauCeti.UpperHalfPlane.rotation_smul_I])
      _ = 2 * |φ| := geodesicAngle_one_rotation hφ
  obtain ⟨hac, hab, had, hcb, hcd, hbd, _, _⟩ := hord
  have hcr : crossRatio (g₁ • ((0 : ℝ) : OnePoint ℝ)) (g₂ • ((0 : ℝ) : OnePoint ℝ))
      (g₂ • (∞ : OnePoint ℝ)) (g₁ • (∞ : OnePoint ℝ)) =
      crossRatio ((0 : ℝ) : OnePoint ℝ) ((↑(rotation φ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ))
        ((↑(rotation φ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) ∞ := by
    have h12 : ((0 : ℝ) : OnePoint ℝ) ≠ (↑(rotation φ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) :=
      fun h ↦ hac (by rw [hg₂, mul_smul, ← h])
    have h13 : ((0 : ℝ) : OnePoint ℝ) ≠ (↑(rotation φ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) :=
      fun h ↦ had (by rw [hg₂, mul_smul, ← h])
    have h23 : (↑(rotation φ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) ≠
        (↑(rotation φ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) :=
      fun h ↦ hcd (by rw [hg₂, mul_smul, mul_smul, h])
    have h24 : (↑(rotation φ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ :=
      fun h ↦ hcb (by rw [hg₂, mul_smul, h])
    have h34 : (↑(rotation φ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) ≠ ∞ :=
      fun h ↦ hbd.symm (by rw [hg₂, mul_smul, h])
    rw [hg₂, mul_smul, mul_smul]
    exact crossRatio_smul g₁ h12 h13 (OnePoint.coe_ne_infty 0) h23 h24 h34
  have hcos : Real.cos φ ≠ 0 := by
    intro h
    have h' := rotation_smul_zero_of_cos_eq_zero h
    apply hcb
    rw [hg₂, mul_smul, h']
  have hsin : Real.sin φ ≠ 0 := by
    intro h
    have h' : (↑(rotation φ) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
      rw [mk_smul_infty_eq_infty_iff]
      simpa using h
    apply hbd
    rw [hg₂, mul_smul, h']
  rw [hcr, rotation_smul_zero hcos, rotation_smul_infty hsin, crossRatio_coe_coe_coe_infty,
    Real.tan_eq_sin_div_cos, hangle]
  have hcos2 : Real.cos (2 * |φ|) = 2 * Real.cos φ ^ 2 - 1 := by
    rw [show 2 * |φ| = |2 * φ| by rw [abs_mul, abs_two], Real.cos_abs, Real.cos_two_mul]
  rw [hcos2]
  have hpyth : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  field_simp
  rw [show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by linarith]
  ring

/-! ### Busemann cocycle on `ℍ` -/

/-- The Busemann cocycle `B_ξ(z, w)` on the upper half-plane `ℍ` anchored at `ξ ∈ OnePoint ℝ`. -/
@[expose] def busemannCocycle (ξ : OnePoint ℝ) (z w : ℍ) : ℝ :=
  match ξ with
  | none => Real.log (w.im / z.im)
  | some x =>
    Real.log ((Complex.normSq ((z : ℂ) - x) / Complex.normSq ((w : ℂ) - x)) * (w.im / z.im))

/-- Unfolding equation for `busemannCocycle`. -/
theorem busemannCocycle_def (ξ : OnePoint ℝ) (z w : ℍ) :
    busemannCocycle ξ z w = match ξ with
      | none => Real.log (w.im / z.im)
      | some x => Real.log
          ((Complex.normSq ((z : ℂ) - x) / Complex.normSq ((w : ℂ) - x)) * (w.im / z.im)) :=
  rfl

/-- Busemann cocycle anchored at `∞`: `B_∞(z, w) = log(Im w / Im z)`. -/
@[simp]
theorem busemannCocycle_infty (z w : ℍ) :
    busemannCocycle ∞ z w = Real.log (w.im / z.im) :=
  rfl

/-- Busemann cocycle anchored at a finite real point `x`:
`B_x(z, w) = log((|z - x|² / |w - x|²) * (Im w / Im z))`. -/
@[simp]
theorem busemannCocycle_coe (x : ℝ) (z w : ℍ) :
    busemannCocycle (x : OnePoint ℝ) z w =
      Real.log ((Complex.normSq ((z : ℂ) - x) / Complex.normSq ((w : ℂ) - x)) * (w.im / z.im)) :=
  rfl

/-- For `z : ℍ` and `x : ℝ`, `|z - x|² > 0`. -/
private theorem normSq_sub_ofReal_pos (z : ℍ) (x : ℝ) :
    0 < Complex.normSq ((z : ℂ) - x) := by
  refine Complex.normSq_pos.2 fun h ↦ ?_
  have him := congrArg Complex.im h
  simp [z.im_ne_zero] at him

/-- The Busemann cocycle vanishes on the diagonal: `B_ξ(z, z) = 0`. -/
@[simp]
theorem busemannCocycle_self (ξ : OnePoint ℝ) (z : ℍ) :
    busemannCocycle ξ z z = 0 := by
  induction ξ using OnePoint.rec with
  | infty => simp [div_self z.im_pos.ne']
  | coe x =>
    simp [div_self (normSq_sub_ofReal_pos z x).ne', div_self z.im_pos.ne']

/-- **Cocycle identity**: `B_ξ(z₁, z₂) + B_ξ(z₂, z₃) = B_ξ(z₁, z₃)`. -/
theorem busemannCocycle_add (ξ : OnePoint ℝ) (z₁ z₂ z₃ : ℍ) :
    busemannCocycle ξ z₁ z₂ + busemannCocycle ξ z₂ z₃ = busemannCocycle ξ z₁ z₃ := by
  induction ξ using OnePoint.rec with
  | infty =>
    have h₁ : 0 < z₂.im / z₁.im := div_pos z₂.im_pos z₁.im_pos
    have h₂ : 0 < z₃.im / z₂.im := div_pos z₃.im_pos z₂.im_pos
    have hi₁ := z₁.im_pos
    have hi₂ := z₂.im_pos
    simp only [busemannCocycle_infty]
    rw [← Real.log_mul h₁.ne' h₂.ne']
    congr 1
    field_simp
  | coe x =>
    have hn₁ := normSq_sub_ofReal_pos z₁ x
    have hn₂ := normSq_sub_ofReal_pos z₂ x
    have hn₃ := normSq_sub_ofReal_pos z₃ x
    have hi₁ := z₁.im_pos
    have hi₂ := z₂.im_pos
    have hi₃ := z₃.im_pos
    simp only [busemannCocycle_coe]
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp

/-- **Antisymmetry**: `B_ξ(z, w) = -B_ξ(w, z)`. -/
theorem busemannCocycle_symm (ξ : OnePoint ℝ) (z w : ℍ) :
    busemannCocycle ξ z w = -busemannCocycle ξ w z := by
  have h := busemannCocycle_add ξ z w z
  rw [busemannCocycle_self] at h
  linarith

/-- Invariance of `busemannCocycle` under translations `upperRightHom t`. -/
private theorem busemannCocycle_upperRightHom_smul (t : ℝ) (ξ : OnePoint ℝ) (z w : ℍ) :
    busemannCocycle (upperRightHom t • ξ) (upperRightHom t • z) (upperRightHom t • w) =
      busemannCocycle ξ z w := by
  induction ξ using OnePoint.rec with
  | infty =>
    simp [upperRightHom_smul]
  | coe x =>
    have hz : ((upperRightHom t • z : ℍ) : ℂ) - ((x + t : ℝ) : ℂ) = (z : ℂ) - x := by
      rw [upperRightHom_smul, UpperHalfPlane.coe_vadd]
      push_cast
      ring
    have hw : ((upperRightHom t • w : ℍ) : ℂ) - ((x + t : ℝ) : ℂ) = (w : ℂ) - x := by
      rw [upperRightHom_smul, UpperHalfPlane.coe_vadd]
      push_cast
      ring
    simp only [upperRightHom_smul_coe, busemannCocycle_coe]
    rw [hz, hw, upperRightHom_smul, upperRightHom_smul]
    simp

/-- Invariance of `busemannCocycle` under dilations `↑(dilation s)`. -/
private theorem busemannCocycle_dilation_smul (s : ℝ) (ξ : OnePoint ℝ) (z w : ℍ) :
    busemannCocycle (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • ξ)
      (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • z)
      (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • w) = busemannCocycle ξ z w := by
  have he : Real.exp s ≠ 0 := Real.exp_ne_zero s
  have hzim : (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • z).im = Real.exp s * z.im := by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.pslMk_smul, coe_dilation_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
  have hwim : (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • w).im = Real.exp s * w.im := by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.pslMk_smul, coe_dilation_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
  induction ξ using OnePoint.rec with
  | infty =>
    simp only [dilation_smul_infty, busemannCocycle_infty, hzim, hwim]
    congr 1
    field_simp
  | coe x =>
    have hzn : Complex.normSq ((((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • z : ℍ) -
        ((Real.exp s * x : ℝ) : ℂ)) = Real.exp s ^ 2 * Complex.normSq ((z : ℂ) - x) := by
      rw [UpperHalfPlane.pslMk_smul, coe_dilation_smul]
      have hsub : (Real.exp s : ℂ) * (z : ℂ) - ((Real.exp s * x : ℝ) : ℂ) =
          (Real.exp s : ℂ) * ((z : ℂ) - x) := by
        push_cast
        ring
      rw [hsub, map_mul, Complex.normSq_ofReal, sq]
    have hwn : Complex.normSq ((((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) • w : ℍ) -
        ((Real.exp s * x : ℝ) : ℂ)) = Real.exp s ^ 2 * Complex.normSq ((w : ℂ) - x) := by
      rw [UpperHalfPlane.pslMk_smul, coe_dilation_smul]
      have hsub : (Real.exp s : ℂ) * (w : ℂ) - ((Real.exp s * x : ℝ) : ℂ) =
          (Real.exp s : ℂ) * ((w : ℂ) - x) := by
        push_cast
        ring
      rw [hsub, map_mul, Complex.normSq_ofReal, sq]
    simp only [dilation_smul_coe, busemannCocycle_coe, hzn, hwn, hzim, hwim]
    congr 1
    field_simp

/-- Imaginary part of `pslS • z`. -/
private theorem im_pslS_smul (z : ℍ) :
    (TauCeti.pslS • z).im = z.im / Complex.normSq (z : ℂ) := by
  rw [← UpperHalfPlane.coe_im, pslS_smul, ModularGroup.coe_S_smul]
  simp [Complex.div_im, Complex.normSq_apply]
  ring

/-- Invariance of `busemannCocycle` under `TauCeti.pslS`. -/
private theorem busemannCocycle_pslS_smul (ξ : OnePoint ℝ) (z w : ℍ) :
    busemannCocycle (TauCeti.pslS • ξ) (TauCeti.pslS • z) (TauCeti.pslS • w) =
      busemannCocycle ξ z w := by
  have hz0 : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hzn0 : Complex.normSq (z : ℂ) ≠ 0 := (Complex.normSq_pos.2 hz0).ne'
  have hwn0 : Complex.normSq (w : ℂ) ≠ 0 := (Complex.normSq_pos.2 hw0).ne'
  have hzi : z.im ≠ 0 := z.im_ne_zero
  have hwi : w.im ≠ 0 := w.im_ne_zero
  have hzs : Complex.normSq (((TauCeti.pslS • z : ℍ) : ℂ) - (0 : ℝ)) =
      1 / Complex.normSq (z : ℂ) := by
    rw [pslS_smul, ModularGroup.coe_S_smul]
    simp [Complex.normSq_neg, Complex.normSq_one]
  have hws : Complex.normSq (((TauCeti.pslS • w : ℍ) : ℂ) - (0 : ℝ)) =
      1 / Complex.normSq (w : ℂ) := by
    rw [pslS_smul, ModularGroup.coe_S_smul]
    simp [Complex.normSq_neg, Complex.normSq_one]
  induction ξ using OnePoint.rec with
  | infty =>
    simp only [pslS_smul_infty, busemannCocycle_coe, busemannCocycle_infty, hzs, hws, im_pslS_smul]
    congr 1
    field_simp
  | coe x =>
    by_cases hx : x = 0
    · subst hx
      simp only [pslS_smul_zero, busemannCocycle_infty, busemannCocycle_coe, im_pslS_smul]
      congr 1
      simp only [Complex.ofReal_zero, sub_zero]
      field_simp
    · have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
      have hzx : Complex.normSq (((TauCeti.pslS • z : ℍ) : ℂ) - ((-1 / x : ℝ) : ℂ)) =
          Complex.normSq ((z : ℂ) - x) / (Complex.normSq (z : ℂ) * x ^ 2) := by
        rw [pslS_smul, ModularGroup.coe_S_smul]
        have hsub : -1 / (z : ℂ) - ((-1 / x : ℝ) : ℂ) = ((z : ℂ) - x) / ((z : ℂ) * x) := by
          rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, div_sub_div _ _ hz0 hxC]
          ring
        rw [hsub, Complex.normSq_div, map_mul, Complex.normSq_ofReal, sq]
      have hwx : Complex.normSq (((TauCeti.pslS • w : ℍ) : ℂ) - ((-1 / x : ℝ) : ℂ)) =
          Complex.normSq ((w : ℂ) - x) / (Complex.normSq (w : ℂ) * x ^ 2) := by
        rw [pslS_smul, ModularGroup.coe_S_smul]
        have hsub : -1 / (w : ℂ) - ((-1 / x : ℝ) : ℂ) = ((w : ℂ) - x) / ((w : ℂ) * x) := by
          rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, div_sub_div _ _ hw0 hxC]
          ring
        rw [hsub, Complex.normSq_div, map_mul, Complex.normSq_ofReal, sq]
      rw [pslS_smul_coe_of_ne_zero hx]
      simp only [busemannCocycle_coe, hzx, hwx, im_pslS_smul]
      congr 1
      field_simp

/-- **`PSL(2, ℝ)`-invariance of the Busemann cocycle**: `B_{g • ξ}(g • z, g • w) = B_ξ(z, w)`. -/
theorem busemannCocycle_smul (g : PSL(2, ℝ)) (ξ : OnePoint ℝ) (z w : ℍ) :
    busemannCocycle (g • ξ) (g • z) (g • w) = busemannCocycle ξ z w := by
  rcases exists_bruhat_decomposition g with ⟨t, s, rfl⟩ | ⟨x, t, s, rfl⟩
  · rw [mul_smul, mul_smul, mul_smul, busemannCocycle_upperRightHom_smul,
      busemannCocycle_dilation_smul]
  · rw [mul_smul, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul,
      busemannCocycle_upperRightHom_smul, busemannCocycle_pslS_smul,
      busemannCocycle_upperRightHom_smul, busemannCocycle_dilation_smul]

/-- Along any unit-speed geodesic ray `geodesicLine g` with forward endpoint `g • ∞`,
`B_{g • ∞}(geodesicLine g 0, geodesicLine g t) = t`. -/
theorem busemannCocycle_geodesicLine (g : PSL(2, ℝ)) (t : ℝ) :
    busemannCocycle (g • (∞ : OnePoint ℝ)) (geodesicLine g 0) (geodesicLine g t) = t := by
  have h0 : geodesicLine g 0 = g • geodesicLine 1 0 := by rw [smul_geodesicLine, mul_one]
  have ht : geodesicLine g t = g • geodesicLine 1 t := by rw [smul_geodesicLine, mul_one]
  rw [h0, ht, busemannCocycle_smul, busemannCocycle_infty, geodesicLine_one_apply,
    geodesicLine_one_apply]
  simp [Real.exp_zero]

/-- Explicit formula for `B_∞((↑A) • i, i)` in terms of the bottom-row entries of `A : SL(2, ℝ)`. -/
theorem busemannCocycle_infty_smul_I (A : SL(2, ℝ)) :
    busemannCocycle ∞ ((↑A : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I =
      Real.log (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  have him : (((↑A : PSL(2, ℝ)) • UpperHalfPlane.I).im) = 1 / (A 1 0 ^ 2 + A 1 1 ^ 2) := by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.pslMk_smul,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_im,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
      Complex.mul_im, add_zero, Complex.normSq_apply]
    have hdet := A.fin_two_mul_sub_mul_eq_one
    linear_combination (1 / (A 1 0 ^ 2 + A 1 1 ^ 2)) * hdet
  rw [busemannCocycle_infty, him, UpperHalfPlane.I_im, one_div_one_div]

end Papers.arxiv_2512_13519
