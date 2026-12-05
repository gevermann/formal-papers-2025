module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Foertsch, Alexander Lytchak,
   Elefterios Soultanis, "Hilbert space factor of metric spaces", arXiv:2503.00864,
   https://arxiv.org/abs/2503.00864. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00864.FactorSubsets
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Splitting Lines, Constant-Speed Projection, and Hilbert Space Lines

This module develops universe-polymorphic invariance lemmas for metric lines, splitting lines, and
factor subsets, the constant-speed splitting theory for lines in $\ell^2$ metric products, the
splitting-line projection dichotomy (the projection of a splitting line onto a factor subset is
either a singleton or a splitting line), and the splitting property for arbitrary lines in a
Hilbert space.

## Main declarations

- `Papers.arxiv_2503_00864.IsLine.of_isometryEquiv_univ`,
  `Papers.arxiv_2503_00864.isLine_image_isometryEquiv_iff_univ`,
  `Papers.arxiv_2503_00864.IsFactorSubset.of_exists_prod_univ`,
  `Papers.arxiv_2503_00864.IsFactorSubset.of_isometryEquiv_univ`,
  `Papers.arxiv_2503_00864.isFactorSubset_image_isometryEquiv_iff_univ`,
  `Papers.arxiv_2503_00864.IsSplittingLine.of_isometryEquiv_univ`,
  `Papers.arxiv_2503_00864.isSplittingLine_image_isometryEquiv_iff_univ`: universe-polymorphic
  invariance for lines, factor subsets, and splitting lines across arbitrary universes.
- `Papers.arxiv_2503_00864.IsConstSpeedLine`,
  `Papers.arxiv_2503_00864.cauchySchwarz_threePoint_eq`,
  `Papers.arxiv_2503_00864.isConstSpeedLine_fst_snd_of_withLpTwo`,
  `Papers.arxiv_2503_00864.eq_speed_of_bdd_dist`,
  `Papers.arxiv_2503_00864.dist_fst_eq_sub_of_isometry_withLpTwo`: constant-speed line
  splitting in $\ell^2$ metric products and translation invariance of projected distances along
  parallel lines in $\mathbb{R}^2$.
- `Papers.arxiv_2503_00864.IsFactorSubset.proj_isSplittingLine_or_singleton`: the projection
  $\pi_Y(\ell)$ of a splitting line $\ell$ onto a factor subset $Y \in \mathcal{F}_x$ is either
  $\{x\}$ or a splitting line in $Y$.
- `Papers.arxiv_2503_00864.isometry_real_to_inner_eq`,
  `Papers.arxiv_2503_00864.IsLine.isSplittingLine_of_hilbert`,
  `Papers.arxiv_2503_00864.exists_isSplittingLine_mem_pair_of_hilbert`: affine
  parametrization of isometric lines in inner product spaces and splitting of lines in Hilbert
  spaces.

## Source correspondence

In `Hilbert.tex`:
- Subsection 3.3, `\label{prop: mainprop}` (lines 263--312): `IsConstSpeedLine`,
  `cauchySchwarz_threePoint_eq`, `isConstSpeedLine_fst_snd_of_withLpTwo`,
  `eq_speed_of_bdd_dist`, `dist_fst_eq_sub_of_isometry_withLpTwo`,
  `IsFactorSubset.proj_isSplittingLine_or_singleton`.
- Section 5, line splitting in Hilbert spaces (line 375): `isometry_real_to_inner_eq`,
  `IsLine.isSplittingLine_of_hilbert`, `exists_isSplittingLine_mem_pair_of_hilbert`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2503_00864

/-! ### Private auxiliary metric product and real-line helpers -/

section Helpers

private lemma dist_sq_withLp_two {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (u v : WithLp 2 (α × β)) :
    dist u v ^ 2 = dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h1 : dist u v = (dist u.fst v.fst ^ (2 : ℝ) + dist u.snd v.snd ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    simpa using WithLp.prod_dist_eq_add hpos u v
  rw [h1]
  have hnn : 0 ≤ dist u.fst v.fst ^ (2 : ℝ) + dist u.snd v.snd ^ (2 : ℝ) := by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  norm_cast

private lemma eq_of_withLp_fst_snd {p : ENNReal} {α β : Type*} {u v : WithLp p (α × β)}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  apply (WithLp.equiv p (α × β)).injective
  exact Prod.ext h1 h2

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private def uliftIsometryEquiv.{u, v} (α : Type v) [PseudoEMetricSpace α] :
    α ≃ᵢ ULift.{u, v} α where
  toEquiv := Equiv.ulift.symm
  isometry_toFun _ _ := rfl

private noncomputable def withLpTwoSwap {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] :
    WithLp 2 (A × B) ≃ᵢ WithLp 2 (B × A) where
  toFun p := WithLp.toLp 2 (p.snd, p.fst)
  invFun q := WithLp.toLp 2 (q.snd, q.fst)
  left_inv _ := eq_of_withLp_fst_snd rfl rfl
  right_inv _ := eq_of_withLp_fst_snd rfl rfl
  isometry_toFun := Isometry.of_dist_eq fun p₁ p₂ ↦ by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_withLp_two, dist_sq_withLp_two]
    simp [add_comm]

private noncomputable def withLpTwoProdCongr {A A' B B' : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace A'] [PseudoMetricSpace B] [PseudoMetricSpace B']
    (e₁ : A ≃ᵢ A') (e₂ : B ≃ᵢ B') :
    WithLp 2 (A × B) ≃ᵢ WithLp 2 (A' × B') where
  toFun p := WithLp.toLp 2 (e₁ p.fst, e₂ p.snd)
  invFun q := WithLp.toLp 2 (e₁.symm q.fst, e₂.symm q.snd)
  left_inv p := eq_of_withLp_fst_snd (e₁.symm_apply_apply _) (e₂.symm_apply_apply _)
  right_inv q := eq_of_withLp_fst_snd (e₁.apply_symm_apply _) (e₂.apply_symm_apply _)
  isometry_toFun := Isometry.of_dist_eq fun p₁ p₂ ↦ by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_withLp_two, dist_sq_withLp_two]
    simp [e₁.dist_eq, e₂.dist_eq]

private lemma surjective_of_isometry_real {f : ℝ → ℝ} (hf : Isometry f) :
    Function.Surjective f := by
  have h1 : |f 1 - f 0| = 1 := by
    simpa [Real.dist_eq] using hf.dist_eq 1 0
  have hsq1 : (f 1 - f 0) ^ 2 = 1 := by
    rw [← sq_abs, h1, one_pow]
  have hform : ∀ t : ℝ, f t = f 0 + (f 1 - f 0) * t := by
    intro t
    have ht0 : (f t - f 0) ^ 2 = t ^ 2 := by
      have hd : |f t - f 0| = |t - 0| := by simpa [Real.dist_eq] using hf.dist_eq t 0
      rw [sub_zero] at hd
      rw [← sq_abs, ← sq_abs t, hd]
    have ht1 : (f t - f 1) ^ 2 = (t - 1) ^ 2 := by
      have hd : |f t - f 1| = |t - 1| := by simpa [Real.dist_eq] using hf.dist_eq t 1
      rw [← sq_abs, ← sq_abs (t - 1), hd]
    have hlin : (f t - f 0) * (f 1 - f 0) = t := by
      linarith [ht0, ht1, hsq1]
    calc
      f t = f 0 + ((f t - f 0) * (f 1 - f 0)) * (f 1 - f 0) := by
        linear_combination -(f t - f 0) * hsq1
      _ = f 0 + (f 1 - f 0) * t := by rw [hlin, mul_comm]
  rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
  · intro y
    refine ⟨y - f 0, ?_⟩
    rw [hform, hpos]
    ring
  · intro y
    refine ⟨f 0 - y, ?_⟩
    rw [hform, hneg]
    ring

end Helpers

/-! ### Universe-polymorphic invariance lemmas -/

section UniverseInvariance

universe u v w

/-- Transporting a line along an isometric equivalence across arbitrary universes. -/
theorem IsLine.of_isometryEquiv_univ {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {ℓ : Set X} (hℓ : IsLine ℓ) :
    IsLine (Φ '' ℓ) :=
  hℓ.image_isometryEquiv Φ

/-- Invariance of `IsLine` under an isometric equivalence across arbitrary universes. -/
theorem isLine_image_isometryEquiv_iff_univ {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {ℓ : Set X} :
    IsLine (Φ '' ℓ) ↔ IsLine ℓ :=
  isLine_image_isometryEquiv_iff Φ

/-- A fiber $\{z \in X \mid (I z)_2 = (I x)_2\}$ of an isometric product decomposition
$I : X \simeq_i Y \times_{\ell^2} Y'$ with factors in arbitrary universes is a factor subset of
$X$ at $x$. -/
theorem IsFactorSubset.of_exists_prod_univ {X : Type u} {Y : Type v} {Y' : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Y']
    (I : X ≃ᵢ WithLp 2 (Y × Y')) (x : X) :
    IsFactorSubset x {z : X | (I z).snd = (I x).snd} := by
  let A : Set X := {z : X | (I z).snd = (I x).snd}
  let B : Set X := {z : X | (I z).fst = (I x).fst}
  let eA : Y ≃ᵢ ↥A :=
    { toFun := fun y ↦ ⟨I.symm (WithLp.toLp 2 (y, (I x).snd)), by simp [A]⟩
      invFun := fun a ↦ (I a.1).fst
      left_inv := fun y ↦ by simp
      right_inv := fun a ↦ by
        apply Subtype.ext
        have ha : (I a.1).snd = (I x).snd := a.2
        have hlp : WithLp.toLp 2 ((I a.1).fst, (I x).snd) = I a.1 :=
          eq_of_withLp_fst_snd rfl ha.symm
        simp [hlp]
      isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦ by
        change dist (I.symm (WithLp.toLp 2 (y₁, (I x).snd)))
            (I.symm (WithLp.toLp 2 (y₂, (I x).snd))) = dist y₁ y₂
        rw [I.symm.dist_eq]
        have hsq := dist_sq_withLp_two
          (WithLp.toLp 2 (y₁, (I x).snd)) (WithLp.toLp 2 (y₂, (I x).snd))
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at hsq
        exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq }
  let eB : Y' ≃ᵢ ↥B :=
    { toFun := fun y' ↦ ⟨I.symm (WithLp.toLp 2 ((I x).fst, y')), by simp [B]⟩
      invFun := fun b ↦ (I b.1).snd
      left_inv := fun y' ↦ by simp
      right_inv := fun b ↦ by
        apply Subtype.ext
        have hb : (I b.1).fst = (I x).fst := b.2
        have hlp : WithLp.toLp 2 ((I x).fst, (I b.1).snd) = I b.1 :=
          eq_of_withLp_fst_snd hb.symm rfl
        simp [hlp]
      isometry_toFun := Isometry.of_dist_eq fun y₁' y₂' ↦ by
        change dist (I.symm (WithLp.toLp 2 ((I x).fst, y₁')))
            (I.symm (WithLp.toLp 2 ((I x).fst, y₂'))) = dist y₁' y₂'
        rw [I.symm.dist_eq]
        have hsq := dist_sq_withLp_two
          (WithLp.toLp 2 ((I x).fst, y₁')) (WithLp.toLp 2 ((I x).fst, y₂'))
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add] at hsq
        exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq }
  let J : X ≃ᵢ WithLp 2 (↥A × ↥B) := I.trans (withLpTwoProdCongr eA eB)
  rw [isFactorSubset_iff]
  refine ⟨rfl, ↥A, ↥B, inferInstance, inferInstance, J, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, J, IsometryEquiv.trans_apply]
  change (I z).snd = (I x).snd ↔ eB (I z).snd = eB (I x).snd
  exact eB.injective.eq_iff.symm

/-- Transporting a factor subset across an isometric equivalence across arbitrary universes. -/
theorem IsFactorSubset.of_isometryEquiv_univ {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {x : X} {A : Set X}
    (hA : IsFactorSubset x A) : IsFactorSubset (Φ x) (Φ '' A) := by
  rw [isFactorSubset_iff] at hA
  obtain ⟨_, Y, Y', _, _, I, rfl⟩ := hA
  have hprod := IsFactorSubset.of_exists_prod_univ (Φ.symm.trans I) (Φ x)
  have himg : Φ '' {z : X | (I z).snd = (I x).snd} =
      {z' : X' | ((Φ.symm.trans I) z').snd = ((Φ.symm.trans I) (Φ x)).snd} := by
    ext z'
    simp only [Set.mem_image, Set.mem_ofPred_eq, IsometryEquiv.trans_apply,
      IsometryEquiv.symm_apply_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hz'
      exact ⟨Φ.symm z', hz', Φ.apply_symm_apply z'⟩
  rwa [himg]

/-- Invariance of `IsFactorSubset` under an isometric equivalence across arbitrary universes. -/
theorem isFactorSubset_image_isometryEquiv_iff_univ {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {x : X} {A : Set X} :
    IsFactorSubset (Φ x) (Φ '' A) ↔ IsFactorSubset x A := by
  constructor
  · intro h
    have h' := h.of_isometryEquiv_univ Φ.symm
    simpa [← Set.image_comp, IsometryEquiv.symm_comp_self] using h'
  · exact fun h ↦ h.of_isometryEquiv_univ Φ

/-- Transporting a splitting line across an isometric equivalence across arbitrary universes. -/
theorem IsSplittingLine.of_isometryEquiv_univ {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {ℓ : Set X}
    (hℓ : IsSplittingLine ℓ) : IsSplittingLine (Φ '' ℓ) := by
  obtain ⟨x, hx⟩ := hℓ.isLine.nonempty
  obtain ⟨hline, hfac⟩ := (isSplittingLine_iff_isLine_and_isFactorSubset hx).mp hℓ
  have hx' : Φ x ∈ Φ '' ℓ := ⟨x, hx, rfl⟩
  exact (isSplittingLine_iff_isLine_and_isFactorSubset hx').mpr
    ⟨hline.image_isometryEquiv Φ, hfac.of_isometryEquiv_univ Φ⟩

/-- Invariance of `IsSplittingLine` under an isometric equivalence across arbitrary universes. -/
theorem isSplittingLine_image_isometryEquiv_iff_univ {X : Type u} {X' : Type v}
    [MetricSpace X] [MetricSpace X'] (Φ : X ≃ᵢ X') {ℓ : Set X} :
    IsSplittingLine (Φ '' ℓ) ↔ IsSplittingLine ℓ := by
  constructor
  · intro h
    have h' := h.of_isometryEquiv_univ Φ.symm
    rwa [← Set.image_comp, IsometryEquiv.symm_comp_self, Set.image_id] at h'
  · exact fun h ↦ h.of_isometryEquiv_univ Φ

end UniverseInvariance

/-! ### Constant-speed splitting of lines in $\ell^2$ products -/

section ConstSpeedLines

/-- A curve $\gamma : \mathbb{R} \to X$ is a constant-speed line with speed $c \ge 0$ if
$d(\gamma(s), \gamma(t)) = c |s - t|$ for all $s, t \in \mathbb{R}$. -/
def IsConstSpeedLine {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ s t : ℝ, dist (γ s) (γ t) = c * |s - t|

/-- Definitional unfolding of `IsConstSpeedLine`. -/
theorem isConstSpeedLine_def {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (c : ℝ) :
    IsConstSpeedLine γ c = (0 ≤ c ∧ ∀ s t : ℝ, dist (γ s) (γ t) = c * |s - t|) := (rfl)

/-- Logical characterization of `IsConstSpeedLine`. -/
@[grind =] theorem isConstSpeedLine_iff {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {c : ℝ} :
    IsConstSpeedLine γ c ↔ 0 ≤ c ∧ ∀ s t : ℝ, dist (γ s) (γ t) = c * |s - t| := Iff.rfl

/-- Nonnegativity of the speed parameter of a constant-speed line. -/
theorem IsConstSpeedLine.nonneg {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {c : ℝ} (hγ : IsConstSpeedLine γ c) : 0 ≤ c := hγ.1

/-- Distance formula along a constant-speed line. -/
theorem IsConstSpeedLine.dist_eq {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {c : ℝ} (hγ : IsConstSpeedLine γ c) (s t : ℝ) :
    dist (γ s) (γ t) = c * |s - t| := hγ.2 s t

/-- Composing a constant-speed line with an isometry preserves the speed. -/
theorem IsConstSpeedLine.comp_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γ : ℝ → X} {c : ℝ} (hγ : IsConstSpeedLine γ c) {f : X → Y} (hf : Isometry f) :
    IsConstSpeedLine (f ∘ γ) c :=
  ⟨hγ.1, fun s t ↦ by rw [Function.comp_apply, Function.comp_apply, hf.dist_eq, hγ.2 s t]⟩

/-- Three-point Cauchy--Schwarz equality criterion: if non-negative reals satisfy
$a_1^2 + b_1^2 = d_1^2$, $a_2^2 + b_2^2 = d_2^2$, $A^2 + B^2 = (d_1 + d_2)^2$,
$A \le a_1 + a_2$, and $B \le b_1 + b_2$, then equality holds in both triangle bounds and the
components are proportional ($a_1 d_2 = a_2 d_1$ and $b_1 d_2 = b_2 d_1$). -/
theorem cauchySchwarz_threePoint_eq {d₁ d₂ a₁ a₂ b₁ b₂ A B : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (h1 : a₁ ^ 2 + b₁ ^ 2 = d₁ ^ 2) (h2 : a₂ ^ 2 + b₂ ^ 2 = d₂ ^ 2)
    (hAB : A ^ 2 + B ^ 2 = (d₁ + d₂) ^ 2)
    (hA : A ≤ a₁ + a₂) (hB : B ≤ b₁ + b₂) :
    A = a₁ + a₂ ∧ B = b₁ + b₂ ∧ a₁ * d₂ = a₂ * d₁ ∧ b₁ * d₂ = b₂ * d₁ := by
  have hcs_sq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (d₁ * d₂) ^ 2 := by
    have hid : (a₁ * b₂ - a₂ * b₁) ^ 2 + (a₁ * a₂ + b₁ * b₂) ^ 2 = (d₁ * d₂) ^ 2 := by
      linear_combination (a₁ ^ 2 + b₁ ^ 2) * h2 + d₂ ^ 2 * h1
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ d₁ * d₂ :=
    le_of_sq_le_sq_of_nonneg (mul_nonneg hd₁ hd₂) hcs_sq
  have hAsq : A ^ 2 ≤ (a₁ + a₂) ^ 2 := pow_le_pow_left₀ hA0 hA 2
  have hBsq : B ^ 2 ≤ (b₁ + b₂) ^ 2 := pow_le_pow_left₀ hB0 hB 2
  have hsum : (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 ≤ (d₁ + d₂) ^ 2 := by
    nlinarith [h1, h2, hcs]
  have hAsq_eq : A ^ 2 = (a₁ + a₂) ^ 2 := by linarith [hAB, hAsq, hBsq, hsum]
  have hBsq_eq : B ^ 2 = (b₁ + b₂) ^ 2 := by linarith [hAB, hAsq, hBsq, hsum]
  have hAeq : A = a₁ + a₂ := (sq_eq_sq₀ hA0 (add_nonneg ha₁ ha₂)).mp hAsq_eq
  have hBeq : B = b₁ + b₂ := (sq_eq_sq₀ hB0 (add_nonneg hb₁ hb₂)).mp hBsq_eq
  have hcs_eq : a₁ * a₂ + b₁ * b₂ = d₁ * d₂ := by
    linarith [h1, h2, hAB, hAsq_eq, hBsq_eq]
  have hdet_sq : (a₁ * b₂ - a₂ * b₁) ^ 2 = 0 := by
    linear_combination (a₁ ^ 2 + b₁ ^ 2) * h2 + d₂ ^ 2 * h1 -
      (a₁ * a₂ + b₁ * b₂ + d₁ * d₂) * hcs_eq
  have hdet : a₁ * b₂ - a₂ * b₁ = 0 := sq_eq_zero_iff.mp hdet_sq
  have had_sq : (a₁ * d₂ - a₂ * d₁) ^ 2 = 0 := by
    linear_combination -a₁ ^ 2 * h2 - a₂ ^ 2 * h1 +
      2 * a₁ * a₂ * hcs_eq + (a₁ * b₂ - a₂ * b₁) * hdet
  have hbd_sq : (b₁ * d₂ - b₂ * d₁) ^ 2 = 0 := by
    linear_combination -b₁ ^ 2 * h2 - b₂ ^ 2 * h1 +
      2 * b₁ * b₂ * hcs_eq + (a₁ * b₂ - a₂ * b₁) * hdet
  exact ⟨hAeq, hBeq, sub_eq_zero.mp (sq_eq_zero_iff.mp had_sq),
    sub_eq_zero.mp (sq_eq_zero_iff.mp hbd_sq)⟩

private lemma isConstSpeedLine_of_ratio {D : Type*} [PseudoMetricSpace D]
    (f : ℝ → D)
    (hratio : ∀ u v w : ℝ, u ≤ v → v ≤ w →
      dist (f u) (f v) * (w - u) = dist (f u) (f w) * (v - u) ∧
      dist (f v) (f w) * (w - u) = dist (f u) (f w) * (w - v)) :
    IsConstSpeedLine f (dist (f 0) (f 1)) := by
  refine ⟨dist_nonneg, fun s t ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  by_cases heq : s = t
  · subst heq; simp
  let M := min s 0
  let N := max t 1
  have hM0 : M ≤ 0 := min_le_right s 0
  have hMs : M ≤ s := min_le_left s 0
  have h1N : 1 ≤ N := le_max_right t 1
  have htN : t ≤ N := le_max_left t 1
  have h1M_pos : 0 < 1 - M := by linarith
  have hNM_pos : 0 < N - M := by linarith
  have htM_pos : 0 < t - M := by
    have hlt : s < t := lt_of_le_of_ne hst heq
    linarith
  have hM01 := (hratio M 0 1 hM0 zero_le_one).2
  have hM1N := (hratio M 1 N (hM0.trans zero_le_one) h1N).1
  have hMN_eq : dist (f M) (f N) = dist (f 0) (f 1) * (N - M) := by
    rw [sub_zero, mul_one] at hM01
    have hmul : dist (f M) (f N) * (1 - M) = dist (f 0) (f 1) * (N - M) * (1 - M) := by
      calc
        dist (f M) (f N) * (1 - M) = dist (f M) (f 1) * (N - M) := hM1N.symm
        _ = (dist (f 0) (f 1) * (1 - M)) * (N - M) := by rw [hM01]
        _ = dist (f 0) (f 1) * (N - M) * (1 - M) := by ring
    exact mul_right_cancel₀ h1M_pos.ne' hmul
  have hMtN := (hratio M t N (hMs.trans hst) htN).1
  have hMt_eq : dist (f M) (f t) = dist (f 0) (f 1) * (t - M) := by
    have hmul : dist (f M) (f t) * (N - M) = dist (f 0) (f 1) * (t - M) * (N - M) := by
      calc
        dist (f M) (f t) * (N - M) = dist (f M) (f N) * (t - M) := hMtN
        _ = (dist (f 0) (f 1) * (N - M)) * (t - M) := by rw [hMN_eq]
        _ = dist (f 0) (f 1) * (t - M) * (N - M) := by ring
    exact mul_right_cancel₀ hNM_pos.ne' hmul
  have hMst := (hratio M s t hMs hst).2
  have hmul : dist (f s) (f t) * (t - M) = dist (f 0) (f 1) * (t - s) * (t - M) := by
    calc
      dist (f s) (f t) * (t - M) = dist (f M) (f t) * (t - s) := hMst
      _ = (dist (f 0) (f 1) * (t - M)) * (t - s) := by rw [hMt_eq]
      _ = dist (f 0) (f 1) * (t - s) * (t - M) := by ring
  exact mul_right_cancel₀ htM_pos.ne' hmul

/-- Constant-speed splitting of a line in an $\ell^2$ product: if $\gamma : \mathbb{R} \to
A \times_{\ell^2} B$ is a constant-speed line with speed $c$, then its two coordinate projections
are constant-speed lines with speeds $\alpha, \beta \ge 0$ satisfying $\alpha^2 + \beta^2 = c^2$. -/
theorem isConstSpeedLine_fst_snd_of_withLpTwo {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    {γ : ℝ → WithLp 2 (A × B)} {c : ℝ} (hγ : IsConstSpeedLine γ c) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α ^ 2 + β ^ 2 = c ^ 2 ∧
      IsConstSpeedLine (fun t ↦ (γ t).fst) α ∧
      IsConstSpeedLine (fun t ↦ (γ t).snd) β := by
  rcases eq_or_lt_of_le hγ.1 with rfl | hc
  · refine ⟨0, 0, le_rfl, le_rfl, by ring, ⟨le_rfl, fun s t ↦ ?_⟩, ⟨le_rfl, fun s t ↦ ?_⟩⟩
    · have hle : dist (γ s).fst (γ t).fst ≤ dist (γ s) (γ t) := WithLp.dist_fst_le (γ s) (γ t)
      have h0 : dist (γ s) (γ t) = 0 := by simpa using hγ.2 s t
      linarith [dist_nonneg (x := (γ s).fst) (y := (γ t).fst)]
    · have hle : dist (γ s).snd (γ t).snd ≤ dist (γ s) (γ t) := WithLp.dist_snd_le (γ s) (γ t)
      have h0 : dist (γ s) (γ t) = 0 := by simpa using hγ.2 s t
      linarith [dist_nonneg (x := (γ s).snd) (y := (γ t).snd)]
  · let α := dist (γ 0).fst (γ 1).fst
    let β := dist (γ 0).snd (γ 1).snd
    have hαβ : α ^ 2 + β ^ 2 = c ^ 2 := by
      have hsq := dist_sq_withLp_two (γ 0) (γ 1)
      have hd : dist (γ 0) (γ 1) = c := by simpa using hγ.2 0 1
      rw [hd] at hsq
      exact hsq.symm
    have htriple : ∀ u v w : ℝ, u ≤ v → v ≤ w →
        (dist (γ u).fst (γ v).fst * (w - u) = dist (γ u).fst (γ w).fst * (v - u) ∧
          dist (γ v).fst (γ w).fst * (w - u) = dist (γ u).fst (γ w).fst * (w - v)) ∧
        (dist (γ u).snd (γ v).snd * (w - u) = dist (γ u).snd (γ w).snd * (v - u) ∧
          dist (γ v).snd (γ w).snd * (w - u) = dist (γ u).snd (γ w).snd * (w - v)) := by
      intro u v w huv hvw
      have h1 : dist (γ u).fst (γ v).fst ^ 2 + dist (γ u).snd (γ v).snd ^ 2 =
          (c * (v - u)) ^ 2 := by
        rw [← dist_sq_withLp_two, hγ.2 u v, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      have h2 : dist (γ v).fst (γ w).fst ^ 2 + dist (γ v).snd (γ w).snd ^ 2 =
          (c * (w - v)) ^ 2 := by
        rw [← dist_sq_withLp_two, hγ.2 v w, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvw)]
      have hAB : dist (γ u).fst (γ w).fst ^ 2 + dist (γ u).snd (γ w).snd ^ 2 =
          (c * (v - u) + c * (w - v)) ^ 2 := by
        have hsum : c * (v - u) + c * (w - v) = c * (w - u) := by ring
        rw [hsum, ← dist_sq_withLp_two, hγ.2 u w, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (huv.trans hvw))]
      obtain ⟨hAeq, hBeq, hfst, hsnd⟩ := cauchySchwarz_threePoint_eq
        (mul_nonneg hc.le (sub_nonneg.mpr huv)) (mul_nonneg hc.le (sub_nonneg.mpr hvw))
        dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg dist_nonneg
        h1 h2 hAB (dist_triangle _ _ _) (dist_triangle _ _ _)
      have hfst_rat : dist (γ u).fst (γ v).fst * (w - v) =
          dist (γ v).fst (γ w).fst * (v - u) := by
        apply mul_left_cancel₀ hc.ne'
        linarith [hfst]
      have hsnd_rat : dist (γ u).snd (γ v).snd * (w - v) =
          dist (γ v).snd (γ w).snd * (v - u) := by
        apply mul_left_cancel₀ hc.ne'
        linarith [hsnd]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · calc
          dist (γ u).fst (γ v).fst * (w - u) =
              dist (γ u).fst (γ v).fst * (w - v) + dist (γ u).fst (γ v).fst * (v - u) := by ring
          _ = dist (γ v).fst (γ w).fst * (v - u) + dist (γ u).fst (γ v).fst * (v - u) := by
              rw [hfst_rat]
          _ = dist (γ u).fst (γ w).fst * (v - u) := by rw [hAeq]; ring
      · calc
          dist (γ v).fst (γ w).fst * (w - u) =
              dist (γ v).fst (γ w).fst * (v - u) + dist (γ v).fst (γ w).fst * (w - v) := by ring
          _ = dist (γ u).fst (γ v).fst * (w - v) + dist (γ v).fst (γ w).fst * (w - v) := by
              rw [hfst_rat]
          _ = dist (γ u).fst (γ w).fst * (w - v) := by rw [hAeq]; ring
      · calc
          dist (γ u).snd (γ v).snd * (w - u) =
              dist (γ u).snd (γ v).snd * (w - v) + dist (γ u).snd (γ v).snd * (v - u) := by ring
          _ = dist (γ v).snd (γ w).snd * (v - u) + dist (γ u).snd (γ v).snd * (v - u) := by
              rw [hsnd_rat]
          _ = dist (γ u).snd (γ w).snd * (v - u) := by rw [hBeq]; ring
      · calc
          dist (γ v).snd (γ w).snd * (w - u) =
              dist (γ v).snd (γ w).snd * (v - u) + dist (γ v).snd (γ w).snd * (w - v) := by ring
          _ = dist (γ u).snd (γ v).snd * (w - v) + dist (γ v).snd (γ w).snd * (w - v) := by
              rw [hsnd_rat]
          _ = dist (γ u).snd (γ w).snd * (w - v) := by rw [hBeq]; ring
    exact ⟨α, β, dist_nonneg, dist_nonneg, hαβ,
      isConstSpeedLine_of_ratio (fun t ↦ (γ t).fst) (fun u v w huv hvw ↦ (htriple u v w huv hvw).1),
      isConstSpeedLine_of_ratio (fun t ↦ (γ t).snd) (fun u v w huv hvw ↦ (htriple u v w huv hvw).2)⟩

private lemma le_of_constSpeedLine_bdd_dist {X : Type*} [PseudoMetricSpace X]
    {f₁ f₂ : ℝ → X} {α₁ α₂ : ℝ}
    (hf₁ : IsConstSpeedLine f₁ α₁) (hf₂ : IsConstSpeedLine f₂ α₂)
    {C : ℝ} (hC : ∀ t : ℝ, dist (f₁ t) (f₂ t) ≤ C) : α₁ ≤ α₂ := by
  by_contra hlt
  have hdiff : 0 < α₁ - α₂ := by linarith
  have hC0 : 0 ≤ C := le_trans dist_nonneg (hC 0)
  let t : ℝ := (2 * C + 1) / (α₁ - α₂)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff.le
  have h1 : dist (f₁ 0) (f₁ t) = α₁ * t := by
    rw [hf₁.2 0 t, zero_sub, abs_neg, abs_of_nonneg ht0]
  have h2 : dist (f₂ 0) (f₂ t) = α₂ * t := by
    rw [hf₂.2 0 t, zero_sub, abs_neg, abs_of_nonneg ht0]
  have htri : dist (f₁ 0) (f₁ t) ≤ dist (f₁ 0) (f₂ 0) + dist (f₂ 0) (f₂ t) + dist (f₂ t) (f₁ t) :=
    (dist_triangle4 (f₁ 0) (f₂ 0) (f₂ t) (f₁ t))
  have hmul : (α₁ - α₂) * t = 2 * C + 1 := by
    dsimp [t]
    field_simp [hdiff.ne']
  have hc0 := hC 0
  have hct := hC t
  rw [dist_comm (f₂ t) (f₁ t)] at htri
  linarith

/-- Two constant-speed lines at bounded pointwise distance must have the same speed. -/
theorem eq_speed_of_bdd_dist {X : Type*} [PseudoMetricSpace X]
    {f₁ f₂ : ℝ → X} {α₁ α₂ : ℝ}
    (hf₁ : IsConstSpeedLine f₁ α₁) (hf₂ : IsConstSpeedLine f₂ α₂)
    (hbdd : ∃ C : ℝ, ∀ t : ℝ, dist (f₁ t) (f₂ t) ≤ C) :
    α₁ = α₂ := by
  obtain ⟨C, hC⟩ := hbdd
  have hC' : ∀ t : ℝ, dist (f₂ t) (f₁ t) ≤ C := fun t ↦ by rw [dist_comm]; exact hC t
  exact le_antisymm (le_of_constSpeedLine_bdd_dist hf₁ hf₂ hC)
    (le_of_constSpeedLine_bdd_dist hf₂ hf₁ hC')

/-- For any isometric embedding $F : \mathbb{R}^2 \to Y \times_{\ell^2} Y'$, the first-coordinate
distance between $F(w_1)$ and $F(w_2)$ depends only on the difference $w_2 - w_1$. -/
theorem dist_fst_eq_sub_of_isometry_withLpTwo {Y Y' : Type*}
    [PseudoMetricSpace Y] [PseudoMetricSpace Y']
    {F : WithLp 2 (ℝ × ℝ) → WithLp 2 (Y × Y')} (hF : Isometry F)
    (w₁ w₂ : WithLp 2 (ℝ × ℝ)) :
    dist (F w₁).fst (F w₂).fst = dist (F 0).fst (F (w₂ - w₁)).fst := by
  set Δ := w₂ - w₁
  by_cases hΔ : Δ = 0
  · have hw : w₂ = w₁ := sub_eq_zero.mp hΔ
    subst hw
    simp [Δ]
  have hnorm : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
  let γ₁ : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ (t / ‖Δ‖) • Δ
  let γ₂ : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ w₁ + (t / ‖Δ‖) • Δ
  have hγ₁ : IsConstSpeedLine γ₁ 1 := by
    refine ⟨zero_le_one, fun s t ↦ ?_⟩
    rw [dist_eq_norm, one_mul]
    change ‖(s / ‖Δ‖) • Δ - (t / ‖Δ‖) • Δ‖ = |s - t|
    rw [← sub_smul, ← sub_div, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hnorm, div_mul_cancel₀ _ hnorm.ne']
  have hγ₂ : IsConstSpeedLine γ₂ 1 := by
    refine ⟨zero_le_one, fun s t ↦ ?_⟩
    rw [dist_eq_norm, one_mul]
    change ‖(w₁ + (s / ‖Δ‖) • Δ) - (w₁ + (t / ‖Δ‖) • Δ)‖ = |s - t|
    rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_div, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hnorm, div_mul_cancel₀ _ hnorm.ne']
  obtain ⟨α₁, _, _, _, _, hFγ₁, _⟩ :=
    isConstSpeedLine_fst_snd_of_withLpTwo (hγ₁.comp_isometry hF)
  obtain ⟨α₂, _, _, _, _, hFγ₂, _⟩ :=
    isConstSpeedLine_fst_snd_of_withLpTwo (hγ₂.comp_isometry hF)
  have hbdd : ∃ C : ℝ, ∀ t : ℝ, dist (F (γ₁ t)).fst (F (γ₂ t)).fst ≤ C := by
    refine ⟨‖w₁‖, fun t ↦ ?_⟩
    refine (WithLp.dist_fst_le (F (γ₁ t)) (F (γ₂ t))).trans ?_
    rw [hF.dist_eq, dist_eq_norm]
    have hsub : γ₁ t - γ₂ t = -w₁ := by
      change (t / ‖Δ‖) • Δ - (w₁ + (t / ‖Δ‖) • Δ) = -w₁
      abel
    rw [hsub, norm_neg]
  have hα : α₁ = α₂ := eq_speed_of_bdd_dist hFγ₁ hFγ₂ hbdd
  have hγ₁0 : γ₁ 0 = 0 := by simp [γ₁]
  have hγ₁n : γ₁ ‖Δ‖ = w₂ - w₁ := by
    change (‖Δ‖ / ‖Δ‖) • Δ = Δ
    rw [div_self hnorm.ne', one_smul]
  have hγ₂0 : γ₂ 0 = w₁ := by simp [γ₂]
  have hγ₂n : γ₂ ‖Δ‖ = w₂ := by
    change w₁ + (‖Δ‖ / ‖Δ‖) • Δ = w₂
    rw [div_self hnorm.ne', one_smul]
    dsimp [Δ]
    abel
  have hd₁ := hFγ₁.2 0 ‖Δ‖
  have hd₂ := hFγ₂.2 0 ‖Δ‖
  change dist (F (γ₁ 0)).fst (F (γ₁ ‖Δ‖)).fst = α₁ * |0 - ‖Δ‖| at hd₁
  change dist (F (γ₂ 0)).fst (F (γ₂ ‖Δ‖)).fst = α₂ * |0 - ‖Δ‖| at hd₂
  rw [hγ₁0, hγ₁n] at hd₁
  rw [hγ₂0, hγ₂n] at hd₂
  rw [hd₂, ← hα, ← hd₁]

end ConstSpeedLines

/-! ### Projection of a splitting line onto a factor subset -/

section MainProposition

universe u

private noncomputable def zBarLine {X Z : Type u} [MetricSpace X] [MetricSpace Z]
    (J : X ≃ᵢ WithLp 2 (Z × ULift.{u} ℝ)) (r : X) (t : ℝ) : X :=
  J.symm (WithLp.toLp 2 ((J r).fst, ⟨t⟩))

private lemma range_zBarLine_eq {X Z : Type u} [MetricSpace X] [MetricSpace Z]
    (J : X ≃ᵢ WithLp 2 (Z × ULift.{u} ℝ)) (r : X) :
    Set.range (zBarLine J r) = zBarFiber J r := by
  ext z
  simp only [Set.mem_range, mem_zBarFiber_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp [zBarLine]
  · intro hz
    refine ⟨(J z).snd.down, ?_⟩
    apply J.injective
    rw [zBarLine, J.apply_symm_apply]
    exact eq_of_withLp_fst_snd hz.symm rfl

private lemma zBarLine_self {X Z : Type u} [MetricSpace X] [MetricSpace Z]
    (J : X ≃ᵢ WithLp 2 (Z × ULift.{u} ℝ)) (r : X) :
    zBarLine J r (J r).snd.down = r := by
  apply J.injective
  rw [zBarLine, J.apply_symm_apply]
  exact eq_of_withLp_fst_snd rfl rfl

private lemma projZBarFiber_eq_of_mem {X Z : Type u} [MetricSpace X] [MetricSpace Z]
    {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (J : X ≃ᵢ WithLp 2 (Z × ULift.{u} ℝ)) {α : ℝ}
    (hspeed : ∀ p : X, IsConstSpeedLine (fun t : ℝ ↦ factorProj Y (zBarLine J p t)) α)
    {p q : X} (hp : p ∈ Y) (hq : q ∈ Y) (hqG : q ∈ projZBarFiber J Y p) :
    projZBarFiber J Y q = projZBarFiber J Y p := by
  have hJproj : IsConstSpeedLine (fun t : ℝ ↦ J (factorProj Y (zBarLine J p t))) α :=
    (hspeed p).comp_isometry J.isometry
  obtain ⟨lam, _, hlam0, _, _, hlam_line, _⟩ := isConstSpeedLine_fst_snd_of_withLpTwo hJproj
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hfst_const : ∀ t : ℝ, (J (factorProj Y (zBarLine J p t))).fst = (J p).fst := by
      intro t
      have hd : dist (J (factorProj Y (zBarLine J p t))).fst
          (J (factorProj Y (zBarLine J p (J p).snd.down))).fst = 0 := by
        simpa using hlam_line.2 t (J p).snd.down
      rw [zBarLine_self J p, hY.factorProj_self hp] at hd
      exact dist_eq_zero.mp hd
    obtain ⟨z, hz, rfl⟩ := mem_projZBarFiber_iff.mp hqG
    have hz' : z ∈ Set.range (zBarLine J p) := by rwa [range_zBarLine_eq J p]
    obtain ⟨tq, rfl⟩ := hz'
    have hq_fst : (J (factorProj Y (zBarLine J p tq))).fst = (J p).fst := hfst_const tq
    have hzbar : zBarFiber J (factorProj Y (zBarLine J p tq)) = zBarFiber J p := by
      ext r
      simp [mem_zBarFiber_iff, hq_fst]
    rw [projZBarFiber_def, projZBarFiber_def, hzbar]
  · let tp : ℝ := (J p).snd.down
    obtain ⟨z, hz, hzq⟩ := mem_projZBarFiber_iff.mp hqG
    have hz' : z ∈ Set.range (zBarLine J p) := by rwa [range_zBarLine_eq J p]
    obtain ⟨tq, rfl⟩ := hz'
    let Φ : WithLp 2 (ℝ × ℝ) → X := fun w ↦
      J.symm (WithLp.toLp 2 ((J (factorProj Y (zBarLine J p (w.fst / lam)))).fst, ⟨w.snd⟩))
    have hΦ_iso : Isometry Φ := Isometry.of_dist_eq fun u v ↦ by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [← J.dist_eq (Φ u) (Φ v), dist_sq_withLp_two, dist_sq_withLp_two]
      simp only [Φ, J.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      have hfst : dist (J (factorProj Y (zBarLine J p (u.fst / lam)))).fst
          (J (factorProj Y (zBarLine J p (v.fst / lam)))).fst = |u.fst - v.fst| := by
        rw [hlam_line.2 (u.fst / lam) (v.fst / lam), ← sub_div, abs_div,
          abs_of_pos hlam_pos, mul_div_cancel₀ _ hlam_pos.ne']
      have hsnd : dist (⟨u.snd⟩ : ULift.{u} ℝ) ⟨v.snd⟩ = dist u.snd v.snd := rfl
      rw [hfst, hsnd, Real.dist_eq, Real.dist_eq]
    let F : WithLp 2 (ℝ × ℝ) → WithLp 2 (↥Y × ↥(cofactor x Y)) :=
      hY.factorSplittingEquiv ∘ Φ
    have hF_iso : Isometry F := hY.factorSplittingEquiv.isometry.comp hΦ_iso
    let w₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (lam * tp, tq)
    let w₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (lam * tq, (J q).snd.down)
    have hΦw₁ : Φ w₁ = zBarLine J p tq := by
      apply J.injective
      have hw₁_fst : w₁.fst / lam = tp := by
        simp [w₁, hlam_pos.ne']
      simp only [Φ, hw₁_fst, J.apply_symm_apply]
      change WithLp.toLp 2 ((J (factorProj Y (zBarLine J p tp))).fst, ⟨w₁.snd⟩) =
        J (zBarLine J p tq)
      rw [zBarLine_self J p, hY.factorProj_self hp]
      simp [zBarLine, w₁]
    have hΦw₂ : Φ w₂ = q := by
      apply J.injective
      have hw₂_fst : w₂.fst / lam = tq := by
        simp [w₂, hlam_pos.ne']
      simp only [Φ, hw₂_fst, J.apply_symm_apply, hzq]
      exact eq_of_withLp_fst_snd rfl rfl
    have hF_eq : (F w₁).fst = (F w₂).fst := by
      apply Subtype.ext
      change ((hY.factorSplittingEquiv (Φ w₁)).fst : X) =
        ((hY.factorSplittingEquiv (Φ w₂)).fst : X)
      rw [hY.coe_factorSplittingEquiv_fst, hY.coe_factorSplittingEquiv_fst,
        hΦw₁, hΦw₂, hzq, hY.factorProj_self hq]
    have hF_zero : dist (F 0).fst (F (w₂ - w₁)).fst = 0 := by
      rw [← dist_fst_eq_sub_of_isometry_withLpTwo hF_iso w₁ w₂, hF_eq, dist_self]
    have hproj_shift : ∀ w : WithLp 2 (ℝ × ℝ),
        factorProj Y (Φ (w + (w₂ - w₁))) = factorProj Y (Φ w) := by
      intro w
      have hdist : dist (F w).fst (F (w + (w₂ - w₁))).fst = 0 := by
        rw [dist_fst_eq_sub_of_isometry_withLpTwo hF_iso w (w + (w₂ - w₁))]
        have hadd : w + (w₂ - w₁) - w = w₂ - w₁ := by abel
        rw [hadd, hF_zero]
      have hcoe := congrArg Subtype.val (dist_eq_zero.mp hdist).symm
      change ((hY.factorSplittingEquiv (Φ (w + (w₂ - w₁)))).fst : X) =
        ((hY.factorSplittingEquiv (Φ w)).fst : X) at hcoe
      rwa [hY.coe_factorSplittingEquiv_fst, hY.coe_factorSplittingEquiv_fst] at hcoe
    have hrange_eq : ∀ s : ℝ,
        factorProj Y (zBarLine J q (s + (J q).snd.down - tq)) =
          factorProj Y (zBarLine J p s) := by
      intro s
      let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (lam * tp, s)
      have hΦw : Φ w = zBarLine J p s := by
        apply J.injective
        have hw_fst : w.fst / lam = tp := by simp [w, hlam_pos.ne']
        simp only [Φ, hw_fst, J.apply_symm_apply]
        rw [zBarLine_self J p, hY.factorProj_self hp]
        simp [zBarLine, w]
      have hΦw_shift : Φ (w + (w₂ - w₁)) = zBarLine J q (s + (J q).snd.down - tq) := by
        apply J.injective
        have hw_fst : (w + (w₂ - w₁)).fst / lam = tq := by
          simp only [WithLp.add_fst, WithLp.sub_fst, w, w₁, w₂, WithLp.toLp_fst]
          field_simp [hlam_pos.ne']
          ring
        have hw_snd : (w + (w₂ - w₁)).snd = s + (J q).snd.down - tq := by
          simp only [WithLp.add_snd, WithLp.sub_snd, w, w₁, w₂, WithLp.toLp_snd]
          ring
        simp only [Φ, hw_fst, hw_snd, hzq, J.apply_symm_apply]
        rw [zBarLine, J.apply_symm_apply]
      rw [← hΦw, ← hΦw_shift]
      exact hproj_shift w
    have hproj_range : ∀ r : X,
        projZBarFiber J Y r = Set.range (fun s : ℝ ↦ factorProj Y (zBarLine J r s)) := by
      intro r
      rw [projZBarFiber_def, ← range_zBarLine_eq J r, ← Set.range_comp]
      rfl
    rw [hproj_range q, hproj_range p]
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u - (J q).snd.down + tq, ?_⟩
      rw [← hrange_eq (u - (J q).snd.down + tq)]
      congr 2
      ring
    · rintro ⟨s, rfl⟩
      exact ⟨s + (J q).snd.down - tq, hrange_eq s⟩

private lemma existsUnique_projZBarFiber_inter_interZFiber
    {X Z : Type u} [MetricSpace X] [MetricSpace Z]
    {x : X} {Y : Set X} (hY : IsFactorSubset x Y)
    (J : X ≃ᵢ WithLp 2 (Z × ULift.{u} ℝ)) {α : ℝ} (hα : 0 < α)
    (hspeed : ∀ p : X, IsConstSpeedLine (fun t : ℝ ↦ factorProj Y (zBarLine J p t)) α)
    {p q : X} (hp : p ∈ Y) :
    ∃! r : X, r ∈ projZBarFiber J Y p ∩ interZFiber J Y q := by
  have hJproj : IsConstSpeedLine (fun t : ℝ ↦ J (factorProj Y (zBarLine J p t))) α :=
    (hspeed p).comp_isometry J.isometry
  obtain ⟨_, mu, _, hmu0, _, _, hmu_line⟩ := isConstSpeedLine_fst_snd_of_withLpTwo hJproj
  let f : ℝ → ℝ := fun t ↦ (J (factorProj Y (zBarLine J p t))).snd.down
  have hf_line : IsConstSpeedLine f mu :=
    hmu_line.comp_isometry (uliftIsometryEquiv.{u, 0} ℝ).symm.isometry
  rcases eq_or_lt_of_le hmu0 with rfl | hmu_pos
  · exfalso
    have hsnd_const : ∀ t : ℝ, (J (factorProj Y (zBarLine J p t))).snd = (J p).snd := by
      intro t
      have hd : dist (f t) (f (J p).snd.down) = 0 := by simpa using hf_line.2 t (J p).snd.down
      have hfeq : f t = f (J p).snd.down := dist_eq_zero.mp hd
      have hfeq' : (J (factorProj Y (zBarLine J p t))).snd.down =
          (J (factorProj Y (zBarLine J p (J p).snd.down))).snd.down := hfeq
      rw [zBarLine_self J p, hY.factorProj_self hp] at hfeq'
      exact ULift.ext_iff.mpr hfeq'
    have hfix : ∀ t : ℝ, factorProj Y (zBarLine J p t) = p := by
      intro t
      let r := factorProj Y (zBarLine J p t)
      have hpy1 : dist (zBarLine J p t) p ^ 2 = dist (zBarLine J p t) r ^ 2 + dist r p ^ 2 :=
        hY.dist_sq_eq_dist_factorProj_sq_add (zBarLine J p t) hp
      have hγfst : (J (zBarLine J p t)).fst = (J p).fst := by simp [zBarLine]
      have hrsnd : (J r).snd = (J p).snd := hsnd_const t
      have hpy2 : dist (zBarLine J p t) r ^ 2 = dist r p ^ 2 + dist (zBarLine J p t) p ^ 2 := by
        rw [← J.dist_eq (zBarLine J p t) r, ← J.dist_eq r p, ← J.dist_eq (zBarLine J p t) p,
          dist_sq_withLp_two, dist_sq_withLp_two, dist_sq_withLp_two, hγfst, hrsnd]
        simp only [dist_self, zero_pow two_ne_zero, zero_add, add_zero]
        rw [dist_comm (J p).fst (J r).fst]
      have hrp_sq : dist r p ^ 2 = 0 := by linarith
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp hrp_sq)
    have hcontra := (hspeed p).2 1 0
    dsimp only at hcontra
    rw [hfix 1, hfix 0, dist_self] at hcontra
    norm_num at hcontra
    linarith
  · let g : ℝ → ℝ := fun u ↦ f (u / mu)
    have hg_iso : Isometry g := by
      rw [isometry_iff_dist_eq]
      intro u v
      rw [Real.dist_eq]
      change dist (f (u / mu)) (f (v / mu)) = |u - v|
      rw [hf_line.2 (u / mu) (v / mu), ← sub_div, abs_div, abs_of_pos hmu_pos,
        mul_div_cancel₀ _ hmu_pos.ne']
    obtain ⟨u₀, hu₀⟩ := surjective_of_isometry_real hg_iso (J q).snd.down
    let t₀ := u₀ / mu
    have ht₀ : (J (factorProj Y (zBarLine J p t₀))).snd = (J q).snd := ULift.ext_iff.mpr hu₀
    refine ⟨factorProj Y (zBarLine J p t₀),
      ⟨mem_projZBarFiber_iff.mpr
          ⟨zBarLine J p t₀, by rw [← range_zBarLine_eq J p]; exact ⟨t₀, rfl⟩, rfl⟩,
        mem_interZFiber_iff.mpr ⟨hY.factorProj_mem _, ht₀⟩⟩, ?_⟩
    rintro r ⟨hrG, hrF⟩
    obtain ⟨z, hz, rfl⟩ := mem_projZBarFiber_iff.mp hrG
    have hrsnd : (J (factorProj Y z)).snd = (J q).snd := (mem_interZFiber_iff.mp hrF).2
    have hz' : z ∈ Set.range (zBarLine J p) := by rwa [range_zBarLine_eq J p]
    obtain ⟨t, rfl⟩ := hz'
    have hft : f t = f t₀ := by
      change (J (factorProj Y (zBarLine J p t))).snd.down =
        (J (factorProj Y (zBarLine J p t₀))).snd.down
      rw [hrsnd, ht₀]
    have hdist : dist t t₀ = 0 := by
      have h0 : mu * |t - t₀| = 0 := by
        rw [← hf_line.2 t t₀, hft, dist_self]
      rcases mul_eq_zero.mp h0 with hmu0' | habs0
      · exact absurd hmu0' hmu_pos.ne'
      · simpa [Real.dist_eq] using habs0
    rw [dist_eq_zero.mp hdist]

/-- Projection dichotomy for a splitting line onto a factor subset: if $Y \in \mathcal{F}_x$ is
a factor subset of $X$ and $\ell \subseteq X$ is a splitting line passing through $x$, then the
projection $\pi_Y(\ell)$ is either the singleton $\{x\}$ or a splitting line in $Y$. -/
theorem IsFactorSubset.proj_isSplittingLine_or_singleton
    {X : Type u} [MetricSpace X] {x : X} {Y ℓ : Set X}
    (hY : IsFactorSubset x Y) (hxℓ : x ∈ ℓ) (hℓ : IsSplittingLine ℓ) :
    factorProj Y '' ℓ = {x} ∨ IsSplittingLine (Subtype.val ⁻¹' (factorProj Y '' ℓ) : Set ↥Y) := by
  obtain ⟨hline, hℓ_fac⟩ := (isSplittingLine_iff_isLine_and_isFactorSubset hxℓ).mp hℓ
  obtain ⟨eℓR⟩ := isLine_iff.mp hline
  let shift : ℝ ≃ᵢ ℝ :=
    { toFun := fun t ↦ t - eℓR ⟨x, hxℓ⟩
      invFun := fun t ↦ t + eℓR ⟨x, hxℓ⟩
      left_inv := fun t ↦ by ring
      right_inv := fun t ↦ by ring
      isometry_toFun := Isometry.of_dist_eq fun s t ↦ by simp [Real.dist_eq] }
  let eℓ : ↥ℓ ≃ᵢ ULift.{u} ℝ := (eℓR.trans shift).trans (uliftIsometryEquiv.{u, 0} ℝ)
  let Z := ↥(Papers.arxiv_2503_00864.cofactor x ℓ)
  let J : X ≃ᵢ WithLp 2 (Z × ULift.{u} ℝ) :=
    (hℓ_fac.factorSplittingEquiv.trans withLpTwoSwap).trans
      (withLpTwoProdCongr (IsometryEquiv.refl Z) eℓ)
  have hJ_fst : ∀ p : X, (J p).fst =
      ⟨factorProj (Papers.arxiv_2503_00864.cofactor x ℓ) p,
        hℓ_fac.cofactor.factorProj_mem p⟩ := by
    intro p
    change (hℓ_fac.factorSplittingEquiv p).snd = _
    rw [hℓ_fac.factorSplittingEquiv_apply p]
    rfl
  have hJ_snd : ∀ p : X, (J p).snd = eℓ ⟨factorProj ℓ p, hℓ_fac.factorProj_mem p⟩ := by
    intro p
    change eℓ (hℓ_fac.factorSplittingEquiv p).fst = _
    rw [hℓ_fac.factorSplittingEquiv_apply p]
    rfl
  have hJx_snd : (J x).snd = ⟨0⟩ := by
    rw [hJ_snd x]
    have hpx : factorProj ℓ x = x := hℓ_fac.factorProj_self hxℓ
    apply ULift.ext_iff.mpr
    simp only [hpx, eℓ, IsometryEquiv.trans_apply, shift,
      IsometryEquiv.coe_mk, Equiv.coe_fn_mk, sub_self]
    rfl
  have hJzBar_x : zBarFiber J x = ℓ := by
    ext p
    rw [mem_zBarFiber_iff, hJ_fst p, hJ_fst x, Subtype.ext_iff]
    dsimp only
    rw [hℓ_fac.cofactor.factorProj_self hℓ_fac.cofactor.mem, ← mem_cofactor_iff,
      hℓ_fac.cofactor_cofactor]
  have hγx0 : zBarLine J x 0 = x := by
    apply J.injective
    rw [zBarLine, J.apply_symm_apply]
    exact eq_of_withLp_fst_snd rfl hJx_snd.symm
  have hγ_line : ∀ p : X, IsConstSpeedLine (zBarLine J p) 1 := by
    intro p
    refine ⟨zero_le_one, fun s t ↦ ?_⟩
    rw [one_mul, ← J.dist_eq (zBarLine J p s) (zBarLine J p t)]
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [dist_sq_withLp_two]
    simp only [zBarLine, J.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hdist : dist (⟨s⟩ : ULift.{u} ℝ) ⟨t⟩ = |s - t| := Real.dist_eq s t
    rw [hdist]
  have hspeed_exists : ∀ p : X, ∃ α : ℝ,
      IsConstSpeedLine (fun t ↦ factorProj Y (zBarLine J p t)) α := by
    intro p
    let η : ℝ → WithLp 2 (↥Y × ↥(Papers.arxiv_2503_00864.cofactor x Y)) :=
      fun t ↦ hY.factorSplittingEquiv (zBarLine J p t)
    have hη : IsConstSpeedLine η 1 := (hγ_line p).comp_isometry hY.factorSplittingEquiv.isometry
    obtain ⟨α, _, _, _, _, hfst, _⟩ := isConstSpeedLine_fst_snd_of_withLpTwo hη
    refine ⟨α, hfst.1, fun s t ↦ ?_⟩
    have h := hfst.2 s t
    dsimp only at h
    change dist (hY.factorSplittingEquiv (zBarLine J p s)).fst
      (hY.factorSplittingEquiv (zBarLine J p t)).fst = α * |s - t| at h
    rwa [Subtype.dist_eq, hY.coe_factorSplittingEquiv_fst,
      hY.coe_factorSplittingEquiv_fst] at h
  choose αp hαp using hspeed_exists
  let α := αp x
  have hspeed : ∀ p : X, IsConstSpeedLine (fun t ↦ factorProj Y (zBarLine J p t)) α := by
    intro p
    have heq : αp p = α := by
      refine eq_speed_of_bdd_dist (hαp p) (hαp x) ⟨dist (J p).fst (J x).fst, fun t ↦ ?_⟩
      refine (hY.lipschitzWith_one_factorProj.dist_le_mul (zBarLine J p t)
        (zBarLine J x t)).trans ?_
      rw [NNReal.coe_one, one_mul, ← J.dist_eq (zBarLine J p t) (zBarLine J x t)]
      have hsq : dist (J (zBarLine J p t)) (J (zBarLine J x t)) ^ 2 =
          dist (J p).fst (J x).fst ^ 2 := by
        rw [dist_sq_withLp_two]
        simp only [zBarLine, J.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd, dist_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact le_of_sq_le_sq_of_nonneg dist_nonneg hsq.le
    rw [← heq]
    exact hαp p
  rcases eq_or_lt_of_le (hspeed x).1 with hα0 | hα_pos
  · left
    have hx_img : ∀ t : ℝ, factorProj Y (zBarLine J x t) = x := by
      intro t
      have hd := (hspeed x).2 t 0
      dsimp only at hd
      rw [← hα0, zero_mul, hγx0, hY.factorProj_self hY.mem] at hd
      exact dist_eq_zero.mp hd
    rw [← hJzBar_x, ← range_zBarLine_eq J x]
    ext z
    simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact hx_img t
    · intro hz
      rw [hz]
      exact ⟨zBarLine J x 0, ⟨0, rfl⟩, hx_img 0⟩
  · right
    have hx_img_mem : (⟨x, hY.mem⟩ : ↥Y) ∈ Subtype.val ⁻¹' (factorProj Y '' ℓ) :=
      ⟨x, hxℓ, hY.factorProj_self hY.mem⟩
    have h_isLine : IsLine (Subtype.val ⁻¹' (factorProj Y '' ℓ) : Set ↥Y) := by
      let σ : ℝ → ↥Y := fun t ↦ ⟨factorProj Y (zBarLine J x (t / α)), hY.factorProj_mem _⟩
      have hσ_iso : Isometry σ := by
        rw [isometry_iff_dist_eq]
        intro s t
        change dist (factorProj Y (zBarLine J x (s / α)))
          (factorProj Y (zBarLine J x (t / α))) = dist s t
        rw [(hspeed x).2 (s / α) (t / α), ← sub_div, abs_div, abs_of_pos hα_pos,
          mul_div_cancel₀ _ hα_pos.ne', Real.dist_eq]
      rw [isLine_iff_exists_isIsometricLine]
      refine ⟨σ, Metric.isIsometricLine_iff_isometry.mpr hσ_iso, ?_⟩
      rw [← hJzBar_x, ← range_zBarLine_eq J x]
      ext ⟨y, hy⟩
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_image, σ]
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨zBarLine J x (t / α), ⟨t / α, rfl⟩, congrArg Subtype.val ht⟩
      · rintro ⟨_, ⟨u, rfl⟩, hu⟩
        refine ⟨α * u, Subtype.ext ?_⟩
        simpa [hα_pos.ne'] using hu
    have h1 : ∀ p ∈ Y, ∀ q ∈ Y, q ∈ projZBarFiber J Y p →
        projZBarFiber J Y q = projZBarFiber J Y p := fun p hp q hq hqG ↦
      projZBarFiber_eq_of_mem hY J hspeed hp hq hqG
    have h2 : ∀ p ∈ Y, ∀ q ∈ Y, ∃! r, r ∈ projZBarFiber J Y p ∩ interZFiber J Y q :=
      fun p hp q _ ↦ existsUnique_projZBarFiber_inter_interZFiber hY J hα_pos hspeed hp
    have hfac_G := (factorSubset_prod_of_disjoint_proj hY J h1 h2).2.1
    rw [projZBarFiber_def, hJzBar_x] at hfac_G
    exact (isSplittingLine_iff_isLine_and_isFactorSubset hx_img_mem).mpr ⟨h_isLine, hfac_G⟩

end MainProposition

/-! ### Line splitting in Hilbert spaces -/

section HilbertLines

/-- Every isometric embedding $\gamma : \mathbb{R} \to E$ into a real inner product space is
an affine unit-speed line: $\gamma(t) = \gamma(0) + t (\gamma(1) - \gamma(0))$ for all
$t \in \mathbb{R}$ and $\|\gamma(1) - \gamma(0)\| = 1$. -/
theorem isometry_real_to_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} (hγ : Isometry γ) :
    (∀ t : ℝ, γ t = γ 0 + t • (γ 1 - γ 0)) ∧ ‖γ 1 - γ 0‖ = 1 := by
  have hv_norm : ‖γ 1 - γ 0‖ = 1 := by
    rw [← dist_eq_norm, hγ.dist_eq 1 0, Real.dist_eq]
    norm_num
  refine ⟨fun t ↦ ?_, hv_norm⟩
  set v := γ 1 - γ 0
  set w := γ t - γ 0
  have hw_sq : ‖w‖ ^ 2 = t ^ 2 := by
    have hd : dist (γ t) (γ 0) = |t| := by simpa [Real.dist_eq] using hγ.dist_eq t 0
    rw [dist_eq_norm] at hd
    have hwn : ‖w‖ = |t| := hd
    rw [hwn, sq_abs]
  have hwv_sq : ‖w - v‖ ^ 2 = (t - 1) ^ 2 := by
    have hsub : w - v = γ t - γ 1 := by dsimp [w, v]; abel
    have hd : dist (γ t) (γ 1) = |t - 1| := by simpa [Real.dist_eq] using hγ.dist_eq t 1
    rw [dist_eq_norm] at hd
    rw [hsub, hd, sq_abs]
  have hinner : inner ℝ w v = t := by
    have hpol : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w v + ‖v‖ ^ 2 := norm_sub_sq_real w v
    rw [hw_sq, hwv_sq, hv_norm, one_pow] at hpol
    linarith
  have hdiff_sq : ‖w - t • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hw_sq, hv_norm, hinner]
    rw [mul_pow, sq_abs]
    ring
  have hdiff : w - t • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  have hwtv : w = t • v := sub_eq_zero.mp hdiff
  calc
    γ t = γ 0 + w := by dsimp [w]; abel
    _ = γ 0 + t • v := by rw [hwtv]

/-- Every metric line in a real inner product space is a splitting line. -/
theorem IsLine.isSplittingLine_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ℓ : Set H} (hℓ : IsLine ℓ) :
    IsSplittingLine ℓ := by
  obtain ⟨γ, hγ_line, hγ_range⟩ := isLine_iff_exists_isIsometricLine.mp hℓ
  have hγ_iso : Isometry γ := Metric.isIsometricLine_iff_isometry.mp hγ_line
  obtain ⟨hγ_eq, hv_norm⟩ := isometry_real_to_inner_eq hγ_iso
  let v : H := γ 1 - γ 0
  let K : Submodule ℝ H := Submodule.span ℝ {v}
  let eK : ↥K ≃ᵢ ℝ :=
    { toFun := fun k ↦ inner ℝ v k.1
      invFun := fun t ↦ ⟨t • v, Submodule.mem_span_singleton.mpr ⟨t, rfl⟩⟩
      left_inv := fun k ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp k.2
        apply Subtype.ext
        dsimp only
        rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      right_inv := fun t ↦ by
        dsimp only
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      isometry_toFun := Isometry.of_dist_eq fun k₁ k₂ ↦ by
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp k₁.2
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp k₂.2
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, ← hc₁, ← hc₂, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, mul_one,
          ← sub_smul, norm_smul, Real.norm_eq_abs, hv_norm, mul_one] }
  let eDecomp : H ≃ᵢ WithLp 2 (↥K × ↥Kᗮ) :=
    { toEquiv := K.orthogonalDecomposition.toEquiv
      isometry_toFun := K.orthogonalDecomposition.isometry }
  let Φ : H ≃ᵢ WithLp 2 (ℝ × ↥Kᗮ) :=
    eDecomp.trans (withLpTwoProdCongr eK (IsometryEquiv.refl ↥Kᗮ))
  rw [isSplittingLine_iff]
  refine ⟨hℓ, ↥Kᗮ, inferInstance, Φ, Kᗮ.orthogonalProjectionOnto (γ 0), ?_⟩
  intro p hp
  have hp' : p ∈ Set.range γ := hγ_range.symm ▸ hp
  obtain ⟨t, rfl⟩ := hp'
  rw [hγ_eq t]
  have hsnd : (Φ (γ 0 + t • v)).snd = Kᗮ.orthogonalProjectionOnto (γ 0 + t • v) := by
    change (withLpTwoProdCongr eK (IsometryEquiv.refl ↥Kᗮ)
      (K.orthogonalDecomposition (γ 0 + t • v))).snd = Kᗮ.orthogonalProjectionOnto (γ 0 + t • v)
    dsimp only [withLpTwoProdCongr, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, WithLp.toLp_snd]
    exact K.snd_orthogonalDecomposition_apply (γ 0 + t • v)
  rw [hsnd, map_add, map_smul,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero v,
    smul_zero, add_zero]

/-- Any two distinct points $x, y$ in a real inner product space lie on a splitting line. -/
theorem exists_isSplittingLine_mem_pair_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} (hyx : y ≠ x) :
    ∃ ℓ : Set H, x ∈ ℓ ∧ y ∈ ℓ ∧ IsSplittingLine ℓ := by
  let d : ℝ := dist y x
  have hd : 0 < d := dist_pos.mpr hyx
  let γ : ℝ → H := fun t ↦ x + (t / d) • (y - x)
  have hγ : Isometry γ := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm]
    change ‖(x + (s / d) • (y - x)) - (x + (t / d) • (y - x))‖ = dist s t
    rw [add_sub_add_left_eq_sub, ← sub_smul, ← sub_div, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hd, ← dist_eq_norm y x, div_mul_cancel₀ _ hd.ne', Real.dist_eq]
  have hline : IsLine (Set.range γ) :=
    isLine_iff_exists_isIsometricLine.mpr ⟨γ, Metric.isIsometricLine_iff_isometry.mpr hγ, rfl⟩
  refine ⟨Set.range γ, ⟨0, by simp [γ]⟩, ⟨d, ?_⟩, hline.isSplittingLine_of_hilbert⟩
  dsimp [γ]
  rw [div_self hd.ne', one_smul]
  abel

end HilbertLines

end Papers.arxiv_2503_00864
