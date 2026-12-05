module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04226.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Primal Closedness Characterization via the Full Perturbation Set $\mathcal{F}$

This module formalizes the first primal closedness characterization of convex Farkas-type
consequence relations from Section 2 of Nguyen Dinh, Miguel A. Goberna, and Michel Volle,
*Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria*
(`arXiv:2503.04226v1`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04226.exists_linear_le_of_farkasDual`,
  `Papers.arxiv_2503_04226.farkasDual_of_forall_le`: linear-multiplier extraction and
  sufficient-inequality criteria for the dual Farkas certificate $(\mathcal{B})$.
- `Papers.arxiv_2503_04226.farkasDual_imp_farkasPrimal`,
  `Papers.arxiv_2503_04226.farkasSimpleDual_imp_farkasPrimal`,
  `Papers.arxiv_2503_04226.farkasAffine_dual_imp_primal`,
  `Papers.arxiv_2503_04226.farkasHomogeneous_dual_imp_primal`: unconditional weak Farkas
  implications $(\mathcal{B}) \implies (\mathcal{A})$,
  $(\mathcal{B}_0) \implies (\mathcal{A})$, and their affine and homogeneous specializations.
- `Papers.arxiv_2503_04226.primalMapH_convex_cone`,
  `Papers.arxiv_2503_04226.primalSetF_eq_image_primalMapH_add`,
  `Papers.arxiv_2503_04226.primalSetF_eq_iUnion_add`,
  `Papers.arxiv_2503_04226.nonempty_primalSetF`, `Papers.arxiv_2503_04226.convex_primalSetF`,
  `Papers.arxiv_2503_04226.convex_smul_Ici_primalSetF`,
  `Papers.arxiv_2503_04226.smul_mem_smul_Ici_primalSetF`: cone-convexity of $H$, Minkowski-sum
  representations, nonemptiness, and convexity of $\mathcal{F}$ and $\mathbb{R}_+\mathcal{F}$.
- `Papers.arxiv_2503_04226.farkasPrimal_imp_farkasDual_iff_primalSetF`,
  `Papers.arxiv_2503_04226.farkasPrimal_iff_farkasDual_iff_primalSetF`: first primal
  characterization of Farkas' lemma in terms of closedness of $\mathbb{R}_+\mathcal{F}$
  regarding $\{(0_X, 0_Y, -1)\}$.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`), Section 2:

- Lines 1165–1186: `exists_linear_le_of_farkasDual`, `farkasDual_of_forall_le`,
  `farkasDual_imp_farkasPrimal`, `farkasSimpleDual_imp_farkasPrimal`, `primalMapH_convex_cone`,
  `primalSetF_eq_image_primalMapH_add`, `primalSetF_eq_iUnion_add`, `nonempty_primalSetF`,
  `convex_primalSetF`, `convex_smul_Ici_primalSetF`, `smul_mem_smul_Ici_primalSetF`.
- Theorem 1 (`\label{Th1}`, lines 1187–1312): `farkasPrimal_imp_farkasDual_iff_primalSetF`,
  `farkasPrimal_iff_farkasDual_iff_primalSetF`.
- Corollaries 1 and 2 (`\label{Cor1}`, lines 1410–1486, weak dual-to-primal
  implications): `farkasAffine_dual_imp_primal`, `farkasHomogeneous_dual_imp_primal`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Internal helpers for cone scaling and dual bounds -/

section Helpers

private lemma convex_smul_Ici {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) :
    Convex ℝ (Set.Ici (0 : ℝ) • S) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [Set.mem_smul] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨t₁, ht₁, s₁, hs₁, rfl⟩
  rcases hz₂ with ⟨t₂, ht₂, s₂, hs₂, rfl⟩
  have hat₁ : 0 ≤ a * t₁ := mul_nonneg ha ht₁
  have hbt₂ : 0 ≤ b * t₂ := mul_nonneg hb ht₂
  let t : ℝ := a * t₁ + b * t₂
  rcases eq_or_lt_of_le (add_nonneg hat₁ hbt₂ : 0 ≤ t) with ht0 | ht_pos
  · have ha0 : a * t₁ = 0 := by linarith
    have hb0 : b * t₂ = 0 := by linarith
    refine ⟨0, Set.mem_Ici.mpr le_rfl, s₁, hs₁, ?_⟩
    rw [zero_smul, smul_smul, smul_smul, ha0, hb0, zero_smul, zero_smul, add_zero]
  · let α : ℝ := a * t₁ / t
    let β : ℝ := b * t₂ / t
    have hα : 0 ≤ α := div_nonneg hat₁ ht_pos.le
    have hβ : 0 ≤ β := div_nonneg hbt₂ ht_pos.le
    have hαβ : α + β = 1 := by
      dsimp only [α, β]
      rw [← add_div]
      exact div_self ht_pos.ne'
    refine ⟨t, ht_pos.le, α • s₁ + β • s₂, hS hs₁ hs₂ hα hβ hαβ, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    dsimp only [α, β]
    rw [mul_div_cancel₀ _ ht_pos.ne', mul_div_cancel₀ _ ht_pos.ne']

private lemma nonpos_of_closure_smul_Ici_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} (Φ : E →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (h : ∀ z ∈ closure (Set.Ici (0 : ℝ) • S), Φ z < α) :
    ∀ p ∈ S, Φ p ≤ 0 := by
  intro p hp
  by_contra hnot
  have hpos : 0 < Φ p := lt_of_not_ge hnot
  let θ : ℝ := α / Φ p
  have hmem : θ • p ∈ closure (Set.Ici (0 : ℝ) • S) :=
    subset_closure (Set.mem_smul.mpr ⟨θ, (div_pos hα hpos).le, p, hp, rfl⟩)
  have hlt := h (θ • p) hmem
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ α hpos.ne'] at hlt
  exact lt_irrefl α hlt

private lemma zero_le_of_coe_le_add_coe {a : EReal} {c : ℝ}
    (h : (c : EReal) ≤ a + (c : EReal)) :
    (0 : EReal) ≤ a := by
  induction a using EReal.rec with
  | bot =>
    rw [EReal.bot_add] at h
    exact absurd h (not_le_of_gt (EReal.bot_lt_coe c))
  | top => exact le_top
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_nonneg.mpr (by linarith)

end Helpers

/-! ### Dual multiplier bridges for $(\mathcal{B})$ -/

section DualMultiplierBridges

/-- Extraction of dual linear multipliers $(u', \lambda) \in X' \times Y'$ from the dual Farkas
certificate $(\mathcal{B})$ satisfying
$-\langle u', x - v \rangle - \langle \lambda, \mathbb{A}x - d \rangle \le f(v)$ for all
$x \in C$, $d \in D$, and $v \in \mathrm{dom}\,f$. -/
theorem exists_linear_le_of_farkasDual
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hDual : FarkasDual A C D f) :
    ∃ (u' : WeakDual ℝ X) (y' : WeakDual ℝ Y),
      ∀ x ∈ C, ∀ d ∈ D, ∀ v : X, f v ≠ ⊤ →
        f v ≠ ⊥ ∧ -u' (x - v) - y' (A x - d) ≤ (f v).toReal := by
  rw [farkasDual_def] at hDual
  rcases hDual with ⟨u', hu', v', hv', y', hy', hsum, heq⟩
  rw [mem_effectiveDomain_iff] at hu'
  rw [mem_barrierCone_iff] at hv' hy'
  refine ⟨u', y', fun x hxC d hdD v hfv_top ↦ ?_⟩
  have hfv_bot : f v ≠ ⊥ := fun hbot ↦
    hu' (fenchelConjugate_eq_top_of_eq_bot (TauCeti.weakDualPairing ℝ X).flip hbot u')
  have hu'_bot : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' ≠ ⊥ :=
    fenchelConjugate_ne_bot (TauCeti.weakDualPairing ℝ X).flip hfv_top u'
  have hv'_bot : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ X).flip ⟨x, hxC⟩ v'
  have hy'_bot : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip ⟨d, hdD⟩ y'
  have hsum_real :
      (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u').toReal +
        (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal +
        (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal ≤ 0 := by
    have hsum' := hsum
    rw [← EReal.coe_toReal hu' hu'_bot, ← EReal.coe_toReal hv' hv'_bot,
      ← EReal.coe_toReal hy' hy'_bot, ← EReal.coe_add, ← EReal.coe_add] at hsum'
    exact EReal.coe_le_coe_iff.mp hsum'
  have hfy : u' v ≤
      (f v).toReal + (fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u').toReal := by
    simpa [TauCeti.weakDualPairing_flip_apply] using
      le_toReal_add_toReal_fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip hfv_top hu'
  have hvC : v' x ≤ (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal := by
    have h := le_supportFun (TauCeti.weakDualPairing ℝ X).flip hxC v'
    rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_toReal hv' hv'_bot] at h
    exact EReal.coe_le_coe_iff.mp h
  have hyD : y' d ≤ (supportFun (TauCeti.weakDualPairing ℝ Y).flip D y').toReal := by
    have h := le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hdD y'
    rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_toReal hy' hy'_bot] at h
    exact EReal.coe_le_coe_iff.mp h
  have huv : u' x + v' x = -y' (A x) := by
    have h := congr_arg (fun w : WeakDual ℝ X ↦ w x) heq
    change u' x + v' x = -(A.weakDualMap y' x) at h
    rwa [ContinuousLinearMap.weakDualMap_apply] at h
  refine ⟨hfv_bot, ?_⟩
  rw [map_sub, map_sub]
  linarith

/-- Sufficient dual inequality criterion establishing the dual Farkas certificate $(\mathcal{B})$
from multipliers $u', v' \in X'$ and $\lambda \in Y'$ satisfying $u' + v' = -\mathbb{A}^\#\lambda$
and $\langle u', v \rangle - f(v) + \langle v', x \rangle + \langle \lambda, d \rangle \le 0$ on
$C \times \mathrm{dom}\,f \times D$. -/
theorem farkasDual_of_forall_le
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : IsProperConvex f) (hCne : C.Nonempty) (hDne : D.Nonempty)
    {u' v' : WeakDual ℝ X} {y' : WeakDual ℝ Y} (heq : u' + v' = -A.weakDualMap y')
    (hmain : ∀ x ∈ C, ∀ v ∈ effectiveDomain f, ∀ d ∈ D,
      (u' v - (f v).toReal) + v' x + y' d ≤ 0) :
    FarkasDual A C D f := by
  rcases hCne with ⟨x₀, hx₀⟩
  rcases hDne with ⟨d₀, hd₀⟩
  rcases hf.nonempty_effectiveDomain with ⟨v₀, hv₀⟩
  have hv₀_top : f v₀ ≠ ⊤ := mem_effectiveDomain_iff.mp hv₀
  have hfstar_le : ∀ x ∈ C, ∀ d ∈ D,
      fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' ≤ ((-v' x - y' d : ℝ) : EReal) := by
    intro x hxC d hdD
    refine fenchelConjugate_le (TauCeti.weakDualPairing ℝ X).flip fun v ↦ ?_
    by_cases hfv : f v = ⊤
    · simp [hfv]
    · have hv_dom : v ∈ effectiveDomain f := mem_effectiveDomain_iff.mpr hfv
      rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_toReal hfv (hf.ne_bot v),
        ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (by linarith [hmain x hxC v hv_dom d hdD])
  have hu'_top : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' ≠ ⊤ :=
    ne_of_lt ((hfstar_le x₀ hx₀ d₀ hd₀).trans_lt (EReal.coe_lt_top _))
  have hu'_bot : fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u' ≠ ⊥ :=
    fenchelConjugate_ne_bot (TauCeti.weakDualPairing ℝ X).flip hv₀_top u'
  have hσC_le : ∀ d ∈ D,
      supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≤
        ((-(fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u').toReal - y' d : ℝ) :
          EReal) := by
    intro d hdD
    rw [supportFun_le_iff]
    intro x hxC
    have hle := hfstar_le x hxC d hdD
    rw [← EReal.coe_toReal hu'_top hu'_bot] at hle
    rw [TauCeti.weakDualPairing_flip_apply]
    exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hle])
  have hv'_top : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊤ :=
    ne_of_lt ((hσC_le d₀ hd₀).trans_lt (EReal.coe_lt_top _))
  have hv'_bot : supportFun (TauCeti.weakDualPairing ℝ X).flip C v' ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ X).flip ⟨x₀, hx₀⟩ v'
  have hσD_le :
      supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤
        ((-(fenchelConjugate (TauCeti.weakDualPairing ℝ X).flip f u').toReal -
          (supportFun (TauCeti.weakDualPairing ℝ X).flip C v').toReal : ℝ) : EReal) := by
    rw [supportFun_le_iff]
    intro d hdD
    have hle := hσC_le d hdD
    rw [← EReal.coe_toReal hv'_top hv'_bot] at hle
    rw [TauCeti.weakDualPairing_flip_apply]
    exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hle])
  have hy'_top : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊤ :=
    ne_of_lt (hσD_le.trans_lt (EReal.coe_lt_top _))
  have hy'_bot : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty (TauCeti.weakDualPairing ℝ Y).flip ⟨d₀, hd₀⟩ y'
  rw [farkasDual_def]
  refine ⟨u', mem_effectiveDomain_iff.mpr hu'_top,
    v', by rw [mem_barrierCone_iff]; exact hv'_top,
    y', by rw [mem_barrierCone_iff]; exact hy'_top, ?_, heq⟩
  rw [← EReal.coe_toReal hy'_top hy'_bot] at hσD_le
  have hreal := EReal.coe_le_coe_iff.mp hσD_le
  rw [← EReal.coe_toReal hu'_top hu'_bot, ← EReal.coe_toReal hv'_top hv'_bot,
    ← EReal.coe_toReal hy'_top hy'_bot, ← EReal.coe_add, ← EReal.coe_add]
  exact EReal.coe_nonpos.mpr (by linarith)

end DualMultiplierBridges

/-! ### Weak Farkas implications and geometry of $\mathcal{F}$ -/

section PrimalGeometry

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The dual Farkas certificate $(\mathcal{B})$ unconditionally implies the primal consequence
statement $(\mathcal{A})$. -/
theorem farkasDual_imp_farkasPrimal {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hDual : FarkasDual A C D f) :
    FarkasPrimal A C D f := by
  obtain ⟨u', y', hlin⟩ := exists_linear_le_of_farkasDual hDual
  rw [farkasPrimal_iff]
  rintro x ⟨hxC, hxD⟩
  by_cases hfx_top : f x = ⊤
  · rw [hfx_top]; exact le_top
  · obtain ⟨hfx_bot, hle⟩ := hlin x hxC (A x) hxD x hfx_top
    simp only [sub_self, map_zero, neg_zero] at hle
    rw [← EReal.coe_toReal hfx_top hfx_bot]
    exact EReal.coe_nonneg.mpr hle

/-- The reduced dual Farkas certificate $(\mathcal{B}_0)$ unconditionally implies the primal
consequence statement $(\mathcal{A})$. -/
theorem farkasSimpleDual_imp_farkasPrimal {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {f : X → EReal} (hSimple : FarkasSimpleDual A C D f) :
    FarkasPrimal A C D f := by
  rw [farkasSimpleDual_def] at hSimple
  rcases hSimple with ⟨y', _, hy'⟩
  rw [farkasPrimal_iff]
  rintro x ⟨hxC, hxD⟩
  have hle₁ :
      ((y' (A x) : ℝ) : EReal) ≤ supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' := by
    simpa [TauCeti.weakDualPairing_flip_apply] using
      le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hxD y'
  exact zero_le_of_coe_le_add_coe (hle₁.trans (hy' x hxC))

/-- Unconditional weak Farkas implication for affine objectives on $C \cap \mathbb{A}^{-1}(D)$. -/
theorem farkasAffine_dual_imp_primal {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {x' : WeakDual ℝ X} {r : ℝ}
    (hDual : ∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
      supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y') +
        supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤ (r : EReal)) :
    ∀ x ∈ C ∩ A ⁻¹' D, x' x ≤ r := by
  rcases hDual with ⟨y', _, hle⟩
  rintro x ⟨hxC, hxD⟩
  have h1 : (((x' - A.weakDualMap y') x : ℝ) : EReal) ≤
      supportFun (TauCeti.weakDualPairing ℝ X).flip C (x' - A.weakDualMap y') := by
    rw [← TauCeti.weakDualPairing_flip_apply ℝ X x (x' - A.weakDualMap y')]
    exact le_supportFun (TauCeti.weakDualPairing ℝ X).flip hxC (x' - A.weakDualMap y')
  have h2 :
      ((y' (A x) : ℝ) : EReal) ≤ supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' := by
    simpa [TauCeti.weakDualPairing_flip_apply] using
      le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hxD y'
  have h3 := (add_le_add h1 h2).trans hle
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h3
  change (x' x - A.weakDualMap y' x) + y' (A x) ≤ r at h3
  rw [ContinuousLinearMap.weakDualMap_apply] at h3
  linarith

/-- Unconditional weak Farkas implication for homogeneous conic systems. -/
theorem farkasHomogeneous_dual_imp_primal {A : X →L[ℝ] Y} {a' : WeakDual ℝ X} {Q : Set Y}
    (hDual : ∃ μ ∈ posDualCone Q, A.weakDualMap μ = a') :
    ∀ x : X, A x ∈ Q → 0 ≤ a' x := by
  rcases hDual with ⟨μ, hμ, rfl⟩
  intro x hxQ
  rw [ContinuousLinearMap.weakDualMap_apply]
  exact mem_posDualCone_iff.mp hμ (A x) hxQ

/-- The primal lifting map $H(x, y, v) = (x - v, \mathbb{A}x - y, f(v))$ of a proper convex
function $f$ is cone-convex with respect to $\{0_X\} \times \{0_Y\} \times [0, +\infty)$. -/
theorem primalMapH_convex_cone (A : X →L[ℝ] Y) {f : X → EReal} (hf : IsProperConvex f)
    (x₁ x₂ : X) (y₁ y₂ : Y) (v₁ v₂ : effectiveDomain f) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • primalMapH A f (x₁, y₁, v₁) + b • primalMapH A f (x₂, y₂, v₂) -
      primalMapH A f (a • x₁ + b • x₂, a • y₁ + b • y₂,
        ⟨a • (v₁ : X) + b • (v₂ : X), hf.convex_effectiveDomain v₁.2 v₂.2 ha hb hab⟩) ∈
      ({(0 : X)} : Set X) ×ˢ ({(0 : Y)} : Set Y) ×ˢ Set.Ici (0 : ℝ) := by
  have hconvOn : ConvexOn ℝ {z : X | f z ≠ ⊤} (fun z ↦ (f z).toReal) := by
    refine TauCeti.convexOn_toReal ?_ hf.ne_bot
    simpa [epigraph_def] using hf.convex_epigraph
  have hv₁ : f (v₁ : X) ≠ ⊤ := mem_effectiveDomain_iff.mp v₁.2
  have hv₂ : f (v₂ : X) ≠ ⊤ := mem_effectiveDomain_iff.mp v₂.2
  have hle := hconvOn.2 hv₁ hv₂ ha hb hab
  simp only [smul_eq_mul] at hle
  simp only [primalMapH_apply, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul,
    Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici]
  refine ⟨?_, ?_, by linarith⟩
  · simp only [smul_sub]; abel
  · rw [map_add, map_smul, map_smul]; simp only [smul_sub]; abel

/-- Decomposition of $\mathcal{F}$ as $H(C \times D \times \mathrm{dom}\,f) + \{0_X\} \times
\{0_Y\} \times [0, +\infty)$ whenever $f$ avoids $-\infty$. -/
theorem primalSetF_eq_image_primalMapH_add (A : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    {f : X → EReal} (hf_bot : ∀ v, f v ≠ ⊥) :
    primalSetF A C D f =
      primalMapH A f '' (C ×ˢ D ×ˢ Set.univ) +
        ({(0 : X)} : Set X) ×ˢ ({(0 : Y)} : Set Y) ×ˢ Set.Ici (0 : ℝ) := by
  ext p
  rw [mem_primalSetF_iff_of_ne_bot hf_bot, Set.mem_add]
  constructor
  · rintro ⟨x, hx, d, hd, v, hv, η, hη, rfl⟩
    refine ⟨(x - v, A x - d, (f v).toReal), ?_, ((0 : X), (0 : Y), η), ⟨rfl, rfl, hη⟩, ?_⟩
    · exact ⟨(x, d, ⟨v, hv⟩), ⟨hx, hd, trivial⟩, primalMapH_apply A f x d ⟨v, hv⟩⟩
    · ext <;> simp
  · rintro ⟨_, ⟨⟨x, d, v⟩, ⟨hx, hd, _⟩, rfl⟩, ⟨u₀, y₀, η⟩, ⟨hu₀, hy₀, hη⟩, rfl⟩
    rw [primalMapH_apply]
    rw [Set.mem_singleton_iff] at hu₀ hy₀
    subst hu₀ hy₀
    refine ⟨x, hx, d, hd, (v : X), v.2, η, hη, ?_⟩
    ext <;> simp

/-- Three-term Minkowski-sum decomposition of $\mathcal{F}$ whenever $f$ avoids $-\infty$. -/
theorem primalSetF_eq_iUnion_add (A : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    {f : X → EReal} (hf_bot : ∀ v, f v ≠ ⊥) :
    primalSetF A C D f =
      (⋃ x ∈ C, {(x, A x, (0 : ℝ))}) +
        (⋃ v ∈ effectiveDomain f, {(-v, (0 : Y), (f v).toReal)}) +
        ({(0 : X)} : Set X) ×ˢ (-D) ×ˢ Set.Ici (0 : ℝ) := by
  ext p
  rw [mem_primalSetF_iff_of_ne_bot hf_bot, Set.mem_add]
  constructor
  · rintro ⟨x, hx, d, hd, v, hv, η, hη, rfl⟩
    refine ⟨(x - v, A x, (f v).toReal), ?_, ((0 : X), -d, η),
      ⟨rfl, Set.neg_mem_neg.mpr hd, hη⟩, ?_⟩
    · rw [Set.mem_add]
      refine ⟨(x, A x, 0), Set.mem_biUnion hx rfl, (-v, 0, (f v).toReal),
        Set.mem_biUnion hv rfl, ?_⟩
      ext <;> simp [sub_eq_add_neg]
    · ext <;> simp [sub_eq_add_neg]
  · rintro ⟨q, hq, ⟨u₀, y₀, η⟩, ⟨hu₀, hy₀, hη⟩, rfl⟩
    rw [Set.mem_add] at hq
    rcases hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hq₁ hq₂
    rcases hq₁ with ⟨x, hx, rfl⟩
    rcases hq₂ with ⟨v, hv, rfl⟩
    rw [Set.mem_singleton_iff] at hu₀
    subst hu₀
    rw [Set.mem_neg] at hy₀
    refine ⟨x, hx, -y₀, hy₀, v, hv, η, hη, ?_⟩
    ext <;> simp [sub_eq_add_neg]

/-- Nonemptiness of $\mathcal{F}$ for nonempty $C$, nonempty $D$, and proper convex $f$. -/
theorem nonempty_primalSetF {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCne : C.Nonempty) (hDne : D.Nonempty) (hf : IsProperConvex f) :
    (primalSetF A C D f).Nonempty := by
  rcases hCne with ⟨x₀, hx₀⟩
  rcases hDne with ⟨d₀, hd₀⟩
  rcases hf.nonempty_effectiveDomain with ⟨v₀, hv₀⟩
  refine ⟨(x₀ - v₀, A x₀ - d₀, (f v₀).toReal + 0), ?_⟩
  rw [mem_primalSetF_iff_of_ne_bot hf.ne_bot]
  exact ⟨x₀, hx₀, d₀, hd₀, v₀, hv₀, 0, le_rfl, rfl⟩

/-- Convexity of $\mathcal{F}$ for convex $C$, convex $D$, and proper convex $f$. -/
theorem convex_primalSetF {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D) (hf : IsProperConvex f) :
    Convex ℝ (primalSetF A C D f) := by
  have hconvOn : ConvexOn ℝ {z : X | f z ≠ ⊤} (fun z ↦ (f z).toReal) := by
    refine TauCeti.convexOn_toReal ?_ hf.ne_bot
    simpa [epigraph_def] using hf.convex_epigraph
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_primalSetF_iff_of_ne_bot hf.ne_bot] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨x₁, hx₁, d₁, hd₁, v₁, hv₁, η₁, hη₁, rfl⟩
  rcases hp₂ with ⟨x₂, hx₂, d₂, hd₂, v₂, hv₂, η₂, hη₂, rfl⟩
  have hfv_le : (f (a • v₁ + b • v₂)).toReal ≤ a * (f v₁).toReal + b * (f v₂).toReal := by
    simpa [smul_eq_mul] using
      hconvOn.2 (mem_effectiveDomain_iff.mp hv₁) (mem_effectiveDomain_iff.mp hv₂) ha hb hab
  let δ : ℝ := a * (f v₁).toReal + b * (f v₂).toReal - (f (a • v₁ + b • v₂)).toReal
  have hδ : 0 ≤ δ := sub_nonneg.mpr hfv_le
  refine ⟨a • x₁ + b • x₂, hCconv hx₁ hx₂ ha hb hab,
    a • d₁ + b • d₂, hDconv hd₁ hd₂ ha hb hab,
    a • v₁ + b • v₂, hf.convex_effectiveDomain hv₁ hv₂ ha hb hab,
    δ + a * η₁ + b * η₂, by positivity, ?_⟩
  ext
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_sub, smul_add]; abel
  · simp only [Prod.smul_mk, Prod.mk_add_mk, map_add, map_smul, smul_sub, smul_add]; abel
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, δ]; ring

/-- Convexity of the conic hull $\mathbb{R}_+\mathcal{F}$ in $X \times Y \times \mathbb{R}$. -/
theorem convex_smul_Ici_primalSetF {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D) (hf : IsProperConvex f) :
    Convex ℝ (Set.Ici (0 : ℝ) • primalSetF A C D f) :=
  convex_smul_Ici (convex_primalSetF hCconv hDconv hf)

/-- Closure of $\mathbb{R}_+\mathcal{F}$ under nonnegative scalar multiplication. -/
theorem smul_mem_smul_Ici_primalSetF {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    {c : ℝ} (hc : 0 ≤ c) {p : X × Y × ℝ} (hp : p ∈ Set.Ici (0 : ℝ) • primalSetF A C D f) :
    c • p ∈ Set.Ici (0 : ℝ) • primalSetF A C D f := by
  rw [Set.mem_smul] at hp ⊢
  rcases hp with ⟨t, ht, q, hq, rfl⟩
  exact ⟨c * t, mul_nonneg hc ht, q, hq, mul_smul c t q⟩

private lemma farkasPrimal_iff_notMem_smul_Ici_primalSetF {A : X →L[ℝ] Y} {C : Set X}
    {D : Set Y} {f : X → EReal} (hf_bot : ∀ v, f v ≠ ⊥) :
    FarkasPrimal A C D f ↔
      ((0 : X), (0 : Y), (-1 : ℝ)) ∉ Set.Ici (0 : ℝ) • primalSetF A C D f := by
  rw [farkasPrimal_iff]
  constructor
  · intro hA hmem
    rw [Set.mem_smul] at hmem
    rcases hmem with ⟨θ, hθ, p, hp, hθp⟩
    rw [mem_primalSetF_iff_of_ne_bot hf_bot] at hp
    rcases hp with ⟨x, hxC, d, hdD, v, hv, η, hη, rfl⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hθp
    rcases hθp with ⟨hθx, hθy, hθr⟩
    have hθ_ne : θ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hθr; norm_num at hθr
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ hθ_ne.symm
    have hxv : x = v := sub_eq_zero.mp ((smul_eq_zero.mp hθx).resolve_left hθ_ne)
    have hAx : A x = d := sub_eq_zero.mp ((smul_eq_zero.mp hθy).resolve_left hθ_ne)
    subst hxv
    have hfx_nn : (0 : EReal) ≤ f x := hA x ⟨hxC, by rw [Set.mem_preimage, hAx]; exact hdD⟩
    rw [← EReal.coe_toReal (mem_effectiveDomain_iff.mp hv) (hf_bot x)] at hfx_nn
    have hfx_real : 0 ≤ (f x).toReal := EReal.coe_nonneg.mp hfx_nn
    linarith [mul_nonneg hθ_pos.le (by linarith : 0 ≤ (f x).toReal + η)]
  · intro hnot x ⟨hxC, hxD⟩
    by_contra hlt_not
    have hlt : f x < (0 : EReal) := lt_of_not_ge hlt_not
    have hx_top : f x ≠ ⊤ := ne_of_lt (hlt.trans (EReal.coe_lt_top 0))
    rw [← EReal.coe_toReal hx_top (hf_bot x)] at hlt
    have hfx_neg : (f x).toReal < 0 := EReal.coe_lt_coe_iff.mp hlt
    have hp : ((0 : X), (0 : Y), (f x).toReal) ∈ primalSetF A C D f := by
      rw [mem_primalSetF_iff_of_ne_bot hf_bot]
      exact ⟨x, hxC, A x, hxD, x, mem_effectiveDomain_iff.mpr hx_top, 0, le_rfl, by simp⟩
    let θ : ℝ := -1 / (f x).toReal
    have hθ_pos : 0 < θ := div_pos_of_neg_of_neg (by norm_num) hfx_neg
    refine hnot (Set.mem_smul.mpr ⟨θ, hθ_pos.le, ((0 : X), (0 : Y), (f x).toReal), hp, ?_⟩)
    ext <;> simp [θ, div_mul_cancel₀ _ hfx_neg.ne]

end PrimalGeometry

/-! ### First primal characterization of Farkas' lemma -/

section FirstCharacterization

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- First primal closedness characterization of Farkas' lemma (implication form): for proper
convex $f$ and nonempty convex subsets $C \subseteq X$ and $D \subseteq Y$, the implication
$(\mathcal{A}) \implies (\mathcal{B})$ holds if and only if $\mathbb{R}_+\mathcal{F}$ is closed
regarding $\{(0_X, 0_Y, -1)\}$. -/
theorem farkasPrimal_imp_farkasDual_iff_primalSetF
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : IsProperConvex f) (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hDne : D.Nonempty) (hDconv : Convex ℝ D) :
    (FarkasPrimal A C D f → FarkasDual A C D f) ↔
      (Set.Ici (0 : ℝ) • primalSetF A C D f).IsClosedRegarding
        {((0 : X), (0 : Y), (-1 : ℝ))} := by
  constructor
  · intro himp
    rw [Set.isClosedRegarding_singleton_iff]
    intro hcl
    by_contra hnot
    have hA := (farkasPrimal_iff_notMem_smul_Ici_primalSetF hf.ne_bot).mpr hnot
    obtain ⟨u', y', hlin⟩ := exists_linear_le_of_farkasDual (himp hA)
    let Eξ : Set (X × Y × ℝ) := {p | -u' p.1 - y' p.2.1 ≤ p.2.2}
    have hEξ_cl : IsClosed Eξ :=
      isClosed_le (((u'.continuous.comp continuous_fst).neg).sub
        (y'.continuous.comp (continuous_fst.comp continuous_snd))) continuous_snd.snd
    have hsub_cone : Set.Ici (0 : ℝ) • primalSetF A C D f ⊆ Eξ := by
      intro z hz
      rw [Set.mem_smul] at hz
      rcases hz with ⟨θ, hθ, p, hp, rfl⟩
      rw [mem_primalSetF_iff_of_ne_bot hf.ne_bot] at hp
      rcases hp with ⟨x, hxC, d, hdD, v, hv, η, hη, rfl⟩
      have hle := (hlin x hxC d hdD v (mem_effectiveDomain_iff.mp hv)).2
      change -u' (θ • (x - v)) - y' (θ • (A x - d)) ≤ θ * ((f v).toReal + η)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hθ_nn : 0 ≤ θ := hθ
      nlinarith
    have hmem_Eξ : ((0 : X), (0 : Y), (-1 : ℝ)) ∈ Eξ :=
      (hEξ_cl.closure_subset_iff.mpr hsub_cone) hcl
    change -u' 0 - y' 0 ≤ (-1 : ℝ) at hmem_Eξ
    rw [map_zero, map_zero] at hmem_Eξ
    linarith
  · intro hcl hA
    have hnot := (farkasPrimal_iff_notMem_smul_Ici_primalSetF hf.ne_bot).mp hA
    have hnot_cl :
        ((0 : X), (0 : Y), (-1 : ℝ)) ∉ closure (Set.Ici (0 : ℝ) • primalSetF A C D f) :=
      fun hmem_cl ↦ hnot ((Set.isClosedRegarding_singleton_iff.mp hcl) hmem_cl)
    let K : Set (X × Y × ℝ) := closure (Set.Ici (0 : ℝ) • primalSetF A C D f)
    have hK_conv : Convex ℝ K := (convex_smul_Ici_primalSetF hCconv hDconv hf).closure
    obtain ⟨Φ, α, hK_lt, hα_lt⟩ :=
      geometric_hahn_banach_closed_point hK_conv isClosed_closure hnot_cl
    rcases nonempty_primalSetF hCne hDne hf with ⟨p₀, hp₀⟩
    have h0_mem : (0 : X × Y × ℝ) ∈ K :=
      subset_closure (Set.mem_smul.mpr ⟨0, Set.mem_Ici.mpr le_rfl, p₀, hp₀, zero_smul ℝ p₀⟩)
    have hα_pos : 0 < α := by
      have h := hK_lt 0 h0_mem
      rwa [map_zero] at h
    let x' : WeakDual ℝ X :=
      StrongDual.toWeakDual (Φ.comp (ContinuousLinearMap.inl ℝ X (Y × ℝ)))
    let μ : WeakDual ℝ Y :=
      StrongDual.toWeakDual
        (Φ.comp ((ContinuousLinearMap.inr ℝ X (Y × ℝ)).comp (ContinuousLinearMap.inl ℝ Y ℝ)))
    let s : ℝ := Φ (0, 0, 1)
    have hΦ_apply : ∀ (u : X) (y : Y) (r : ℝ), Φ (u, y, r) = x' u + μ y + s * r := by
      intro u y r
      have hdecomp : ((u, y, r) : X × Y × ℝ) =
          (u, 0, 0) + (0, y, 0) + r • ((0 : X), (0 : Y), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_add, map_smul, smul_eq_mul, mul_comm r s]
      rfl
    have hs_neg : s < 0 := by
      rw [hΦ_apply] at hα_lt
      simp only [map_zero, zero_add, mul_neg, mul_one] at hα_lt
      linarith
    have hle_F : ∀ p ∈ primalSetF A C D f, Φ p ≤ 0 :=
      nonpos_of_closure_smul_Ici_lt Φ hα_pos hK_lt
    let t : ℝ := (-s)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (neg_pos.mpr hs_neg)
    have hts : t * s = -1 := by
      dsimp only [t]
      calc
        (-s)⁻¹ * s = -((-s)⁻¹ * (-s)) := by ring
        _ = -1 := by rw [inv_mul_cancel₀ (neg_pos.mpr hs_neg).ne']
    let u' : WeakDual ℝ X := (-t) • x'
    let v' : WeakDual ℝ X := t • (x' + A.weakDualMap μ)
    let y' : WeakDual ℝ Y := (-t) • μ
    have heq : u' + v' = -A.weakDualMap y' := by
      dsimp only [u', v', y']
      rw [smul_add, ← add_assoc, neg_smul, neg_add_cancel, zero_add, map_smul, neg_smul, neg_neg]
    refine farkasDual_of_forall_le hf hCne hDne heq fun x hxC v hv d hdD ↦ ?_
    have hp : (x - v, A x - d, (f v).toReal) ∈ primalSetF A C D f := by
      rw [mem_primalSetF_iff_of_ne_bot hf.ne_bot]
      exact ⟨x, hxC, d, hdD, v, hv, 0, le_rfl, by simp⟩
    have hΦp : x' (x - v) + μ (A x - d) + s * (f v).toReal ≤ 0 := by
      simpa [hΦ_apply] using hle_F _ hp
    have hmul : t * (x' (x - v) + μ (A x - d) + s * (f v).toReal) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le hΦp
    rw [map_sub, map_sub] at hmul
    have hcalc : (u' v - (f v).toReal) + v' x + y' d =
        t * (x' x - x' v + (μ (A x) - μ d) + s * (f v).toReal) := by
      change ((-t) * x' v - (f v).toReal) + t * (x' x + A.weakDualMap μ x) + (-t) * μ d = _
      rw [ContinuousLinearMap.weakDualMap_apply]
      linear_combination -(f v).toReal * hts
    linarith

/-- First primal closedness characterization of Farkas' lemma (equivalence form): for proper
convex $f$ and nonempty convex subsets $C \subseteq X$ and $D \subseteq Y$, the equivalence
$(\mathcal{A}) \iff (\mathcal{B})$ holds if and only if $\mathbb{R}_+\mathcal{F}$ is closed
regarding $\{(0_X, 0_Y, -1)\}$. -/
theorem farkasPrimal_iff_farkasDual_iff_primalSetF
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : IsProperConvex f) (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hDne : D.Nonempty) (hDconv : Convex ℝ D) :
    (FarkasPrimal A C D f ↔ FarkasDual A C D f) ↔
      (Set.Ici (0 : ℝ) • primalSetF A C D f).IsClosedRegarding
        {((0 : X), (0 : Y), (-1 : ℝ))} := by
  have heq : (FarkasPrimal A C D f ↔ FarkasDual A C D f) ↔
      (FarkasPrimal A C D f → FarkasDual A C D f) :=
    ⟨fun h ↦ h.mp, fun h ↦ ⟨h, farkasDual_imp_farkasPrimal⟩⟩
  rw [heq]
  exact farkasPrimal_imp_farkasDual_iff_primalSetF hf hCne hCconv hDne hDconv

end FirstCharacterization

end Papers.arxiv_2503_04226
