module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2507_00399.Defs
public import Papers.arxiv_2507_00399.WalkingDancing

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Finite-Group Random Walk Examples and Discrete Torus Classification

Explicit character identifications, Fourier transforms, phase subgroups $\Omega(p)$, walk subgroups
$G_p$, dance functions $\Theta_p$, spectral radii, quantitative local limit theorems,
total-variation convergence bounds, and the 24-cell discrete torus classification table for
finite-group random walks in `arXiv:2507.00399v1`, proved under standard Lean axioms.

## Main declarations
* `zmodDualEquiv`, `zmodProdDualEquiv`: canonical Pontryagin dual identifications on `ZMod N` and
  `ZMod M × ZMod N`.
* `clockWalkPMF`: the 12-hour clock walk on `ZMod 12` (`p(-1) = p(2) = 1/2`), together with its
  Fourier transform, `Ω(p) = {0, 4, 8}`, `G_p = 3ℤ₁₂`, spectral radius `1 / √2`, dance function,
  local limit bound, irreducibility, and period `3`.
* `zmod9TwoPointPMF`, `zmod9Walk13`, `zmod9Walk14`, `zmod9Walk03`: two-point walks on `ZMod 9`,
  general `gcd(a - b, 9) ∈ {1, 3}` dichotomy, and the three concrete sub-examples.
* `torus4x6TwoPointPMF`, `discreteTorusTableSubgroup`, `coprimeTorusTwoPointPMF`,
  `goodTorusWalkPMF`: two-point walks on `ZMod 4 × ZMod 6`, phase congruence characterization,
  complete 24-case Table 1 classification, impossibility of simultaneous irreducibility and
  aperiodicity on `ZMod 4 × ZMod 6` vs. coprime tori `ZMod k × ZMod l`, and the period-`2` walk.

## Source correspondence
* `arXiv:2507.00399v1`, Section 1 (`\label{ex:Intro}`, lines 185–247 & 280–282) and Section 5
  (`\label{eq:Example1}`, Table 1 `\label{tab:DiscreteTorus}`,
  lines 1425–1693).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2507_00399
open Filter MeasureTheory Multiplicative ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory NNReal Pointwise

/-! ### Internal Finite-Group, Two-Point PMF & Trigonometric Helpers -/
section Helpers
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
local notation "Ĝ" => PontryaginDual (Multiplicative G)

private lemma sSup_fourierCompl_eq_of_isGreatest [Finite G] [DiscreteTopology G] {p : PMF G}
    {r : ℝ} (hmem : ∃ ξ : Ĝ, ξ ∉ omegaSubgroup p ∧ ‖fourierTransform p ξ‖ = r)
    (hle : ∀ ξ : Ĝ, ξ ∉ omegaSubgroup p → ‖fourierTransform p ξ‖ ≤ r) :
    sSup ((fun ξ : Ĝ ↦ ‖fourierTransform p ξ‖) '' (omegaSubgroup p : Set Ĝ)ᶜ) = r := by
  have : CompactSpace (Multiplicative G) := Finite.compactSpace
  have : Finite Ĝ := Nat.finite_of_card_ne_zero
    ((card_pontryaginDual_eq G).trans_ne (Nat.card_pos (α := G)).ne')
  obtain ⟨ξ₀, hξ₀, hr⟩ := hmem
  refine le_antisymm (csSup_le ⟨r, ⟨ξ₀, hξ₀, hr⟩⟩ ?_)
    (hr ▸ le_csSup (Set.toFinite _).bddAbove ⟨ξ₀, hξ₀, rfl⟩)
  rintro _ ⟨ξ, hξ, rfl⟩; exact hle ξ hξ

section FiniteAbelianHelpers
variable [Finite G] [DiscreteTopology G]

private lemma danceFn_eq_ite_card_omegaSubgroup {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support)
    (n : ℕ) (x : G) [Decidable (x - n • x₀ ∈ walkSubgroup p)] :
    danceFn p n x =
      if x - n • x₀ ∈ walkSubgroup p then (Nat.card (omegaSubgroup p) : ℝ) else 0 := by
  have : AddGroup.FG G := AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
  have htor : Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) =
      Nat.card (omegaSubgroup p) := by
    have htop : AddCommGroup.torsion (G ⧸ walkSubgroup p) = ⊤ :=
      eq_top_iff.mpr fun q _ ↦ isOfFinAddOrder_of_finite q
    rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, ← card_omegaSubgroup_eq_quotient_card p]
  rw [danceFn_eq_indicator hx₀, htor]
  by_cases h : x - n • x₀ ∈ walkSubgroup p
  · rw [Set.indicator_of_mem h, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

private lemma convPow_sub_danceFn_div_card_le_of_bound (p : PMF G) {ρ : ℝ}
    (hbd : ∀ ξ : Ĝ, ξ ∉ omegaSubgroup p → ‖fourierTransform p ξ‖ ≤ ρ) (n : ℕ) (x : G) :
    |(convPow p n x).toReal - danceFn p n x / (Nat.card G : ℝ)| ≤
      (1 - 1 / (Nat.card (walkSubgroup p) : ℝ)) * ρ ^ n := by
  classical
  have : CompactSpace (Multiplicative G) := Finite.compactSpace
  let f : Ĝ → ℂ := fun ξ ↦ fourierTransform p ξ ^ n * charEval ξ (-x)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ omegaSubgroup p) f).symm
  have homega : ∑ ξ ∈ Finset.univ.filter (· ∈ omegaSubgroup p), f ξ = (danceFn p n x : ℂ) :=
    (Finset.sum_subtype _ (fun ξ ↦ Finset.mem_filter_univ ξ) f).trans
      (ofReal_danceFn_eq_sum p n x).symm
  have hdiff : (((convPow p n x).toReal - danceFn p n x / (Nat.card G : ℝ) : ℝ) : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ ξ ∈ Finset.univ.filter (· ∉ omegaSubgroup p), f ξ := by
    push_cast; rw [convPow_toReal_eq_sum_pontryaginDual p n x, hsplit, homega, mul_add,
      div_eq_inv_mul, add_sub_cancel_left]
  let s := Finset.univ.filter fun ξ : Ĝ ↦ ξ ∉ omegaSubgroup p
  have hpt (ξ : Ĝ) (hξ : ξ ∈ s) : ‖f ξ‖ ≤ ρ ^ n := by
    dsimp [f]; rw [norm_mul, norm_pow, norm_charEval, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd ξ (Finset.mem_filter.mp hξ).2) n
  have hsum_le : ‖∑ ξ ∈ s, f ξ‖ ≤ (s.card : ℝ) * ρ ^ n :=
    (norm_sum_le s f).trans ((Finset.sum_le_sum hpt).trans_eq (by simp [nsmul_eq_mul]))
  have hcard_in : (Finset.univ.filter fun ξ : Ĝ ↦ ξ ∈ omegaSubgroup p).card =
      Nat.card (omegaSubgroup p) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter fun ξ : Ĝ ↦ ξ ∈ omegaSubgroup p) (fun ξ ↦ Finset.mem_filter_univ ξ)]
  have hcard_tot : (Finset.univ.filter fun ξ : Ĝ ↦ ξ ∈ omegaSubgroup p).card + s.card =
      Nat.card G := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_pontryaginDual_eq G]
  have hmul : (Nat.card (omegaSubgroup p) : ℝ) * (Nat.card (walkSubgroup p) : ℝ) = Nat.card G := by
    exact_mod_cast card_omegaSubgroup_mul_card_walkSubgroup p
  have hcardG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hcardO_ne : (Nat.card (omegaSubgroup p) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := omegaSubgroup p)).ne'
  have hcardW_ne : (Nat.card (walkSubgroup p) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := walkSubgroup p)).ne'
  have hratio : (Nat.card G : ℝ)⁻¹ * (s.card : ℝ) = 1 - 1 / (Nat.card (walkSubgroup p) : ℝ) := by
    have : (Nat.card (omegaSubgroup p) : ℝ) + (s.card : ℝ) = Nat.card G := by
      exact_mod_cast hcard_in ▸ hcard_tot
    rw [show (s.card : ℝ) = (Nat.card G : ℝ) - (Nat.card (omegaSubgroup p) : ℝ) by linarith, ← hmul]
    field_simp [hcardO_ne, hcardW_ne]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcardG_pos.le)).trans_eq
    (by rw [← mul_assoc, hratio])

private lemma convPow_sub_danceFn_div_card_le_sharp (p : PMF G) (n : ℕ) (x : G) :
    |(convPow p n x).toReal - danceFn p n x / (Nat.card G : ℝ)| ≤
      (1 - 1 / (Nat.card (walkSubgroup p) : ℝ)) * finiteSpectralRadius p ^ n :=
  convPow_sub_danceFn_div_card_le_of_bound p
    (fun _ hξ ↦ norm_fourierTransform_le_finiteSpectralRadius_of_notMem p hξ) n x

private lemma convPow_sub_danceFn_div_card_le_sSup (p : PMF G) (n : ℕ) (x : G) :
    |(convPow p n x).toReal - danceFn p n x / (Nat.card G : ℝ)| ≤
      (1 - 1 / (Nat.card (walkSubgroup p) : ℝ)) *
        sSup ((fun ξ : Ĝ ↦ ‖fourierTransform p ξ‖) '' (omegaSubgroup p : Set Ĝ)ᶜ) ^ n :=
  finiteSpectralRadius_def p ▸ convPow_sub_danceFn_div_card_le_sharp p n x

private lemma pmfTvNorm_convPow_translate_uniform_le_of_bound {p : PMF G} {x₀ : G}
    (hx₀ : x₀ ∈ p.support) {ρ : ℝ}
    (hbd : ∀ ξ : Ĝ, ξ ∉ omegaSubgroup p → ‖fourierTransform p ξ‖ ≤ ρ) (n : ℕ) :
    pmfTvNorm (convPow p n) (translatePMF (n • x₀) (uniformOnAddSubgroup (walkSubgroup p))) ≤
      (((Nat.card (walkSubgroup p) : ℝ) - 1) / 2) * ρ ^ n := by
  classical
  have : AddGroup.FG G := AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
  cases nonempty_fintype G
  let q := translatePMF (n • x₀) (uniformOnAddSubgroup (walkSubgroup p))
  let d : G → ℝ := fun x ↦ |(convPow p n x).toReal - (q x).toReal|
  let C : Finset G := Finset.univ.filter fun x : G ↦ x - n • x₀ ∈ walkSubgroup p
  have hzero (x : G) (hx : x ∉ C) : d x = 0 := by
    have hx' : x - n • x₀ ∉ walkSubgroup p := fun hm ↦
      hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    have hp0 : convPow p n x = 0 := convPow_eq_zero_of_danceFn_eq_zero
      (by rw [danceFn_eq_indicator hx₀, Set.indicator_of_notMem hx'])
    dsimp [d, q]; rw [hp0, translatePMF_apply, toReal_uniformOnAddSubgroup_apply,
      ite_eq_right_iff.mpr fun hm ↦ absurd hm hx']; simp
  have hmul : (Nat.card G : ℝ) =
      (Nat.card (omegaSubgroup p) : ℝ) * (Nat.card (walkSubgroup p) : ℝ) := by
    exact_mod_cast (card_omegaSubgroup_mul_card_walkSubgroup p).symm
  have hO_ne : (Nat.card (omegaSubgroup p) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := omegaSubgroup p)).ne'
  have hpt (x : G) (hx : x ∈ C) :
      d x ≤ (1 - 1 / (Nat.card (walkSubgroup p) : ℝ)) * ρ ^ n := by
    have hm : x - n • x₀ ∈ walkSubgroup p := (Finset.mem_filter.mp hx).2
    have hq : (q x).toReal = danceFn p n x / (Nat.card G : ℝ) := by
      dsimp [q]; rw [translatePMF_apply, toReal_uniformOnAddSubgroup_apply,
        danceFn_eq_ite_card_omegaSubgroup hx₀, ite_eq_left_iff.mpr fun h ↦ absurd hm h,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h, hmul]; field_simp [hO_ne]
    dsimp [d]; rw [hq]; exact convPow_sub_danceFn_div_card_le_of_bound p hbd n x
  have hCcard : C.card = Nat.card (walkSubgroup p) := by
    cases nonempty_fintype (walkSubgroup p)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; symm
    exact Finset.card_bij (fun (h : walkSubgroup p) _ ↦ (h.1 + n • x₀ : G))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (add_right_cancel heq))
      (fun x hx ↦ ⟨⟨x - n • x₀, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _,
        sub_add_cancel _ _⟩)
  have hW_ne : (Nat.card (walkSubgroup p) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := walkSubgroup p)).ne'
  rw [pmfTvNorm_def, tsum_fintype]
  have hsum_eq : ∑ x : G, d x = ∑ x ∈ C, d x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : G ↦ x - n • x₀ ∈ walkSubgroup p) d]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : G ↦ x - n • x₀ ∉ walkSubgroup p), d x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hzero x fun hC ↦ (Finset.mem_filter.mp hx).2
        (Finset.mem_filter.mp hC).2
    change ∑ x ∈ C, d x + _ = _; rw [h2, add_zero]
  change (1 / 2 : ℝ) * ∑ x : G, d x ≤ _; rw [hsum_eq]
  have hsum_le : ∑ x ∈ C, d x ≤
      (Nat.card (walkSubgroup p) : ℝ) * ((1 - 1 / (Nat.card (walkSubgroup p) : ℝ)) * ρ ^ n) :=
    (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, hCcard, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hW_ne])

private lemma pmfTvNorm_convPow_translate_uniform_le {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support)
    (n : ℕ) :
    pmfTvNorm (convPow p n) (translatePMF (n • x₀) (uniformOnAddSubgroup (walkSubgroup p))) ≤
      (((Nat.card (walkSubgroup p) : ℝ) - 1) / 2) * finiteSpectralRadius p ^ n :=
  pmfTvNorm_convPow_translate_uniform_le_of_bound hx₀
    (fun _ hξ ↦ norm_fourierTransform_le_finiteSpectralRadius_of_notMem p hξ) n

private lemma pmfTvNorm_convPow_translate_uniform_le_sSup {p : PMF G} {x₀ : G}
    (hx₀ : x₀ ∈ p.support) (n : ℕ) :
    pmfTvNorm (convPow p n) (translatePMF (n • x₀) (uniformOnAddSubgroup (walkSubgroup p))) ≤
      (((Nat.card (walkSubgroup p) : ℝ) - 1) / 2) *
        sSup ((fun ξ : Ĝ ↦ ‖fourierTransform p ξ‖) '' (omegaSubgroup p : Set Ĝ)ᶜ) ^ n :=
  finiteSpectralRadius_def p ▸ pmfTvNorm_convPow_translate_uniform_le hx₀ n

private lemma isIrreducible_of_forall_exists_nsmul_mem {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support)
    (hgen : ∀ x : G, ∃ k : ℕ, x - k • x₀ ∈ walkSubgroup p) : IsIrreducible p := by
  have hposW : (0 : ℝ) < Nat.card (walkSubgroup p) := Nat.cast_pos.mpr Nat.card_pos
  have htend : Tendsto (fun n : ℕ ↦ finiteSpectralRadius p ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (finiteSpectralRadius_nonneg p)
      (finiteSpectralRadius_lt_one p)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * Nat.card (walkSubgroup p)))))
  have hord : Nat.card G • x₀ = 0 := by
    cases nonempty_fintype G; rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  rw [isIrreducible_iff]; intro x
  obtain ⟨k, hk⟩ := hgen x
  let n : ℕ := (M + 1) * Nat.card G + k
  have hn_pos : 0 < n := Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos M) Nat.card_pos) k
  have hn_ge : M ≤ n :=
    (Nat.le_succ M).trans ((Nat.le_mul_of_pos_right _ Nat.card_pos).trans (Nat.le_add_right _ k))
  have hmem : x - n • x₀ ∈ walkSubgroup p := by simpa [n, add_nsmul, mul_nsmul', hord] using hk
  have hlt : finiteSpectralRadius p ^ n < 1 / (2 * (Nat.card (walkSubgroup p) : ℝ)) := hM n hn_ge
  have hbd := convPow_sub_indicator_div_card_walkSubgroup_le hx₀ n x
  rw [Set.indicator_of_mem hmem] at hbd
  have hreal_pos : 0 < (convPow p n x).toReal := by
    have h1 := neg_le_of_abs_le hbd
    have : 1 / (2 * (Nat.card (walkSubgroup p) : ℝ)) < 1 / (Nat.card (walkSubgroup p) : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hposW]; linarith
    linarith
  exact ⟨n, hn_pos, (ENNReal.toReal_pos_iff.mp hreal_pos).1⟩

private lemma isIrreducible_and_isAperiodic_of_walkSubgroup_eq_top {p : PMF G}
    (htop : walkSubgroup p = ⊤) : IsIrreducible p ∧ IsAperiodic p := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hirr : IsIrreducible p :=
    isIrreducible_of_forall_exists_nsmul_mem hx₀ fun _ ↦ ⟨0, by simp [htop]⟩
  have hbot : omegaSubgroup p = ⊥ := eq_bot_iff.mpr fun ξ hξ ↦ Subgroup.mem_bot.mpr <|
    PontryaginDual.ext fun g ↦ by
      have h1 := (mem_omegaSubgroup_iff_forall_walkSubgroup p ξ).mp hξ g.toAdd (by simp [htop])
      rw [charEval_def] at h1; rw [← ofAdd_toAdd g]; exact Subtype.ext h1
  have : AddGroup.FG G := AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
  have hper : walkPeriod p = 1 := by
    rw [← card_omegaSubgroup_eq_walkPeriod_of_isIrreducible hirr, hbot]; exact Nat.card_unique
  exact ⟨hirr, (isAperiodic_iff p).mpr hper⟩
end FiniteAbelianHelpers

/-! ### Internal Cyclic Subgroup, Two-Point PMF & Circle Norm Helpers -/
omit [TopologicalSpace G] in
private lemma mem_zmultiples_iff_exists_fin {g : G} (n : ℕ) [NeZero n] (hn : n • g = 0) (x : G) :
    x ∈ AddSubgroup.zmultiples g ↔ ∃ k : Fin n, k.val • g = x := by
  constructor
  · rintro ⟨m, rfl⟩
    have hpos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hdiv : m = m % n + n * (m / n) := (Int.emod_add_mul_ediv m n).symm
    have hm : m • g = (m % n) • g := by
      conv_lhs => rw [hdiv]
      rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hn, zsmul_zero, add_zero]
    have h0 : 0 ≤ m % n := Int.emod_nonneg m hpos.ne'
    refine ⟨⟨(m % n).toNat, by have := Int.emod_lt_of_pos m hpos; omega⟩, ?_⟩
    dsimp only; rw [hm, ← natCast_zsmul, Int.toNat_of_nonneg h0]
  · rintro ⟨k, rfl⟩; exact ⟨k.val, natCast_zsmul g k.val⟩

private def mkTwoPointPMF {α : Type*} [DecidableEq α] (q₁ q₂ : ℝ) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ : α) : PMF α :=
  ⟨fun x ↦ (if x = p₁ then ENNReal.ofReal q₁ else 0) + (if x = p₂ then ENNReal.ofReal q₂ else 0),
    by
      have hsum := (hasSum_ite_eq p₁ (ENNReal.ofReal q₁)).add
        (hasSum_ite_eq p₂ (ENNReal.ofReal q₂))
      rwa [← ENNReal.ofReal_add hq₁ hq₂, hq, ENNReal.ofReal_one] at hsum⟩
private lemma mkTwoPointPMF_apply {α : Type*} [DecidableEq α] (q₁ q₂ : ℝ) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) (p₁ p₂ x : α) :
    mkTwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂ x =
      (if x = p₁ then ENNReal.ofReal q₁ else 0) + (if x = p₂ then ENNReal.ofReal q₂ else 0) := rfl
private lemma toReal_mkTwoPointPMF {α : Type*} [DecidableEq α] (q₁ q₂ : ℝ) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) (p₁ p₂ x : α) :
    (mkTwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂ x).toReal =
      (if x = p₁ then q₁ else 0) + (if x = p₂ then q₂ else 0) := by
  rw [mkTwoPointPMF_apply, ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  congr 1 <;> split_ifs <;> simp [hq₁, hq₂]
private lemma support_mkTwoPointPMF {α : Type*} [DecidableEq α] {q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1) (p₁ p₂ : α) :
    (mkTwoPointPMF q₁ q₂ hq₁.le hq₂.le hq p₁ p₂).support = {p₁, p₂} := by
  ext x; simp only [PMF.mem_support_iff, mkTwoPointPMF_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  by_cases h1 : x = p₁ <;> by_cases h2 : x = p₂ <;> simp [h1, h2, hq₁, hq₂]
private lemma fourierTransform_mkTwoPointPMF [DecidableEq G] {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) (p₁ p₂ : G) (ξ : Ĝ) :
    fourierTransform (mkTwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂) ξ =
      (q₁ : ℂ) * charEval ξ p₁ + (q₂ : ℂ) * charEval ξ p₂ := by
  rw [fourierTransform_def]
  have hfun : (fun x : G ↦ ((mkTwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂ x).toReal : ℂ) * charEval ξ x) =
      fun x : G ↦ (if x = p₁ then (q₁ : ℂ) * charEval ξ p₁ else 0) +
        (if x = p₂ then (q₂ : ℂ) * charEval ξ p₂ else 0) := funext fun x ↦ by
    rw [toReal_mkTwoPointPMF]; push_cast; rw [add_mul]
    congr 1 <;> split_ifs <;> simp [*]
  have hs₁ : Summable (fun x : G ↦ if x = p₁ then (q₁ : ℂ) * charEval ξ p₁ else 0) :=
    summable_of_ne_finset_zero (s := {p₁}) fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hx
  have hs₂ : Summable (fun x : G ↦ if x = p₂ then (q₂ : ℂ) * charEval ξ p₂ else 0) :=
    summable_of_ne_finset_zero (s := {p₂}) fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hx
  rw [hfun, Summable.tsum_add hs₁ hs₂, tsum_ite_eq, tsum_ite_eq]
omit [TopologicalSpace G] in
private lemma walkSubgroup_mkTwoPointPMF [DecidableEq G] {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ : G) :
    walkSubgroup (mkTwoPointPMF q₁ q₂ hq₁.le hq₂.le hq p₁ p₂) =
      AddSubgroup.zmultiples (p₁ - p₂) := by
  have hp₂ : p₂ ∈ (mkTwoPointPMF q₁ q₂ hq₁.le hq₂.le hq p₁ p₂).support := by
    rw [support_mkTwoPointPMF hq₁ hq₂ hq]; exact Or.inr rfl
  rw [walkSubgroup_eq_closure_sub hp₂, support_mkTwoPointPMF hq₁ hq₂ hq]
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_)
    ((AddSubgroup.zmultiples_le).mpr (AddSubgroup.subset_closure ⟨p₁, Or.inl rfl, rfl⟩))
  rintro _ ⟨x, rfl | rfl, rfl⟩
  · exact AddSubgroup.mem_zmultiples _
  · dsimp only; rw [sub_self]; exact zero_mem _
private lemma mem_omegaSubgroup_mkTwoPointPMF_iff [DecidableEq G] {q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1) (p₁ p₂ : G) (ξ : Ĝ) :
    ξ ∈ omegaSubgroup (mkTwoPointPMF q₁ q₂ hq₁.le hq₂.le hq p₁ p₂) ↔ charEval ξ (p₁ - p₂) = 1 := by
  rw [mem_omegaSubgroup_iff_forall_walkSubgroup, walkSubgroup_mkTwoPointPMF hq₁ hq₂ hq]
  refine ⟨fun h ↦ h _ (AddSubgroup.mem_zmultiples _), fun h y hy ↦ ?_⟩
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  rw [charEval_zsmul, h, one_zpow]
private lemma norm_half_add_circle_eq {u v : Circle} {θ : ℝ} (huv : u⁻¹ * v = Circle.exp θ) :
    ‖(1 / 2 : ℂ) * ((u : ℂ) + (v : ℂ))‖ = Real.sqrt (2 + 2 * Real.cos θ) / 2 := by
  have hfac : (u : ℂ) + (v : ℂ) = (u : ℂ) * (1 + (Circle.exp θ : ℂ)) := by
    rw [← huv, Circle.coe_mul, Circle.coe_inv, mul_add, mul_one, ← mul_assoc,
      mul_inv_cancel₀ (Circle.coe_ne_zero u), one_mul]
  have h1 : (1 : ℂ) + (Circle.exp θ : ℂ) =
      ((1 + Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I]; push_cast; ring
  have hnsq : Complex.normSq ((1 : ℂ) + (Circle.exp θ : ℂ)) = 2 + 2 * Real.cos θ := by
    rw [h1, Complex.normSq_add_mul_I]; linear_combination Real.cos_sq_add_sin_sq θ
  rw [hfac, ← mul_assoc, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
    Circle.norm_coe, mul_one, Complex.norm_def, hnsq]; ring
private lemma cos_two_pi_mul_div_le {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hmN : m < N) :
    Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) ≤ Real.cos (2 * Real.pi / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo0 : 0 ≤ 2 * Real.pi / (N : ℝ) := by positivity
  have haux {k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N) :
      Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) ≤ Real.cos (2 * Real.pi / (N : ℝ)) := by
    have hle : 2 * Real.pi / (N : ℝ) ≤ 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff_of_pos_right hNpos]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
    have hhi : 2 * Real.pi * (k : ℝ) / (N : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]; have : (2 : ℝ) * k ≤ N := by exact_mod_cast h2k
      nlinarith
    exact Real.strictAntiOn_cos.antitoneOn ⟨hlo0, hle.trans hhi⟩ ⟨hlo0.trans hle, hhi⟩ hle
  by_cases h2m : 2 * m ≤ N
  · exact haux hm1 h2m
  · have hm_eq : (m : ℝ) = (N : ℝ) - ((N - m : ℕ) : ℝ) := by
      have hR : (m : ℝ) + ((N - m : ℕ) : ℝ) = N := by exact_mod_cast (show m + (N - m) = N by omega)
      linarith
    have hsub : 2 * Real.pi * (m : ℝ) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi * ((N - m : ℕ) : ℝ) / (N : ℝ) := by
      rw [hm_eq]; field_simp [hNpos.ne']
    rw [hsub, Real.cos_two_pi_sub]; exact haux (by omega) (by omega)
end Helpers

/-! ### 1. Explicit Pontryagin Dual Identification for `ZMod N` & `ZMod M × ZMod N` -/
section ZModDual
private lemma bijective_of_injective_pontryaginDual {A : Type*} [AddCommGroup A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A]
    {f : A → Additive (PontryaginDual (Multiplicative A))} (hinj : Function.Injective f) :
    Function.Bijective f := by
  cases nonempty_fintype A
  have : CompactSpace (Multiplicative A) := Finite.compactSpace
  have hcard : Nat.card A = Nat.card (Additive (PontryaginDual (Multiplicative A))) :=
    (card_pontryaginDual_eq A).symm
  have : Finite (Additive (PontryaginDual (Multiplicative A))) :=
    Nat.finite_of_card_ne_zero (hcard ▸ (Nat.card_pos (α := A)).ne')
  cases nonempty_fintype (Additive (PontryaginDual (Multiplicative A)))
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hcard⟩
private def zmodToPontryaginDual (N : ℕ) [NeZero N] (ξ : ZMod N) :
    PontryaginDual (Multiplicative (ZMod N)) where
  toFun x := ZMod.toCircle (ξ * x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [toAdd_mul, mul_add, ZMod.toCircle.map_add_eq_mul]
  continuous_toFun := continuous_of_discreteTopology
private lemma zmodToPontryaginDual_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (fun ξ : ZMod N ↦ Additive.ofMul (zmodToPontryaginDual N ξ)) :=
  bijective_of_injective_pontryaginDual fun ξ₁ ξ₂ h ↦ by
    have h1 : ZMod.toCircle (ξ₁ * 1) = ZMod.toCircle (ξ₂ * 1) :=
      congrArg (fun χ ↦ χ (ofAdd 1)) (Additive.ofMul.injective h)
    rw [mul_one, mul_one] at h1; exact ZMod.injective_toCircle h1

/-- Canonical additive character isomorphism `ZMod N ≃+ Additive (PontryaginDual (ZMod N))`
sending `ξ` to `x ↦ e^{2πi ξ x / N}`. -/
def zmodDualEquiv (N : ℕ) [NeZero N] :
    ZMod N ≃+ Additive (PontryaginDual (Multiplicative (ZMod N))) :=
  { Equiv.ofBijective _ (zmodToPontryaginDual_bijective N) with
    map_add' := fun ξ₁ ξ₂ ↦ by
      change Additive.ofMul (zmodToPontryaginDual N (ξ₁ + ξ₂)) =
        Additive.ofMul (zmodToPontryaginDual N ξ₁) + Additive.ofMul (zmodToPontryaginDual N ξ₂)
      rw [← ofMul_mul]; refine congrArg Additive.ofMul (PontryaginDual.ext fun x ↦ ?_)
      change ZMod.toCircle ((ξ₁ + ξ₂) * x.toAdd) =
        ZMod.toCircle (ξ₁ * x.toAdd) * ZMod.toCircle (ξ₂ * x.toAdd)
      rw [add_mul, ZMod.toCircle.map_add_eq_mul] }
/-- Evaluation of `Additive.toMul (zmodDualEquiv N ξ)` in terms of `ZMod.toCircle (ξ * x)`. -/
theorem toMul_zmodDualEquiv_eq_toCircle (N : ℕ) [NeZero N] (ξ x : ZMod N) :
    Additive.toMul (zmodDualEquiv N ξ) (ofAdd x) = ZMod.toCircle (ξ * x) := by rfl
/-- Evaluation of `Additive.toMul (zmodDualEquiv N ξ)` at `x` equals
`Circle.exp (2 * π * ξ.val * x.val / N)`. -/
theorem toMul_zmodDualEquiv_apply (N : ℕ) [NeZero N] (ξ x : ZMod N) :
    Additive.toMul (zmodDualEquiv N ξ) (ofAdd x) =
      Circle.exp (2 * Real.pi * (ξ.val : ℝ) * (x.val : ℝ) / (N : ℝ)) := by
  apply Circle.ext
  have hcast : (((ξ.val * x.val : ℕ) : ZMod N)) = ξ * x := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [toMul_zmodDualEquiv_eq_toCircle, ← hcast, ZMod.toCircle_natCast, Circle.coe_exp]
  congr 1; push_cast; ring
@[simp] theorem charEval_zmodDualEquiv (N : ℕ) [NeZero N] (ξ x : ZMod N) :
    charEval (Additive.toMul (zmodDualEquiv N ξ)) x =
      (Circle.exp (2 * Real.pi * (ξ.val : ℝ) * (x.val : ℝ) / (N : ℝ)) : ℂ) := by
  rw [charEval_def, toMul_zmodDualEquiv_apply]
/-- Complex exponential form `e^{2πi ξ x / N}` of
`charEval (Additive.toMul (zmodDualEquiv N ξ)) x`. -/
theorem charEval_zmodDualEquiv_eq_exp (N : ℕ) [NeZero N] (ξ x : ZMod N) :
    charEval (Additive.toMul (zmodDualEquiv N ξ)) x =
      Complex.exp (2 * Real.pi * Complex.I * (ξ.val : ℂ) * (x.val : ℂ) / (N : ℂ)) := by
  rw [charEval_zmodDualEquiv, Circle.coe_exp]; congr 1; push_cast; ring
/-- Complex exponential form of `charEval` at an integer cast `(m : ZMod N)`. -/
theorem charEval_zmodDualEquiv_intCast (N : ℕ) [NeZero N] (ξ : ZMod N) (m : ℤ) :
    charEval (Additive.toMul (zmodDualEquiv N ξ)) (m : ZMod N) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ξ.val : ℂ) / (N : ℂ)) := by
  have hcast : (((m * (ξ.val : ℤ) : ℤ) : ZMod N)) = ξ * (m : ZMod N) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
  rw [charEval_def, toMul_zmodDualEquiv_eq_toCircle, ← hcast, ZMod.toCircle_intCast]
  congr 1; push_cast; ring
private lemma charEval_zmodDualEquiv_eq_one_iff (N : ℕ) [NeZero N] (ξ x : ZMod N) :
    charEval (Additive.toMul (zmodDualEquiv N ξ)) x = 1 ↔ ξ * x = 0 := by
  rw [charEval_def, toMul_zmodDualEquiv_eq_toCircle]
  refine ⟨fun h ↦ ZMod.injective_toCircle (Circle.ext (h.trans Circle.coe_one.symm) |>.trans
    ZMod.toCircle.map_zero_eq_one.symm), fun h ↦ by
      rw [h, ZMod.toCircle.map_zero_eq_one, Circle.coe_one]⟩
private lemma norm_fourierTransform_mkTwoPoint_half (N : ℕ) [NeZero N] (a b k : ZMod N) :
    ‖fourierTransform (mkTwoPointPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) a b)
      (Additive.toMul (zmodDualEquiv N k))‖ =
        Real.sqrt (2 + 2 * Real.cos (2 * Real.pi * ((k * (b - a)).val : ℝ) / (N : ℝ))) / 2 := by
  rw [fourierTransform_mkTwoPointPMF]
  have h1 : ((1 / 2 : ℝ) : ℂ) * charEval (Additive.toMul (zmodDualEquiv N k)) a +
      ((1 / 2 : ℝ) : ℂ) * charEval (Additive.toMul (zmodDualEquiv N k)) b =
      (1 / 2 : ℂ) * ((ZMod.toCircle (k * a) : ℂ) + (ZMod.toCircle (k * b) : ℂ)) := by
    rw [charEval_def, toMul_zmodDualEquiv_eq_toCircle, charEval_def,
      toMul_zmodDualEquiv_eq_toCircle]; push_cast; ring
  rw [h1]; refine norm_half_add_circle_eq ?_
  have hmul : ZMod.toCircle (k * a) * ZMod.toCircle (k * (b - a)) = ZMod.toCircle (k * b) := by
    rw [← ZMod.toCircle.map_add_eq_mul]; congr 1; ring
  rw [inv_mul_eq_iff_eq_mul.mpr hmul.symm, ZMod.toCircle_eq_circleExp]; congr 1; ring
private def zmodProdToPontryaginDual (M N : ℕ) [NeZero M] [NeZero N] (ξ : ZMod M × ZMod N) :
    PontryaginDual (Multiplicative (ZMod M × ZMod N)) where
  toFun x := ZMod.toCircle (ξ.1 * x.toAdd.1) * ZMod.toCircle (ξ.2 * x.toAdd.2)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, mul_add, ZMod.toCircle.map_add_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := continuous_of_discreteTopology
private lemma zmodProdToPontryaginDual_bijective (M N : ℕ) [NeZero M] [NeZero N] :
    Function.Bijective
      (fun ξ : ZMod M × ZMod N ↦ Additive.ofMul (zmodProdToPontryaginDual M N ξ)) :=
  bijective_of_injective_pontryaginDual fun ξ₁ ξ₂ h ↦ by
    have h' := Additive.ofMul.injective h
    have h1 : ZMod.toCircle (ξ₁.1 * 1) * ZMod.toCircle (ξ₁.2 * 0) =
        ZMod.toCircle (ξ₂.1 * 1) * ZMod.toCircle (ξ₂.2 * 0) :=
      congrArg (fun χ ↦ χ (ofAdd (1, 0))) h'
    have h2 : ZMod.toCircle (ξ₁.1 * 0) * ZMod.toCircle (ξ₁.2 * 1) =
        ZMod.toCircle (ξ₂.1 * 0) * ZMod.toCircle (ξ₂.2 * 1) :=
      congrArg (fun χ ↦ χ (ofAdd (0, 1))) h'
    simp only [mul_one, mul_zero, ZMod.toCircle.map_zero_eq_one] at h1 h2
    rw [one_mul, one_mul] at h2
    exact Prod.ext (ZMod.injective_toCircle h1) (ZMod.injective_toCircle h2)

/-- Canonical additive character isomorphism on `ZMod M × ZMod N` sending `(η, ζ)` to
`(x, y) ↦ e^{2πi η x / M} e^{2πi ζ y / N}`. -/
def zmodProdDualEquiv (M N : ℕ) [NeZero M] [NeZero N] :
    ZMod M × ZMod N ≃+ Additive (PontryaginDual (Multiplicative (ZMod M × ZMod N))) :=
  { Equiv.ofBijective _ (zmodProdToPontryaginDual_bijective M N) with
    map_add' := fun ξ₁ ξ₂ ↦ by
      change Additive.ofMul (zmodProdToPontryaginDual M N (ξ₁ + ξ₂)) =
        Additive.ofMul (zmodProdToPontryaginDual M N ξ₁) +
          Additive.ofMul (zmodProdToPontryaginDual M N ξ₂)
      rw [← ofMul_mul]; refine congrArg Additive.ofMul (PontryaginDual.ext fun x ↦ ?_)
      change ZMod.toCircle ((ξ₁ + ξ₂).1 * x.toAdd.1) * ZMod.toCircle ((ξ₁ + ξ₂).2 * x.toAdd.2) =
        (ZMod.toCircle (ξ₁.1 * x.toAdd.1) * ZMod.toCircle (ξ₁.2 * x.toAdd.2)) *
          (ZMod.toCircle (ξ₂.1 * x.toAdd.1) * ZMod.toCircle (ξ₂.2 * x.toAdd.2))
      simp only [Prod.fst_add, Prod.snd_add, add_mul, ZMod.toCircle.map_add_eq_mul]
      exact mul_mul_mul_comm _ _ _ _ }
/-- Evaluation of `Additive.toMul (zmodProdDualEquiv M N ξ)` factors as the product of coordinate
characters. -/
theorem toMul_zmodProdDualEquiv_apply (M N : ℕ) [NeZero M] [NeZero N] (ξ x : ZMod M × ZMod N) :
    Additive.toMul (zmodProdDualEquiv M N ξ) (ofAdd x) =
      Additive.toMul (zmodDualEquiv M ξ.1) (ofAdd x.1) *
        Additive.toMul (zmodDualEquiv N ξ.2) (ofAdd x.2) := by rfl
@[simp] theorem charEval_zmodProdDualEquiv (M N : ℕ) [NeZero M] [NeZero N]
    (ξ x : ZMod M × ZMod N) :
    charEval (Additive.toMul (zmodProdDualEquiv M N ξ)) x =
      charEval (Additive.toMul (zmodDualEquiv M ξ.1)) x.1 *
        charEval (Additive.toMul (zmodDualEquiv N ξ.2)) x.2 := by
  rw [charEval_def, charEval_def, charEval_def, toMul_zmodProdDualEquiv_apply, Circle.coe_mul]
end ZModDual

/-! ### 2. Introduction Example 1 & 2: Clock Walk on `ZMod 12` -/
section ClockWalk
/-- Driving measure `p` on `ZMod 12` with `p(-1) = 1/2`, `p(2) = 1/2`, and `0` elsewhere. -/
def clockWalkPMF : PMF (ZMod 12) :=
  mkTwoPointPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (-1) 2
private lemma clockWalkPMF_eq : clockWalkPMF =
    mkTwoPointPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (-1) 2 := rfl
@[simp] theorem clockWalkPMF_apply (x : ZMod 12) :
    clockWalkPMF x = if x = -1 ∨ x = 2 then (1 / 2 : ℝ≥0∞) else 0 := by
  rw [clockWalkPMF_eq, mkTwoPointPMF_apply]
  rcases eq_or_ne x (-1) with rfl | h1
  · simp [show (-1 : ZMod 12) ≠ 2 by decide]
  · rcases eq_or_ne x 2 with rfl | h2 <;> simp [*, show (2 : ZMod 12) ≠ -1 by decide]
@[simp] theorem support_clockWalkPMF : clockWalkPMF.support = {-1, 2} :=
  support_mkTwoPointPMF (by norm_num) (by norm_num) (by norm_num) (-1) 2
/-- Fourier transform `\widehat{p}(\xi) = \frac{1}{2}(e^{-2\pi i\xi/12} + e^{4\pi i\xi/12})` of
`clockWalkPMF`. -/
theorem fourierTransform_clockWalkPMF (ξ : ZMod 12) :
    fourierTransform clockWalkPMF (Additive.toMul (zmodDualEquiv 12 ξ)) =
      (1 / 2 : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (ξ.val : ℂ) / 12) +
        Complex.exp (4 * Real.pi * Complex.I * (ξ.val : ℂ) / 12)) := by
  rw [clockWalkPMF_eq, fourierTransform_mkTwoPointPMF,
    show (-1 : ZMod 12) = ((-1 : ℤ) : ZMod 12) by norm_num,
    show (2 : ZMod 12) = ((2 : ℤ) : ZMod 12) by norm_num,
    charEval_zmodDualEquiv_intCast, charEval_zmodDualEquiv_intCast]; push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (-1) * (ξ.val : ℂ) / 12 =
      -2 * (Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) / 12 by ring,
    show 2 * (Real.pi : ℂ) * Complex.I * 2 * (ξ.val : ℂ) / 12 =
      4 * (Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) / 12 by ring]; ring
/-- Factored Fourier transform `\widehat{p}(\xi) = \frac{e^{-\pi i\xi/6}}{2}(1 + e^{i\pi\xi/2})`. -/
theorem fourierTransform_clockWalkPMF_factored (ξ : ZMod 12) :
    fourierTransform clockWalkPMF (Additive.toMul (zmodDualEquiv 12 ξ)) =
      (Complex.exp (-Real.pi * Complex.I * (ξ.val : ℂ) / 6) / 2) *
        (1 + Complex.exp (Real.pi * Complex.I * (ξ.val : ℂ) / 2)) := by
  rw [fourierTransform_clockWalkPMF,
    show -2 * (Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) / 12 =
      -(Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) / 6 by ring,
    show 4 * (Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) / 12 =
      -(Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) / 6 +
        (Real.pi : ℂ) * Complex.I * (ξ.val : ℂ) / 2 by ring, Complex.exp_add]; ring
/-- The walk subgroup `G_p` of `clockWalkPMF` equals `3ℤ₁₂ = AddSubgroup.zmultiples 3`. -/
theorem walkSubgroup_clockWalkPMF :
    walkSubgroup clockWalkPMF = AddSubgroup.zmultiples (3 : ZMod 12) := by
  rw [clockWalkPMF_eq, walkSubgroup_mkTwoPointPMF (by norm_num) (by norm_num) (by norm_num),
    show (-1 : ZMod 12) - 2 = -3 by decide, AddSubgroup.zmultiples_neg]
private lemma mem_zmultiples_three_zmod12_iff (y : ZMod 12) :
    y ∈ AddSubgroup.zmultiples (3 : ZMod 12) ↔ y = 0 ∨ y = 3 ∨ y = 6 ∨ y = 9 := by
  rw [mem_zmultiples_iff_exists_fin 4 (by decide)]; revert y; decide
/-- The walk subgroup `G_p` of `clockWalkPMF` has cardinality `4`. -/
theorem card_walkSubgroup_clockWalkPMF : Nat.card (walkSubgroup clockWalkPMF) = 4 := by
  classical
  rw [walkSubgroup_clockWalkPMF, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype ({0, 3, 6, 9} : Finset (ZMod 12)) fun y ↦ by
      simp [mem_zmultiples_three_zmod12_iff]]; decide
/-- Under `zmodDualEquiv 12`, `\Omega(\mathrm{clockWalkPMF})` has underlying set `{0, 4, 8}`. -/
theorem coe_omegaSubgroup_clockWalkPMF_comap :
    (((omegaSubgroup clockWalkPMF).toAddSubgroup.comap (zmodDualEquiv 12).toAddMonoidHom :
      AddSubgroup (ZMod 12)) : Set (ZMod 12)) = {0, 4, 8} := by
  ext ξ
  change Additive.toMul (zmodDualEquiv 12 ξ) ∈ omegaSubgroup clockWalkPMF ↔
    ξ ∈ ({0, 4, 8} : Set (ZMod 12))
  rw [clockWalkPMF_eq, mem_omegaSubgroup_mkTwoPointPMF_iff (by norm_num) (by norm_num)
    (by norm_num), charEval_zmodDualEquiv_eq_one_iff, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert ξ; decide
/-- Under `zmodDualEquiv 12`, `\Omega(\mathrm{clockWalkPMF})` corresponds to `4ℤ₁₂`. -/
theorem omegaSubgroup_clockWalkPMF_comap :
    (omegaSubgroup clockWalkPMF).toAddSubgroup.comap (zmodDualEquiv 12).toAddMonoidHom =
      AddSubgroup.zmultiples (4 : ZMod 12) := by
  ext ξ
  have h1 : ξ ∈ (omegaSubgroup clockWalkPMF).toAddSubgroup.comap
      (zmodDualEquiv 12).toAddMonoidHom ↔ ξ = 0 ∨ ξ = 4 ∨ ξ = 8 := by
    change ξ ∈ (((omegaSubgroup clockWalkPMF).toAddSubgroup.comap
      (zmodDualEquiv 12).toAddMonoidHom : AddSubgroup (ZMod 12)) : Set (ZMod 12)) ↔ _
    rw [coe_omegaSubgroup_clockWalkPMF_comap]; simp
  rw [h1, mem_zmultiples_iff_exists_fin 3 (by decide)]; clear h1; revert ξ; decide
/-- The phase subgroup `\Omega(\mathrm{clockWalkPMF})` has cardinality `3`. -/
theorem card_omegaSubgroup_clockWalkPMF : Nat.card (omegaSubgroup clockWalkPMF) = 3 := by
  have hmul := card_omegaSubgroup_mul_card_walkSubgroup clockWalkPMF
  rw [card_walkSubgroup_clockWalkPMF, Nat.card_zmod] at hmul; omega
/-- Dance function `\Theta_p(n, x) = 3` if `x + n \in 3\mathbb{Z}_{12}` and `0` otherwise. -/
theorem danceFn_clockWalkPMF (n : ℕ) (x : ZMod 12) :
    danceFn clockWalkPMF n x =
      if x + (n : ZMod 12) ∈ AddSubgroup.zmultiples (3 : ZMod 12) then 3 else 0 := by
  classical
  rw [danceFn_eq_ite_card_omegaSubgroup (x₀ := -1) (by simp), card_omegaSubgroup_clockWalkPMF,
    walkSubgroup_clockWalkPMF, show x - n • (-1 : ZMod 12) = x + (n : ZMod 12) by
      simp [sub_eq_add_neg]]
  split_ifs <;> norm_num
/-- Divisibility form `\Theta_p(n, x) = 3` if `3 \mid x.val + n` and `0` otherwise. -/
theorem danceFn_clockWalkPMF_dvd (n : ℕ) (x : ZMod 12) :
    danceFn clockWalkPMF n x = if 3 ∣ x.val + n then 3 else 0 := by
  rw [danceFn_clockWalkPMF]
  have hdvd : ∀ y : ZMod 12, y ∈ AddSubgroup.zmultiples (3 : ZMod 12) ↔ 3 ∣ y.val := by
    intro y; rw [mem_zmultiples_three_zmod12_iff]; revert y; decide
  have heqv : x + (n : ZMod 12) ∈ AddSubgroup.zmultiples (3 : ZMod 12) ↔ 3 ∣ x.val + n := by
    rw [hdvd, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    conv_rhs => rw [← Nat.div_add_mod (x.val + n) 12]
    exact (Nat.dvd_add_right ⟨4 * ((x.val + n) / 12), by omega⟩).symm
  exact if_congr heqv rfl rfl
/-- Exact complement supremum `\max_{\xi \notin \Omega(p)} |\widehat{p}(\xi)| = 1 / \sqrt{2}` for
`clockWalkPMF`. -/
theorem sSup_norm_fourierTransform_compl_clockWalkPMF :
    sSup ((fun ξ ↦ ‖fourierTransform clockWalkPMF ξ‖) ''
      (omegaSubgroup clockWalkPMF : Set _)ᶜ) = 1 / Real.sqrt 2 := by
  have hnorm (ξ : ZMod 12) :
      ‖fourierTransform clockWalkPMF (Additive.toMul (zmodDualEquiv 12 ξ))‖ =
        Real.sqrt (2 + 2 * Real.cos (2 * Real.pi * ((ξ * 3).val : ℝ) / (12 : ℕ))) / 2 := by
    rw [clockWalkPMF_eq, norm_fourierTransform_mkTwoPoint_half,
      show (2 : ZMod 12) - (-1) = 3 by decide]
  have h3_all : ∀ ξ : ZMod 12, ¬ (ξ = 0 ∨ ξ = 4 ∨ ξ = 8) →
      (ξ * 3).val = 3 ∨ (ξ * 3).val = 6 ∨ (ξ * 3).val = 9 := by decide
  have hsqrt : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne', one_mul,
      Real.mul_self_sqrt (by norm_num)]
  refine sSup_fourierCompl_eq_of_isGreatest ⟨Additive.toMul (zmodDualEquiv 12 1), ?_, ?_⟩
    fun χ hχ ↦ ?_
  · intro h1
    have hmem : (1 : ZMod 12) ∈ (((omegaSubgroup clockWalkPMF).toAddSubgroup.comap
        (zmodDualEquiv 12).toAddMonoidHom : AddSubgroup (ZMod 12)) : Set (ZMod 12)) := h1
    rw [coe_omegaSubgroup_clockWalkPMF_comap] at hmem; revert hmem; decide
  · rw [hnorm, show ((1 : ZMod 12) * 3).val = 3 by decide]; push_cast
    rw [show 2 * Real.pi * 3 / 12 = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num [hsqrt]
  · obtain ⟨ξ, hξ⟩ := (zmodDualEquiv 12).surjective (Additive.ofMul χ)
    have hχeq : Additive.toMul (zmodDualEquiv 12 ξ) = χ := congrArg Additive.toMul hξ
    have hnot : ¬ (ξ = 0 ∨ ξ = 4 ∨ ξ = 8) := fun hm ↦ hχ <| by
      rw [← hχeq]; change ξ ∈ (((omegaSubgroup clockWalkPMF).toAddSubgroup.comap
        (zmodDualEquiv 12).toAddMonoidHom : AddSubgroup (ZMod 12)) : Set (ZMod 12))
      rw [coe_omegaSubgroup_clockWalkPMF_comap]; simpa using hm
    rw [← hχeq, hnorm]
    rcases h3_all ξ hnot with h3 | h3 | h3
    · rw [h3]; push_cast
      rw [show 2 * Real.pi * 3 / 12 = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num [hsqrt]
    · rw [h3]; push_cast; rw [show 2 * Real.pi * 6 / 12 = Real.pi by ring, Real.cos_pi,
        show 2 + 2 * (-1 : ℝ) = 0 by ring, Real.sqrt_zero, zero_div]; positivity
    · rw [h3]; push_cast; rw [show 2 * Real.pi * 9 / 12 = Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_pi]; norm_num [hsqrt]
/-- `finiteSpectralRadius clockWalkPMF = 1 / √2`. -/
theorem finiteSpectralRadius_clockWalkPMF :
    finiteSpectralRadius clockWalkPMF = 1 / Real.sqrt 2 := by
  rw [finiteSpectralRadius_def]; exact sSup_norm_fourierTransform_compl_clockWalkPMF
private lemma ite_three_div_twelve (n : ℕ) (x : ZMod 12) :
    (if x + (n : ZMod 12) ∈ AddSubgroup.zmultiples (3 : ZMod 12) then (3 : ℝ) else 0) / (12 : ℕ) =
      if x + (n : ZMod 12) ∈ AddSubgroup.zmultiples (3 : ZMod 12) then (1 / 4 : ℝ) else 0 := by
  split_ifs <;> norm_num
/-- Quantitative local limit bound `|p^{(n)}(x) - \frac{1}{4}\mathbf{1}_{3\mathbb{Z}_{12}}(x+n)|
\le \frac{3}{4} (1 / \sqrt{2})^n` for `clockWalkPMF`. -/
theorem convPow_clockWalkPMF_sub_le (n : ℕ) (x : ZMod 12) :
    |(convPow clockWalkPMF n x).toReal -
      (if x + (n : ZMod 12) ∈ AddSubgroup.zmultiples (3 : ZMod 12) then (1 / 4 : ℝ) else 0)| ≤
        (3 / 4 : ℝ) * (1 / Real.sqrt 2) ^ n := by
  have hbd := convPow_sub_danceFn_div_card_le_sSup clockWalkPMF n x
  rw [danceFn_clockWalkPMF, card_walkSubgroup_clockWalkPMF, Nat.card_zmod,
    sSup_norm_fourierTransform_compl_clockWalkPMF, ite_three_div_twelve] at hbd
  norm_num at hbd ⊢; exact hbd
/-- Quantitative local limit bound for `clockWalkPMF` in terms of `finiteSpectralRadius`. -/
theorem convPow_clockWalkPMF_sub_le_spectralRadius (n : ℕ) (x : ZMod 12) :
    |(convPow clockWalkPMF n x).toReal -
      (if x + (n : ZMod 12) ∈ AddSubgroup.zmultiples (3 : ZMod 12) then (1 / 4 : ℝ) else 0)| ≤
        (3 / 4 : ℝ) * finiteSpectralRadius clockWalkPMF ^ n := by
  have hbd := convPow_sub_danceFn_div_card_le_sharp clockWalkPMF n x
  rw [danceFn_clockWalkPMF, card_walkSubgroup_clockWalkPMF, Nat.card_zmod,
    ite_three_div_twelve] at hbd
  norm_num at hbd ⊢; exact hbd
/-- `clockWalkPMF` drives an irreducible random walk on `ZMod 12`. -/
theorem isIrreducible_clockWalkPMF : IsIrreducible clockWalkPMF :=
  isIrreducible_of_forall_exists_nsmul_mem (x₀ := -1) (by simp) fun x ↦ ⟨(-x).val, by simp⟩
/-- The random walk on `ZMod 12` driven by `clockWalkPMF` has period `3`. -/
theorem walkPeriod_clockWalkPMF : walkPeriod clockWalkPMF = 3 := by
  rw [← card_omegaSubgroup_eq_walkPeriod_of_isIrreducible isIrreducible_clockWalkPMF,
    card_omegaSubgroup_clockWalkPMF]
/-- `clockWalkPMF` is not aperiodic. -/
theorem not_isAperiodic_clockWalkPMF : ¬ IsAperiodic clockWalkPMF := by
  rw [isAperiodic_iff, walkPeriod_clockWalkPMF]; omega
end ClockWalk

/-! ### 3. Section 5, Example 1: Two-Point Walks on `ZMod 9` -/
section ZMod9Walks
private lemma ite_or_eq_mkTwoPointPMF {a b : ZMod 9} (hab : a ≠ b) :
    (fun x : ZMod 9 ↦ if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0) =
      ⇑(mkTwoPointPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) a b) := by
  ext x; rw [mkTwoPointPMF_apply]
  rcases eq_or_ne x a with rfl | ha
  · simp [hab]
  · rcases eq_or_ne x b with rfl | hb <;> simp [*, hab.symm]
/-- Driving measure `p` on `ZMod 9` supported on distinct `a, b` with `p(a) = p(b) = 1/2`. -/
def zmod9TwoPointPMF (a b : ZMod 9) (hab : a ≠ b) : PMF (ZMod 9) :=
  ⟨fun x ↦ if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0,
    ite_or_eq_mkTwoPointPMF hab ▸
      (mkTwoPointPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) a b).2⟩
@[simp] theorem zmod9TwoPointPMF_apply (a b : ZMod 9) (hab : a ≠ b) (x : ZMod 9) :
    zmod9TwoPointPMF a b hab x = if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0 := by rfl
private lemma zmod9TwoPointPMF_eq_mk (a b : ZMod 9) (hab : a ≠ b) :
    zmod9TwoPointPMF a b hab =
      mkTwoPointPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) a b :=
  PMF.ext (congrFun (ite_or_eq_mkTwoPointPMF hab))
@[simp] theorem support_zmod9TwoPointPMF (a b : ZMod 9) (hab : a ≠ b) :
    (zmod9TwoPointPMF a b hab).support = {a, b} := by
  rw [zmod9TwoPointPMF_eq_mk]
  exact support_mkTwoPointPMF (by norm_num) (by norm_num) (by norm_num) a b
/-- Fourier transform `\widehat{p}(k) = \frac{1}{2}(e^{2\pi i a k / 9} + e^{2\pi i b k / 9})` of
`zmod9TwoPointPMF`. -/
theorem fourierTransform_zmod9TwoPointPMF (a b : ZMod 9) (hab : a ≠ b) (k : ZMod 9) :
    fourierTransform (zmod9TwoPointPMF a b hab) (Additive.toMul (zmodDualEquiv 9 k)) =
      (1 / 2 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) * (k.val : ℂ) / 9) +
        Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) * (k.val : ℂ) / 9)) := by
  rw [zmod9TwoPointPMF_eq_mk, fourierTransform_mkTwoPointPMF, charEval_zmodDualEquiv_eq_exp,
    charEval_zmodDualEquiv_eq_exp]; push_cast; ring_nf
/-- Membership in `\Omega(p)` holds iff `(a - b) * k = 0` in `ZMod 9` (`9 \mid (a - b) k`). -/
theorem mem_omegaSubgroup_zmod9TwoPointPMF_iff (a b : ZMod 9) (hab : a ≠ b) (k : ZMod 9) :
    Additive.toMul (zmodDualEquiv 9 k) ∈ omegaSubgroup (zmod9TwoPointPMF a b hab) ↔
      (a - b) * k = 0 := by
  rw [zmod9TwoPointPMF_eq_mk, mem_omegaSubgroup_mkTwoPointPMF_iff (by norm_num) (by norm_num)
    (by norm_num), charEval_zmodDualEquiv_eq_one_iff, mul_comm]
/-- For distinct `a, b : ZMod 9`, `gcd((a - b).val, 9)` is either `1` or `3`. -/
theorem gcd_sub_zmod9_eq_one_or_three {a b : ZMod 9} (hab : a ≠ b) :
    (a - b).val.gcd 9 = 1 ∨ (a - b).val.gcd 9 = 3 := by
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  generalize a - b = d at hd ⊢; revert d; decide
/-- When `gcd((a - b).val, 9) = 1`, the walk subgroup `G_p` equals the whole group `ZMod 9`. -/
theorem walkSubgroup_zmod9TwoPointPMF_of_gcd_eq_one {a b : ZMod 9} (hab : a ≠ b)
    (hgcd : (a - b).val.gcd 9 = 1) : walkSubgroup (zmod9TwoPointPMF a b hab) = ⊤ := by
  rw [zmod9TwoPointPMF_eq_mk, walkSubgroup_mkTwoPointPMF (by norm_num) (by norm_num) (by norm_num)]
  have hgen : ∀ d : ZMod 9, d.val.gcd 9 = 1 → ∃ m : Fin 9, (m.val : ℤ) • d = 1 := by decide
  obtain ⟨m, hm⟩ := hgen (a - b) hgcd
  have h1 : (1 : ZMod 9) ∈ AddSubgroup.zmultiples (a - b) := ⟨m.val, hm⟩
  rw [eq_top_iff]; intro x _; simpa using zsmul_mem h1 (x.val : ℤ)
/-- When `gcd((a - b).val, 9) = 1`, `zmod9TwoPointPMF` is both irreducible and aperiodic. -/
theorem isIrreducible_and_isAperiodic_zmod9TwoPointPMF_of_gcd_eq_one {a b : ZMod 9} (hab : a ≠ b)
    (hgcd : (a - b).val.gcd 9 = 1) :
    IsIrreducible (zmod9TwoPointPMF a b hab) ∧ IsAperiodic (zmod9TwoPointPMF a b hab) :=
  isIrreducible_and_isAperiodic_of_walkSubgroup_eq_top
    (walkSubgroup_zmod9TwoPointPMF_of_gcd_eq_one hab hgcd)
/-- When `gcd((a - b).val, 9) = 1`, `\Omega(p)` is trivial. -/
theorem omegaSubgroup_zmod9TwoPointPMF_of_gcd_eq_one {a b : ZMod 9} (hab : a ≠ b)
    (hgcd : (a - b).val.gcd 9 = 1) : omegaSubgroup (zmod9TwoPointPMF a b hab) = ⊥ :=
  let ⟨hirr, hap⟩ := isIrreducible_and_isAperiodic_zmod9TwoPointPMF_of_gcd_eq_one hab hgcd
  omegaSubgroup_eq_bot_of_isIrreducible_of_isAperiodic hirr hap
/-- When `gcd((a - b).val, 9) = 1`, `\Theta_p(n, x) = 1` identically. -/
theorem danceFn_zmod9TwoPointPMF_of_gcd_eq_one {a b : ZMod 9} (hab : a ≠ b)
    (hgcd : (a - b).val.gcd 9 = 1) (n : ℕ) (x : ZMod 9) :
    danceFn (zmod9TwoPointPMF a b hab) n x = 1 :=
  let ⟨hirr, hap⟩ := isIrreducible_and_isAperiodic_zmod9TwoPointPMF_of_gcd_eq_one hab hgcd
  danceFn_eq_one_of_isIrreducible_of_isAperiodic hirr hap n x
private lemma mem_zmultiples_three_zmod9_iff (y : ZMod 9) :
    y ∈ AddSubgroup.zmultiples (3 : ZMod 9) ↔ y = 0 ∨ y = 3 ∨ y = 6 := by
  rw [mem_zmultiples_iff_exists_fin 3 (by decide)]; revert y; decide
private lemma card_zmultiples_three_zmod9 :
    Nat.card (AddSubgroup.zmultiples (3 : ZMod 9)) = 3 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype ({0, 3, 6} : Finset (ZMod 9)) fun y ↦ by
    simp [mem_zmultiples_three_zmod9_iff]]; decide
/-- When `gcd((a - b).val, 9) = 3`, the walk subgroup `G_p` equals `3ℤ₉`. -/
theorem walkSubgroup_zmod9TwoPointPMF_of_gcd_eq_three {a b : ZMod 9} (hab : a ≠ b)
    (hgcd : (a - b).val.gcd 9 = 3) :
    walkSubgroup (zmod9TwoPointPMF a b hab) = AddSubgroup.zmultiples (3 : ZMod 9) := by
  rw [zmod9TwoPointPMF_eq_mk, walkSubgroup_mkTwoPointPMF (by norm_num) (by norm_num) (by norm_num)]
  have hd : ∀ d : ZMod 9, d.val.gcd 9 = 3 → d = 3 ∨ d = -3 := by decide
  rcases hd (a - b) hgcd with h | h
  · rw [h]
  · rw [h, AddSubgroup.zmultiples_neg]
/-- When `gcd((a - b).val, 9) = 3`, `\Omega(p)` pulls back via `zmodDualEquiv 9` to `3ℤ₉`. -/
theorem omegaSubgroup_zmod9TwoPointPMF_comap_of_gcd_eq_three {a b : ZMod 9} (hab : a ≠ b)
    (hgcd : (a - b).val.gcd 9 = 3) :
    (omegaSubgroup (zmod9TwoPointPMF a b hab)).toAddSubgroup.comap
      (zmodDualEquiv 9).toAddMonoidHom = AddSubgroup.zmultiples (3 : ZMod 9) := by
  have hk : ∀ d : ZMod 9, d.val.gcd 9 = 3 → ∀ k : ZMod 9,
      (d * k = 0 ↔ k = 0 ∨ k = 3 ∨ k = 6) := by decide
  ext k
  change Additive.toMul (zmodDualEquiv 9 k) ∈ omegaSubgroup (zmod9TwoPointPMF a b hab) ↔
    k ∈ AddSubgroup.zmultiples (3 : ZMod 9)
  rw [mem_omegaSubgroup_zmod9TwoPointPMF_iff, hk (a - b) hgcd, mem_zmultiples_three_zmod9_iff]
/-- When `gcd((a - b).val, 9) = 3`, `\Theta_p(n, x) = 3` if `x - n • a ∈ 3ℤ₉` and `0` else. -/
theorem danceFn_zmod9TwoPointPMF_of_gcd_eq_three {a b : ZMod 9} (hab : a ≠ b)
    (hgcd : (a - b).val.gcd 9 = 3) (n : ℕ) (x : ZMod 9) :
    danceFn (zmod9TwoPointPMF a b hab) n x =
      if x - n • a ∈ AddSubgroup.zmultiples (3 : ZMod 9) then 3 else 0 := by
  classical
  have hcardO : Nat.card (omegaSubgroup (zmod9TwoPointPMF a b hab)) = 3 := by
    have hmul := card_omegaSubgroup_mul_card_walkSubgroup (zmod9TwoPointPMF a b hab)
    rw [walkSubgroup_zmod9TwoPointPMF_of_gcd_eq_three hab hgcd, card_zmultiples_three_zmod9,
      Nat.card_zmod] at hmul; omega
  rw [danceFn_eq_ite_card_omegaSubgroup (x₀ := a) (by simp), hcardO,
    walkSubgroup_zmod9TwoPointPMF_of_gcd_eq_three hab hgcd]
  split_ifs <;> norm_num
private lemma sSup_fourierCompl_zmod9TwoPoint_of_gcd_eq_three {a b : ZMod 9} (hab : a ≠ b)
    (hgcd : (a - b).val.gcd 9 = 3) :
    sSup ((fun ξ ↦ ‖fourierTransform (zmod9TwoPointPMF a b hab) ξ‖) ''
      (omegaSubgroup (zmod9TwoPointPMF a b hab) : Set _)ᶜ) = 1 / 2 := by
  have hnorm (k : ZMod 9) :
      ‖fourierTransform (zmod9TwoPointPMF a b hab) (Additive.toMul (zmodDualEquiv 9 k))‖ =
        Real.sqrt (2 + 2 * Real.cos (2 * Real.pi * ((k * (b - a)).val : ℝ) / (9 : ℕ))) / 2 := by
    rw [zmod9TwoPointPMF_eq_mk, norm_fourierTransform_mkTwoPoint_half]
  have h36 : ∀ d : ZMod 9, d.val.gcd 9 = 3 → ∀ k : ZMod 9, (-d) * k ≠ 0 →
      (k * d).val = 3 ∨ (k * d).val = 6 := by decide
  have hg_ba : (b - a).val.gcd 9 = 3 := by
    have : ∀ d : ZMod 9, d.val.gcd 9 = 3 → (-d).val.gcd 9 = 3 := by decide
    simpa using this (a - b) hgcd
  have heval (k : ZMod 9)
      (hk : Additive.toMul (zmodDualEquiv 9 k) ∉ omegaSubgroup (zmod9TwoPointPMF a b hab)) :
      ‖fourierTransform (zmod9TwoPointPMF a b hab) (Additive.toMul (zmodDualEquiv 9 k))‖ =
        1 / 2 := by
    have hne0 : (a - b) * k ≠ 0 := fun h0 ↦
      hk ((mem_omegaSubgroup_zmod9TwoPointPMF_iff a b hab k).mpr h0)
    rw [hnorm]
    rcases h36 (b - a) hg_ba k (by simpa using hne0) with h | h
    · rw [h]; push_cast
      rw [show 2 * Real.pi * 3 / 9 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; norm_num
    · rw [h]; push_cast
      rw [show 2 * Real.pi * 6 / 9 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_three]; norm_num
  have h1_not : Additive.toMul (zmodDualEquiv 9 1) ∉ omegaSubgroup (zmod9TwoPointPMF a b hab) := by
    rw [mem_omegaSubgroup_zmod9TwoPointPMF_iff, mul_one]
    intro h0; rw [h0] at hgcd; revert hgcd; decide
  refine sSup_fourierCompl_eq_of_isGreatest ⟨Additive.toMul (zmodDualEquiv 9 1), h1_not,
    heval 1 h1_not⟩ fun χ hχ ↦ ?_
  obtain ⟨k, hk⟩ := (zmodDualEquiv 9).surjective (Additive.ofMul χ)
  have hχeq : Additive.toMul (zmodDualEquiv 9 k) = χ := congrArg Additive.toMul hk
  rw [← hχeq, heval k (hχeq.symm ▸ hχ)]

/-! #### Sub-example 3.1: `(a, b) = (1, 3)` on `ZMod 9` -/
/-- Two-point walk on `ZMod 9` with `p(1) = p(3) = 1/2`. -/
def zmod9Walk13 : PMF (ZMod 9) := zmod9TwoPointPMF 1 3 (by decide)
/-- `\Omega(\mathrm{zmod9Walk13})` is trivial. -/
theorem omegaSubgroup_zmod9Walk13 : omegaSubgroup zmod9Walk13 = ⊥ :=
  omegaSubgroup_zmod9TwoPointPMF_of_gcd_eq_one (by decide) (by decide)
/-- `G_p` for `zmod9Walk13` equals `⊤`. -/
theorem walkSubgroup_zmod9Walk13 : walkSubgroup zmod9Walk13 = ⊤ :=
  walkSubgroup_zmod9TwoPointPMF_of_gcd_eq_one (by decide) (by decide)
/-- `\Theta_p(n, x) = 1` for `zmod9Walk13`. -/
theorem danceFn_zmod9Walk13 (n : ℕ) (x : ZMod 9) : danceFn zmod9Walk13 n x = 1 :=
  danceFn_zmod9TwoPointPMF_of_gcd_eq_one (by decide) (by decide) n x
/-- `zmod9Walk13` is both irreducible and aperiodic. -/
theorem isIrreducible_and_isAperiodic_zmod9Walk13 :
    IsIrreducible zmod9Walk13 ∧ IsAperiodic zmod9Walk13 :=
  isIrreducible_and_isAperiodic_zmod9TwoPointPMF_of_gcd_eq_one (by decide) (by decide)
private lemma two_mul_cos_two_pi_div_nine :
    2 * Real.cos (2 * Real.pi / 9) =
      Real.sqrt 3 * Real.sin (Real.pi / 9) + Real.cos (Real.pi / 9) := by
  rw [show 2 * Real.pi / 9 = Real.pi / 3 - Real.pi / 9 by ring, Real.cos_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
/-- Exact spectral radius `\max_{\xi \notin \Omega(p)} |\widehat{p}(\xi)| =
\frac{1}{2}\sqrt{2 + \sqrt{3}\sin(\pi/9) + \cos(\pi/9)}` for `zmod9Walk13`. -/
theorem sSup_norm_fourierTransform_compl_zmod9Walk13 :
    sSup ((fun ξ ↦ ‖fourierTransform zmod9Walk13 ξ‖) '' (omegaSubgroup zmod9Walk13 : Set _)ᶜ) =
      Real.sqrt (2 + Real.sqrt 3 * Real.sin (Real.pi / 9) + Real.cos (Real.pi / 9)) / 2 := by
  have hnorm (k : ZMod 9) :
      ‖fourierTransform zmod9Walk13 (Additive.toMul (zmodDualEquiv 9 k))‖ =
        Real.sqrt (2 + 2 * Real.cos (2 * Real.pi * ((k * 2).val : ℝ) / (9 : ℕ))) / 2 := by
    rw [zmod9Walk13, zmod9TwoPointPMF_eq_mk, norm_fourierTransform_mkTwoPoint_half,
      show (3 : ZMod 9) - 1 = 2 by decide]
  have hbounds : ∀ k : ZMod 9, k ≠ 0 → 1 ≤ (k * 2).val ∧ (k * 2).val < 9 := by decide
  rw [show 2 + Real.sqrt 3 * Real.sin (Real.pi / 9) + Real.cos (Real.pi / 9) =
    2 + 2 * Real.cos (2 * Real.pi / (9 : ℕ)) by push_cast; linarith [two_mul_cos_two_pi_div_nine]]
  refine sSup_fourierCompl_eq_of_isGreatest ⟨Additive.toMul (zmodDualEquiv 9 5), ?_, ?_⟩
    fun χ hχ ↦ ?_
  · rw [omegaSubgroup_zmod9Walk13, Subgroup.mem_bot]; intro h5
    exact absurd ((map_eq_zero_iff (zmodDualEquiv 9) (zmodDualEquiv 9).injective).mp
      (Additive.toMul.injective h5)) (by decide)
  · rw [hnorm, show ((5 : ZMod 9) * 2).val = 1 by decide]; push_cast; ring_nf
  · obtain ⟨k, hk⟩ := (zmodDualEquiv 9).surjective (Additive.ofMul χ)
    have hχeq : Additive.toMul (zmodDualEquiv 9 k) = χ := congrArg Additive.toMul hk
    have hk0 : k ≠ 0 := by rintro rfl; exact hχ (by rw [← hχeq, map_zero]; exact one_mem _)
    obtain ⟨hm1, hm9⟩ := hbounds k hk0
    rw [← hχeq, hnorm]; gcongr; exact cos_two_pi_mul_div_le (by omega) hm1 hm9
/-- Strict numerical bound `< 0.94` on the spectral radius of `zmod9Walk13`. -/
theorem sSup_norm_fourierTransform_compl_zmod9Walk13_lt :
    sSup ((fun ξ ↦ ‖fourierTransform zmod9Walk13 ξ‖) '' (omegaSubgroup zmod9Walk13 : Set _)ᶜ) <
      (0.94 : ℝ) := by
  rw [sSup_norm_fourierTransform_compl_zmod9Walk13,
    show 2 + Real.sqrt 3 * Real.sin (Real.pi / 9) + Real.cos (Real.pi / 9) =
      2 + 2 * Real.cos (2 * Real.pi / 9) by linarith [two_mul_cos_two_pi_div_nine]]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let x : ℝ := Real.pi / 9
  have hx_pos : 0 < x := by positivity
  have hsin_gt := Real.sin_gt_sub_cube hx_pos
  have hx3 : x ^ 3 < (3.1416 / 9 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by dsimp [x]; linarith) hx_pos.le (by norm_num)
  have hsin_lo : (0.3419 : ℝ) < Real.sin x := by dsimp [x] at hsin_gt hx3 ⊢; linarith
  have hsin_sq : (0.3419 : ℝ) ^ 2 < Real.sin x ^ 2 :=
    pow_lt_pow_left₀ hsin_lo (by norm_num) (by norm_num)
  have hcos2 : Real.cos (2 * Real.pi / 9) = 1 - 2 * Real.sin x ^ 2 := by
    rw [show 2 * Real.pi / 9 = 2 * x by dsimp [x]; ring, Real.cos_two_mul', Real.cos_sq']; ring
  have hsqrt : Real.sqrt (2 + 2 * Real.cos (2 * Real.pi / 9)) < 2 * (0.94 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [hcos2]; linarith)
  linarith
/-- Exact `finiteSpectralRadius` of `zmod9Walk13`. -/
theorem finiteSpectralRadius_zmod9Walk13 :
    finiteSpectralRadius zmod9Walk13 =
      Real.sqrt (2 + Real.sqrt 3 * Real.sin (Real.pi / 9) + Real.cos (Real.pi / 9)) / 2 := by
  rw [finiteSpectralRadius_def]; exact sSup_norm_fourierTransform_compl_zmod9Walk13
/-- `finiteSpectralRadius zmod9Walk13 < 0.94`. -/
theorem finiteSpectralRadius_zmod9Walk13_lt : finiteSpectralRadius zmod9Walk13 < (0.94 : ℝ) := by
  rw [finiteSpectralRadius_def]; exact sSup_norm_fourierTransform_compl_zmod9Walk13_lt
private lemma card_walkSubgroup_zmod9Walk13 : Nat.card (walkSubgroup zmod9Walk13) = 9 := by
  rw [walkSubgroup_zmod9Walk13, Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]
private lemma translatePMF_zmod9Walk13 (n : ℕ) :
    translatePMF (n • (1 : ZMod 9)) (uniformOnAddSubgroup (walkSubgroup zmod9Walk13)) =
      uniformOnAddSubgroup ⊤ := by
  ext x; rw [walkSubgroup_zmod9Walk13, translatePMF_apply]
  classical simp [uniformOnAddSubgroup_apply]
/-- Pointwise local limit bound `|p^{(n)}(x) - 1/9| \le (8/9) \rho^n` for `zmod9Walk13`. -/
theorem convPow_zmod9Walk13_sub_le (n : ℕ) (x : ZMod 9) :
    |(convPow zmod9Walk13 n x).toReal - (1 / 9 : ℝ)| ≤
      (8 / 9 : ℝ) * finiteSpectralRadius zmod9Walk13 ^ n := by
  have hbd := convPow_sub_danceFn_div_card_le_sharp zmod9Walk13 n x
  rw [danceFn_zmod9Walk13, card_walkSubgroup_zmod9Walk13, Nat.card_zmod] at hbd
  norm_num at hbd ⊢; exact hbd
/-- Concrete numerical LLT bound `|p^{(n)}(x) - 1/9| \le (8/9) \cdot 0.94^n` for `zmod9Walk13`. -/
theorem convPow_zmod9Walk13_sub_le_num (n : ℕ) (x : ZMod 9) :
    |(convPow zmod9Walk13 n x).toReal - (1 / 9 : ℝ)| ≤ (8 / 9 : ℝ) * (0.94 : ℝ) ^ n := by
  have hbd := convPow_sub_danceFn_div_card_le_sSup zmod9Walk13 n x
  have h0 : 0 ≤ sSup ((fun ξ ↦ ‖fourierTransform zmod9Walk13 ξ‖) ''
      (omegaSubgroup zmod9Walk13 : Set _)ᶜ) := by
    rw [sSup_norm_fourierTransform_compl_zmod9Walk13]; positivity
  have hpow := pow_le_pow_left₀ h0 sSup_norm_fourierTransform_compl_zmod9Walk13_lt.le n
  rw [danceFn_zmod9Walk13, card_walkSubgroup_zmod9Walk13, Nat.card_zmod] at hbd
  norm_num at hbd ⊢; linarith
/-- Total-variation bound `\|p^{(n)} - U_{\mathbb{Z}_9}\| \le 4 \rho^n` for `zmod9Walk13`. -/
theorem pmfTvNorm_zmod9Walk13_le (n : ℕ) :
    pmfTvNorm (convPow zmod9Walk13 n) (uniformOnAddSubgroup ⊤) ≤
      4 * finiteSpectralRadius zmod9Walk13 ^ n := by
  have hbd := pmfTvNorm_convPow_translate_uniform_le
    (show (1 : ZMod 9) ∈ zmod9Walk13.support by simp [zmod9Walk13]) n
  rw [translatePMF_zmod9Walk13, card_walkSubgroup_zmod9Walk13] at hbd
  norm_num at hbd ⊢; exact hbd
/-- Concrete numerical TV bound `\|p^{(n)} - U_{\mathbb{Z}_9}\| \le 4 \cdot 0.94^n` for all `n`. -/
theorem pmfTvNorm_zmod9Walk13_le_num (n : ℕ) :
    pmfTvNorm (convPow zmod9Walk13 n) (uniformOnAddSubgroup ⊤) ≤ 4 * (0.94 : ℝ) ^ n := by
  have hbd := pmfTvNorm_convPow_translate_uniform_le_sSup
    (show (1 : ZMod 9) ∈ zmod9Walk13.support by simp [zmod9Walk13]) n
  have h0 : 0 ≤ sSup ((fun ξ ↦ ‖fourierTransform zmod9Walk13 ξ‖) ''
      (omegaSubgroup zmod9Walk13 : Set _)ᶜ) := by
    rw [sSup_norm_fourierTransform_compl_zmod9Walk13]; positivity
  have hpow := pow_le_pow_left₀ h0 sSup_norm_fourierTransform_compl_zmod9Walk13_lt.le n
  rw [translatePMF_zmod9Walk13, card_walkSubgroup_zmod9Walk13] at hbd
  norm_num at hbd ⊢; linarith
/-- Strict numerical TV bound `\|p^{(n)} - U_{\mathbb{Z}_9}\| < 4 \cdot 0.94^n` for `n ≥ 1`. -/
theorem pmfTvNorm_zmod9Walk13_lt_num {n : ℕ} (hn : 1 ≤ n) :
    pmfTvNorm (convPow zmod9Walk13 n) (uniformOnAddSubgroup ⊤) < 4 * (0.94 : ℝ) ^ n := by
  have hbd := pmfTvNorm_convPow_translate_uniform_le_sSup
    (show (1 : ZMod 9) ∈ zmod9Walk13.support by simp [zmod9Walk13]) n
  have h0 : 0 ≤ sSup ((fun ξ ↦ ‖fourierTransform zmod9Walk13 ξ‖) ''
      (omegaSubgroup zmod9Walk13 : Set _)ᶜ) := by
    rw [sSup_norm_fourierTransform_compl_zmod9Walk13]; positivity
  have hpow : sSup ((fun ξ ↦ ‖fourierTransform zmod9Walk13 ξ‖) ''
      (omegaSubgroup zmod9Walk13 : Set _)ᶜ) ^ n < (0.94 : ℝ) ^ n :=
    pow_lt_pow_left₀ sSup_norm_fourierTransform_compl_zmod9Walk13_lt h0 (by omega)
  rw [translatePMF_zmod9Walk13, card_walkSubgroup_zmod9Walk13] at hbd
  norm_num at hbd ⊢; linarith

/-! #### Sub-example 3.2: `(a, b) = (1, 4)` on `ZMod 9` -/
/-- Two-point walk on `ZMod 9` with `p(1) = p(4) = 1/2`. -/
def zmod9Walk14 : PMF (ZMod 9) := zmod9TwoPointPMF 1 4 (by decide)
/-- `G_p` for `zmod9Walk14` equals `3ℤ₉`. -/
theorem walkSubgroup_zmod9Walk14 :
    walkSubgroup zmod9Walk14 = AddSubgroup.zmultiples (3 : ZMod 9) :=
  walkSubgroup_zmod9TwoPointPMF_of_gcd_eq_three (by decide) (by decide)
/-- `\Theta_p(n, x) = 3` if `x - n \in 3\mathbb{Z}_9` and `0` otherwise for `zmod9Walk14`. -/
theorem danceFn_zmod9Walk14 (n : ℕ) (x : ZMod 9) :
    danceFn zmod9Walk14 n x =
      if x - (n : ZMod 9) ∈ AddSubgroup.zmultiples (3 : ZMod 9) then 3 else 0 := by
  rw [zmod9Walk14]
  simpa using danceFn_zmod9TwoPointPMF_of_gcd_eq_three (a := 1) (b := 4) (by decide) (by decide) n x
/-- `zmod9Walk14` drives an irreducible random walk on `ZMod 9`. -/
theorem isIrreducible_zmod9Walk14 : IsIrreducible zmod9Walk14 :=
  isIrreducible_of_forall_exists_nsmul_mem (x₀ := 1) (by simp [zmod9Walk14]) fun x ↦
    ⟨x.val, by simp⟩
/-- `zmod9Walk14` has period `3`. -/
theorem walkPeriod_zmod9Walk14 : walkPeriod zmod9Walk14 = 3 := by
  have hmul := card_omegaSubgroup_mul_card_walkSubgroup zmod9Walk14
  rw [walkSubgroup_zmod9Walk14, card_zmultiples_three_zmod9, Nat.card_zmod] at hmul
  rw [← card_omegaSubgroup_eq_walkPeriod_of_isIrreducible isIrreducible_zmod9Walk14]; omega
/-- `zmod9Walk14` is not aperiodic. -/
theorem not_isAperiodic_zmod9Walk14 : ¬ IsAperiodic zmod9Walk14 := by
  rw [isAperiodic_iff, walkPeriod_zmod9Walk14]; omega
/-- Exact spectral radius `\max_{\xi \notin \Omega(p)} |\widehat{p}(\xi)| = 1/2` for
`zmod9Walk14`. -/
theorem sSup_norm_fourierTransform_compl_zmod9Walk14 :
    sSup ((fun ξ ↦ ‖fourierTransform zmod9Walk14 ξ‖) '' (omegaSubgroup zmod9Walk14 : Set _)ᶜ) =
      1 / 2 :=
  sSup_fourierCompl_zmod9TwoPoint_of_gcd_eq_three (by decide) (by decide)
/-- `finiteSpectralRadius zmod9Walk14 = 1 / 2`. -/
theorem finiteSpectralRadius_zmod9Walk14 : finiteSpectralRadius zmod9Walk14 = 1 / 2 := by
  rw [finiteSpectralRadius_def]; exact sSup_norm_fourierTransform_compl_zmod9Walk14
/-- Pointwise local limit bound `|p^{(n)}(x) - \frac{1}{3}\mathbf{1}_{3\mathbb{Z}_9}(x-n)| \le
\frac{2}{3}(1/2)^n` for `zmod9Walk14`. -/
theorem convPow_zmod9Walk14_sub_le (n : ℕ) (x : ZMod 9) :
    |(convPow zmod9Walk14 n x).toReal -
      (if x - (n : ZMod 9) ∈ AddSubgroup.zmultiples (3 : ZMod 9) then (1 / 3 : ℝ) else 0)| ≤
        (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hbd := convPow_sub_danceFn_div_card_le_sSup zmod9Walk14 n x
  rw [danceFn_zmod9Walk14, walkSubgroup_zmod9Walk14, card_zmultiples_three_zmod9, Nat.card_zmod,
    sSup_norm_fourierTransform_compl_zmod9Walk14] at hbd
  have h1 : (if x - (n : ZMod 9) ∈ AddSubgroup.zmultiples (3 : ZMod 9) then (3 : ℝ) else 0) /
      (9 : ℕ) = if x - (n : ZMod 9) ∈ AddSubgroup.zmultiples (3 : ZMod 9) then (1 / 3 : ℝ)
        else 0 := by split_ifs <;> norm_num
  rw [h1] at hbd; norm_num at hbd ⊢; exact hbd
/-- Total-variation bound `\|p^{(n)} - \tau_n(U_{3\mathbb{Z}_9})\| \le (1/2)^n` for
`zmod9Walk14`. -/
theorem pmfTvNorm_zmod9Walk14_le (n : ℕ) :
    pmfTvNorm (convPow zmod9Walk14 n)
      (translatePMF (n : ZMod 9) (uniformOnAddSubgroup (AddSubgroup.zmultiples (3 : ZMod 9)))) ≤
        (1 / 2 : ℝ) ^ n := by
  have hbd := pmfTvNorm_convPow_translate_uniform_le_sSup
    (show (1 : ZMod 9) ∈ zmod9Walk14.support by simp [zmod9Walk14]) n
  rw [walkSubgroup_zmod9Walk14, card_zmultiples_three_zmod9,
    show n • (1 : ZMod 9) = (n : ZMod 9) by simp,
    sSup_norm_fourierTransform_compl_zmod9Walk14] at hbd
  norm_num at hbd ⊢; exact hbd

/-! #### Sub-example 3.3: `(a, b) = (0, 3)` on `ZMod 9` -/
/-- Two-point walk on `ZMod 9` with `p(0) = p(3) = 1/2`. -/
def zmod9Walk03 : PMF (ZMod 9) := zmod9TwoPointPMF 0 3 (by decide)
/-- `G_p` for `zmod9Walk03` equals `3ℤ₉`. -/
theorem walkSubgroup_zmod9Walk03 :
    walkSubgroup zmod9Walk03 = AddSubgroup.zmultiples (3 : ZMod 9) :=
  walkSubgroup_zmod9TwoPointPMF_of_gcd_eq_three (by decide) (by decide)
/-- `\Theta_p(n, x) = 3` if `x \in 3\mathbb{Z}_9` and `0` otherwise for `zmod9Walk03`. -/
theorem danceFn_zmod9Walk03 (n : ℕ) (x : ZMod 9) :
    danceFn zmod9Walk03 n x =
      if x ∈ AddSubgroup.zmultiples (3 : ZMod 9) then 3 else 0 := by
  rw [zmod9Walk03]
  simpa using danceFn_zmod9TwoPointPMF_of_gcd_eq_three (a := 0) (b := 3) (by decide) (by decide) n x
/-- `zmod9Walk03` never reaches `2 : ZMod 9` at any step `n`. -/
theorem convPow_zmod9Walk03_two (n : ℕ) : convPow zmod9Walk03 n (2 : ZMod 9) = 0 := by
  refine convPow_eq_zero_of_danceFn_eq_zero ?_
  rw [danceFn_zmod9Walk03]
  have hnot : (2 : ZMod 9) ∉ AddSubgroup.zmultiples (3 : ZMod 9) := by
    rw [mem_zmultiples_three_zmod9_iff]; decide
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
/-- `zmod9Walk03` is not irreducible on `ZMod 9`. -/
theorem not_isIrreducible_zmod9Walk03 : ¬ IsIrreducible zmod9Walk03 := by
  rw [isIrreducible_iff]; push Not
  exact ⟨2, fun n _ ↦ by rw [convPow_zmod9Walk03_two n]⟩
/-- Exact spectral radius `\max_{\xi \notin \Omega(p)} |\widehat{p}(\xi)| = 1/2` for
`zmod9Walk03`. -/
theorem sSup_norm_fourierTransform_compl_zmod9Walk03 :
    sSup ((fun ξ ↦ ‖fourierTransform zmod9Walk03 ξ‖) '' (omegaSubgroup zmod9Walk03 : Set _)ᶜ) =
      1 / 2 :=
  sSup_fourierCompl_zmod9TwoPoint_of_gcd_eq_three (by decide) (by decide)
/-- `finiteSpectralRadius zmod9Walk03 = 1 / 2`. -/
theorem finiteSpectralRadius_zmod9Walk03 : finiteSpectralRadius zmod9Walk03 = 1 / 2 := by
  rw [finiteSpectralRadius_def]; exact sSup_norm_fourierTransform_compl_zmod9Walk03
/-- Pointwise local limit bound `|p^{(n)}(x) - \frac{1}{3}\mathbf{1}_{3\mathbb{Z}_9}(x)| \le
\frac{2}{3}(1/2)^n` for `zmod9Walk03`. -/
theorem convPow_zmod9Walk03_sub_le (n : ℕ) (x : ZMod 9) :
    |(convPow zmod9Walk03 n x).toReal -
      (if x ∈ AddSubgroup.zmultiples (3 : ZMod 9) then (1 / 3 : ℝ) else 0)| ≤
        (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hbd := convPow_sub_danceFn_div_card_le_sSup zmod9Walk03 n x
  rw [danceFn_zmod9Walk03, walkSubgroup_zmod9Walk03, card_zmultiples_three_zmod9, Nat.card_zmod,
    sSup_norm_fourierTransform_compl_zmod9Walk03] at hbd
  have h1 : (if x ∈ AddSubgroup.zmultiples (3 : ZMod 9) then (3 : ℝ) else 0) / (9 : ℕ) =
      if x ∈ AddSubgroup.zmultiples (3 : ZMod 9) then (1 / 3 : ℝ) else 0 := by
    split_ifs <;> norm_num
  rw [h1] at hbd; norm_num at hbd ⊢; exact hbd
/-- Total-variation bound `\|p^{(n)} - U_{3\mathbb{Z}_9}\| \le (1/2)^n` for `zmod9Walk03`. -/
theorem pmfTvNorm_zmod9Walk03_le (n : ℕ) :
    pmfTvNorm (convPow zmod9Walk03 n)
      (uniformOnAddSubgroup (AddSubgroup.zmultiples (3 : ZMod 9))) ≤ (1 / 2 : ℝ) ^ n := by
  have hbd := pmfTvNorm_convPow_translate_uniform_le_sSup
    (show (0 : ZMod 9) ∈ zmod9Walk03.support by simp [zmod9Walk03]) n
  have htr : translatePMF (n • (0 : ZMod 9)) (uniformOnAddSubgroup (walkSubgroup zmod9Walk03)) =
      uniformOnAddSubgroup (AddSubgroup.zmultiples (3 : ZMod 9)) := by
    ext x; simp [walkSubgroup_zmod9Walk03]
  rw [htr, walkSubgroup_zmod9Walk03, card_zmultiples_three_zmod9,
    sSup_norm_fourierTransform_compl_zmod9Walk03] at hbd
  norm_num at hbd ⊢; exact hbd
end ZMod9Walks

/-! ### 4. Section 5, Example 2 (`\label{eq:DiscreteTorusGen}`, Table 1): `ZMod 4 × ZMod 6` -/
section DiscreteTorus
/-- Two-point driving measure `q₁ δ_{p₁} + q₂ δ_{p₂}` on `ZMod 4 × ZMod 6` (`0 < q₁, q₂`,
`q₁ + q₂ = 1`), covering both distinct and coinciding endpoints `p₁, p₂`. -/
def torus4x6TwoPointPMF (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1)
    (p₁ p₂ : ZMod 4 × ZMod 6) : PMF (ZMod 4 × ZMod 6) :=
  mkTwoPointPMF q₁ q₂ hq₁.le hq₂.le hq p₁ p₂
private lemma torus4x6TwoPointPMF_eq (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ : ZMod 4 × ZMod 6) :
    torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂ = mkTwoPointPMF q₁ q₂ hq₁.le hq₂.le hq p₁ p₂ := rfl
@[simp] theorem toReal_torus4x6TwoPointPMF (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ x : ZMod 4 × ZMod 6) :
    (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂ x).toReal =
      (if x = p₁ then q₁ else 0) + (if x = p₂ then q₂ else 0) :=
  toReal_mkTwoPointPMF q₁ q₂ hq₁.le hq₂.le hq p₁ p₂ x
@[simp] theorem support_torus4x6TwoPointPMF (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ : ZMod 4 × ZMod 6) :
    (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂).support = {p₁, p₂} :=
  support_mkTwoPointPMF hq₁ hq₂ hq p₁ p₂
/-- Fourier transform of `torus4x6TwoPointPMF` at `(η, ζ) : ZMod 4 × ZMod 6`. -/
theorem fourierTransform_torus4x6TwoPointPMF (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ : ZMod 4 × ZMod 6) (η : ZMod 4) (ζ : ZMod 6) :
    fourierTransform (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂)
      (Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ))) =
        (q₁ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p₁.1.val : ℂ) * (η.val : ℂ) / 4) *
          Complex.exp (2 * Real.pi * Complex.I * (p₁.2.val : ℂ) * (ζ.val : ℂ) / 6) +
        (q₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p₂.1.val : ℂ) * (η.val : ℂ) / 4) *
          Complex.exp (2 * Real.pi * Complex.I * (p₂.2.val : ℂ) * (ζ.val : ℂ) / 6) := by
  rw [torus4x6TwoPointPMF_eq, fourierTransform_mkTwoPointPMF, charEval_zmodProdDualEquiv,
    charEval_zmodProdDualEquiv, charEval_zmodDualEquiv_eq_exp, charEval_zmodDualEquiv_eq_exp,
    charEval_zmodDualEquiv_eq_exp, charEval_zmodDualEquiv_eq_exp]; ring_nf
private lemma toCircle_prod_4_6_eq_toCircle_12 (A η : ZMod 4) (B ζ : ZMod 6) :
    ZMod.toCircle (η * A) * ZMod.toCircle (ζ * B) =
      ZMod.toCircle (((3 * A.val * η.val + 2 * B.val * ζ.val : ℕ) : ZMod 12)) := by
  apply Circle.ext
  have h1 : (((η.val * A.val : ℕ) : ZMod 4)) = η * A := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2 : (((ζ.val * B.val : ℕ) : ZMod 6)) = ζ * B := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [Circle.coe_mul, ← h1, ← h2, ZMod.toCircle_natCast, ZMod.toCircle_natCast,
    ZMod.toCircle_natCast, ← Complex.exp_add]; congr 1; push_cast; ring
/-- Phase congruence criterion: `(η, ζ)` lies in `\Omega(p)` iff
`(3 * (p₁.1 - p₂.1).val * η.val + 2 * (p₁.2 - p₂.2).val * ζ.val) % 12 = 0`. -/
theorem mem_omegaSubgroup_torus4x6TwoPointPMF_iff (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ : ZMod 4 × ZMod 6) (η : ZMod 4) (ζ : ZMod 6) :
    Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ)) ∈
      omegaSubgroup (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂) ↔
        (3 * (p₁.1 - p₂.1).val * η.val + 2 * (p₁.2 - p₂.2).val * ζ.val) % 12 = 0 := by
  rw [torus4x6TwoPointPMF_eq, mem_omegaSubgroup_mkTwoPointPMF_iff hq₁ hq₂ hq, charEval_def,
    toMul_zmodProdDualEquiv_apply, toMul_zmodDualEquiv_eq_toCircle,
    toMul_zmodDualEquiv_eq_toCircle, Prod.fst_sub, Prod.snd_sub, toCircle_prod_4_6_eq_toCircle_12]
  have hinj : (ZMod.toCircle
      (((3 * (p₁.1 - p₂.1).val * η.val + 2 * (p₁.2 - p₂.2).val * ζ.val : ℕ) : ZMod 12)) : ℂ) = 1 ↔
      (((3 * (p₁.1 - p₂.1).val * η.val + 2 * (p₁.2 - p₂.2).val * ζ.val : ℕ) : ZMod 12)) = 0 :=
    ⟨fun h ↦ ZMod.injective_toCircle (Circle.ext (h.trans Circle.coe_one.symm) |>.trans
      ZMod.toCircle.map_zero_eq_one.symm),
      fun h ↦ by rw [h, ZMod.toCircle.map_zero_eq_one, Circle.coe_one]⟩
  rw [hinj, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
/-- Subgroup of `ZMod 4 × ZMod 6` assigned to `(A, B)` in the 24-cell Table 1. -/
def discreteTorusTableSubgroup (A : ZMod 4) (B : ZMod 6) : AddSubgroup (ZMod 4 × ZMod 6) :=
  match A.val, B.val with
  | 0, 0 => ⊤
  | 1, 0 => (⊥ : AddSubgroup (ZMod 4)).prod ⊤
  | 2, 0 => (AddSubgroup.zmultiples (2 : ZMod 4)).prod ⊤
  | _, 0 => (⊥ : AddSubgroup (ZMod 4)).prod ⊤
  | 0, 1 => (⊤ : AddSubgroup (ZMod 4)).prod ⊥
  | 1, 1 => AddSubgroup.zmultiples (2, 3)
  | 2, 1 => AddSubgroup.closure {(2, 0), (1, 3)}
  | _, 1 => AddSubgroup.zmultiples (2, 3)
  | 0, 2 => (⊤ : AddSubgroup (ZMod 4)).prod (AddSubgroup.zmultiples (3 : ZMod 6))
  | 1, 2 => AddSubgroup.zmultiples (0, 3)
  | 2, 2 => (AddSubgroup.zmultiples (2 : ZMod 4)).prod (AddSubgroup.zmultiples (3 : ZMod 6))
  | _, 2 => (⊥ : AddSubgroup (ZMod 4)).prod (AddSubgroup.zmultiples (3 : ZMod 6))
  | 0, 3 => (⊤ : AddSubgroup (ZMod 4)).prod (AddSubgroup.zmultiples (2 : ZMod 6))
  | 1, 3 => AddSubgroup.closure {(0, 2), (2, 1)}
  | 2, 3 => AddSubgroup.closure {(0, 2), (1, 1)}
  | _, 3 => AddSubgroup.closure {(0, 2), (2, 1)}
  | 0, 4 => (⊤ : AddSubgroup (ZMod 4)).prod (AddSubgroup.zmultiples (3 : ZMod 6))
  | 1, 4 => (⊥ : AddSubgroup (ZMod 4)).prod (AddSubgroup.zmultiples (3 : ZMod 6))
  | 2, 4 => AddSubgroup.closure {(0, 3), (2, 0)}
  | _, 4 => AddSubgroup.zmultiples (0, 3)
  | 0, _ => (⊤ : AddSubgroup (ZMod 4)).prod ⊥
  | 1, _ => AddSubgroup.zmultiples (2, 3)
  | 2, _ => AddSubgroup.closure {(2, 0), (1, 3)}
  | _, _ => AddSubgroup.zmultiples (2, 3)
private lemma mem_zmultiples_prod4x6_iff (g x : ZMod 4 × ZMod 6) :
    x ∈ AddSubgroup.zmultiples g ↔ ∃ k : Fin 12, k.val • g = x :=
  mem_zmultiples_iff_exists_fin 12 (by revert g; decide) x
private lemma mem_zmultiples_zmod4_iff (g x : ZMod 4) :
    x ∈ AddSubgroup.zmultiples g ↔ ∃ k : Fin 4, k.val • g = x :=
  mem_zmultiples_iff_exists_fin 4 (by revert g; decide) x
private lemma mem_zmultiples_zmod6_iff (g x : ZMod 6) :
    x ∈ AddSubgroup.zmultiples g ↔ ∃ k : Fin 6, k.val • g = x :=
  mem_zmultiples_iff_exists_fin 6 (by revert g; decide) x
private lemma closure_20_13_eq :
    AddSubgroup.closure ({(2, 0), (1, 3)} : Set (ZMod 4 × ZMod 6)) =
      AddSubgroup.zmultiples (1, 3) :=
  le_antisymm ((AddSubgroup.closure_le _).mpr <| by
      rintro _ (rfl | rfl)
      · exact ⟨2, by decide⟩
      · exact AddSubgroup.mem_zmultiples _)
    ((AddSubgroup.zmultiples_le).mpr (AddSubgroup.subset_closure (Or.inr rfl)))
private lemma closure_02_21_eq :
    AddSubgroup.closure ({(0, 2), (2, 1)} : Set (ZMod 4 × ZMod 6)) =
      AddSubgroup.zmultiples (2, 1) :=
  le_antisymm ((AddSubgroup.closure_le _).mpr <| by
      rintro _ (rfl | rfl)
      · exact ⟨2, by decide⟩
      · exact AddSubgroup.mem_zmultiples _)
    ((AddSubgroup.zmultiples_le).mpr (AddSubgroup.subset_closure (Or.inr rfl)))
private lemma closure_02_11_eq :
    AddSubgroup.closure ({(0, 2), (1, 1)} : Set (ZMod 4 × ZMod 6)) =
      AddSubgroup.zmultiples (1, 1) :=
  le_antisymm ((AddSubgroup.closure_le _).mpr <| by
      rintro _ (rfl | rfl)
      · exact ⟨8, by decide⟩
      · exact AddSubgroup.mem_zmultiples _)
    ((AddSubgroup.zmultiples_le).mpr (AddSubgroup.subset_closure (Or.inr rfl)))
private lemma closure_03_20_eq :
    AddSubgroup.closure ({(0, 3), (2, 0)} : Set (ZMod 4 × ZMod 6)) =
      (AddSubgroup.zmultiples (2 : ZMod 4)).prod (AddSubgroup.zmultiples (3 : ZMod 6)) := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr <| by
      rintro _ (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
      · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨kx, rfl⟩ := (mem_zmultiples_zmod4_iff 2 x).mp hx
  obtain ⟨ky, rfl⟩ := (mem_zmultiples_zmod6_iff 3 y).mp hy
  simpa using add_mem
    (nsmul_mem (AddSubgroup.subset_closure (Or.inr rfl) :
      ((2 : ZMod 4), (0 : ZMod 6)) ∈ _) kx.val)
    (nsmul_mem (AddSubgroup.subset_closure (Or.inl rfl) :
      ((0 : ZMod 4), (3 : ZMod 6)) ∈ _) ky.val)
private lemma mem_discreteTorusTableSubgroup_iff (A : ZMod 4) (B : ZMod 6)
    (x : ZMod 4 × ZMod 6) :
    x ∈ discreteTorusTableSubgroup A B ↔
      (3 * A.val * x.1.val + 2 * B.val * x.2.val) % 12 = 0 := by
  fin_cases A <;> fin_cases B <;>
    dsimp only [discreteTorusTableSubgroup, ZMod.val] <;>
    simp only [closure_20_13_eq, closure_02_21_eq, closure_02_11_eq, closure_03_20_eq,
      AddSubgroup.mem_top, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
      mem_zmultiples_prod4x6_iff, mem_zmultiples_zmod4_iff, mem_zmultiples_zmod6_iff] <;>
    revert x <;> decide
/-- Complete 24-case Table 1 classification: `\Omega(p)` pulled back
along `zmodProdDualEquiv 4 6` equals `discreteTorusTableSubgroup (p₁.1 - p₂.1) (p₁.2 - p₂.2)`. -/
theorem omegaSubgroup_torus4x6TwoPointPMF_comap (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ : ZMod 4 × ZMod 6) :
    (omegaSubgroup (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂)).toAddSubgroup.comap
      (zmodProdDualEquiv 4 6).toAddMonoidHom =
        discreteTorusTableSubgroup (p₁.1 - p₂.1) (p₁.2 - p₂.2) := by
  ext ⟨η, ζ⟩
  change Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ)) ∈
    omegaSubgroup (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂) ↔ _
  rw [mem_omegaSubgroup_torus4x6TwoPointPMF_iff, mem_discreteTorusTableSubgroup_iff]
/-- None of the 24 subgroups in Table 1 is the trivial subgroup `⊥`. -/
theorem discreteTorusTableSubgroup_ne_bot (A : ZMod 4) (B : ZMod 6) :
    discreteTorusTableSubgroup A B ≠ ⊥ := by
  have hex : ∀ p : ZMod 4 × ZMod 6,
      (3 * p.1.val * (2 : ZMod 4).val + 2 * p.2.val * (0 : ZMod 6).val) % 12 = 0 ∨
      (3 * p.1.val * (0 : ZMod 4).val + 2 * p.2.val * (3 : ZMod 6).val) % 12 = 0 ∨
      (3 * p.1.val * (2 : ZMod 4).val + 2 * p.2.val * (3 : ZMod 6).val) % 12 = 0 := by decide
  intro hbot
  rcases hex (A, B) with h | h | h
  · have hm := (mem_discreteTorusTableSubgroup_iff A B ((2 : ZMod 4), (0 : ZMod 6))).mpr h
    rw [hbot, AddSubgroup.mem_bot] at hm; revert hm; decide
  · have hm := (mem_discreteTorusTableSubgroup_iff A B ((0 : ZMod 4), (3 : ZMod 6))).mpr h
    rw [hbot, AddSubgroup.mem_bot] at hm; revert hm; decide
  · have hm := (mem_discreteTorusTableSubgroup_iff A B ((2 : ZMod 4), (3 : ZMod 6))).mpr h
    rw [hbot, AddSubgroup.mem_bot] at hm; revert hm; decide
/-- Every two-point walk on `ZMod 4 × ZMod 6` has nontrivial phase subgroup `\Omega(p) \ne \bot`. -/
theorem omegaSubgroup_torus4x6TwoPointPMF_ne_bot (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hq : q₁ + q₂ = 1) (p₁ p₂ : ZMod 4 × ZMod 6) :
    omegaSubgroup (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂) ≠ ⊥ := by
  intro hbot
  have hcomap := omegaSubgroup_torus4x6TwoPointPMF_comap q₁ q₂ hq₁ hq₂ hq p₁ p₂
  rw [hbot] at hcomap
  have hbot' :
      (⊥ : Subgroup (PontryaginDual (Multiplicative (ZMod 4 × ZMod 6)))).toAddSubgroup.comap
        (zmodProdDualEquiv 4 6).toAddMonoidHom = ⊥ := by
    ext x; change Additive.toMul (zmodProdDualEquiv 4 6 x) = 1 ↔ x = 0
    refine ⟨fun h ↦ (map_eq_zero_iff (zmodProdDualEquiv 4 6)
      (zmodProdDualEquiv 4 6).injective).mp (Additive.toMul.injective h),
      fun h ↦ by rw [h, map_zero]; rfl⟩
  exact discreteTorusTableSubgroup_ne_bot (p₁.1 - p₂.1) (p₁.2 - p₂.2) (hcomap.symm.trans hbot')
/-- `ZMod 4 × ZMod 6` admits no two-point random walk that is simultaneously irreducible and
aperiodic. -/
theorem not_isIrreducible_and_isAperiodic_torus4x6TwoPointPMF (q₁ q₂ : ℝ) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1) (p₁ p₂ : ZMod 4 × ZMod 6) :
    ¬ (IsIrreducible (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂) ∧
      IsAperiodic (torus4x6TwoPointPMF q₁ q₂ hq₁ hq₂ hq p₁ p₂)) := fun ⟨hirr, hap⟩ ↦
  omegaSubgroup_torus4x6TwoPointPMF_ne_bot q₁ q₂ hq₁ hq₂ hq p₁ p₂
    (omegaSubgroup_eq_bot_of_isIrreducible_of_isAperiodic hirr hap)
/-- Equal-weight two-point walk on `ZMod k × ZMod l` supported on `(1, 1)` and `(0, 0)`. -/
def coprimeTorusTwoPointPMF (k l : ℕ) : PMF (ZMod k × ZMod l) :=
  mkTwoPointPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (1, 1) (0, 0)
@[simp] theorem support_coprimeTorusTwoPointPMF (k l : ℕ) :
    (coprimeTorusTwoPointPMF k l).support = {(1, 1), (0, 0)} :=
  support_mkTwoPointPMF (by norm_num) (by norm_num) (by norm_num) (1, 1) (0, 0)
/-- Whenever `gcd(k, l) = 1`, `coprimeTorusTwoPointPMF k l` on `ZMod k × ZMod l` is both
irreducible and aperiodic. -/
theorem isIrreducible_and_isAperiodic_coprimeTorusTwoPointPMF {k l : ℕ} [NeZero k] [NeZero l]
    (hcop : Nat.Coprime k l) :
    IsIrreducible (coprimeTorusTwoPointPMF k l) ∧ IsAperiodic (coprimeTorusTwoPointPMF k l) := by
  refine isIrreducible_and_isAperiodic_of_walkSubgroup_eq_top ?_
  rw [coprimeTorusTwoPointPMF, walkSubgroup_mkTwoPointPMF (by norm_num) (by norm_num) (by norm_num),
    Prod.mk_zero_zero, sub_zero, eq_top_iff]
  intro xy _
  let e : ZMod (k * l) ≃+* ZMod k × ZMod l := ZMod.chineseRemainder hcop
  let z : ZMod (k * l) := e.symm xy
  have hz : e (z.val • (1 : ZMod (k * l))) = xy := by
    rw [nsmul_one, ZMod.natCast_zmod_val]; exact e.apply_symm_apply xy
  rw [map_nsmul, map_one] at hz
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z.val, (natCast_zsmul (1, 1) z.val).trans hz⟩

/-! #### Concrete Irreducible Periodic Walk on `ZMod 4 × ZMod 6` (`lines 1638–1646`) -/
/-- Concrete two-point walk on `ZMod 4 × ZMod 6` with `q₁ = q₂ = 1/2`, `p₁ = (1, 1)`,
`p₂ = (0, 3)`. -/
def goodTorusWalkPMF : PMF (ZMod 4 × ZMod 6) :=
  torus4x6TwoPointPMF (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (1, 1) (0, 3)
/-- Under `zmodProdDualEquiv 4 6`, `\Omega(\mathrm{goodTorusWalkPMF})` equals `{0} × 3ℤ₆`. -/
theorem omegaSubgroup_goodTorusWalkPMF_comap :
    (omegaSubgroup goodTorusWalkPMF).toAddSubgroup.comap (zmodProdDualEquiv 4 6).toAddMonoidHom =
      (⊥ : AddSubgroup (ZMod 4)).prod (AddSubgroup.zmultiples (3 : ZMod 6)) := by
  rw [goodTorusWalkPMF, omegaSubgroup_torus4x6TwoPointPMF_comap]; rfl
/-- The walk subgroup `G_p` of `goodTorusWalkPMF` equals `⟨(1, 4)⟩`. -/
theorem walkSubgroup_goodTorusWalkPMF :
    walkSubgroup goodTorusWalkPMF = AddSubgroup.zmultiples ((1 : ZMod 4), (4 : ZMod 6)) := by
  rw [goodTorusWalkPMF, torus4x6TwoPointPMF_eq,
    walkSubgroup_mkTwoPointPMF (by norm_num) (by norm_num) (by norm_num),
    show ((1 : ZMod 4), (1 : ZMod 6)) - (0, 3) = (1, 4) by decide]
private lemma mem_zmultiples_14_prod_iff (uv : ZMod 4 × ZMod 6) :
    uv ∈ AddSubgroup.zmultiples ((1 : ZMod 4), (4 : ZMod 6)) ↔ Even uv.2.val := by
  rw [mem_zmultiples_prod4x6_iff]; revert uv; decide
private lemma card_walkSubgroup_goodTorusWalkPMF :
    Nat.card (walkSubgroup goodTorusWalkPMF) = 12 := by
  classical
  rw [walkSubgroup_goodTorusWalkPMF, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter fun uv : ZMod 4 × ZMod 6 ↦ Even uv.2.val)
      fun uv ↦ by simp [mem_zmultiples_14_prod_iff]]; decide
private lemma card_omegaSubgroup_goodTorusWalkPMF :
    Nat.card (omegaSubgroup goodTorusWalkPMF) = 2 := by
  have hmul := card_omegaSubgroup_mul_card_walkSubgroup goodTorusWalkPMF
  have hG : Nat.card (ZMod 4 × ZMod 6) = 24 := by simp
  rw [card_walkSubgroup_goodTorusWalkPMF, hG] at hmul; omega
/-- `goodTorusWalkPMF` drives an irreducible random walk on `ZMod 4 × ZMod 6`. -/
theorem isIrreducible_goodTorusWalkPMF : IsIrreducible goodTorusWalkPMF := by
  refine isIrreducible_of_forall_exists_nsmul_mem
    (show ((1 : ZMod 4), (1 : ZMod 6)) ∈ goodTorusWalkPMF.support by simp [goodTorusWalkPMF])
    fun uv ↦ ?_
  have hex : ∀ uv : ZMod 4 × ZMod 6, ∃ k : Fin 2,
      Even (uv - k.val • ((1 : ZMod 4), (1 : ZMod 6))).2.val := by decide
  obtain ⟨k, hk⟩ := hex uv
  exact ⟨k.val, by rwa [walkSubgroup_goodTorusWalkPMF, mem_zmultiples_14_prod_iff]⟩
/-- `goodTorusWalkPMF` has period `2`. -/
theorem walkPeriod_goodTorusWalkPMF : walkPeriod goodTorusWalkPMF = 2 := by
  rw [← card_omegaSubgroup_eq_walkPeriod_of_isIrreducible isIrreducible_goodTorusWalkPMF,
    card_omegaSubgroup_goodTorusWalkPMF]
/-- `goodTorusWalkPMF` is not aperiodic. -/
theorem not_isAperiodic_goodTorusWalkPMF : ¬ IsAperiodic goodTorusWalkPMF := by
  rw [isAperiodic_iff, walkPeriod_goodTorusWalkPMF]; omega
/-- Dance function `\Theta_p(n, (x, y)) = 2` if `n + y.val` is even and `0` otherwise. -/
theorem danceFn_goodTorusWalkPMF (n : ℕ) (x : ZMod 4) (y : ZMod 6) :
    danceFn goodTorusWalkPMF n (x, y) = if Even (n + y.val) then 2 else 0 := by
  classical
  have heqv : (x, y) - n • ((0 : ZMod 4), (3 : ZMod 6)) ∈ walkSubgroup goodTorusWalkPMF ↔
      Even (n + y.val) := by
    rw [walkSubgroup_goodTorusWalkPMF, mem_zmultiples_14_prod_iff]
    have hmod : ((x, y) - n • ((0 : ZMod 4), (3 : ZMod 6))).2 = y - (n % 2) • (3 : ZMod 6) := by
      simp only [Prod.smul_snd, Prod.snd_sub]; congr 1
      conv_lhs => rw [← Nat.mod_add_div n 2]
      rw [add_nsmul, mul_comm, mul_nsmul', show 2 • (3 : ZMod 6) = 0 by decide, nsmul_zero,
        add_zero]
    rw [hmod]
    have hparity : ∀ r : Fin 2, ∀ y : ZMod 6,
        (Even (y - r.val • (3 : ZMod 6)).val ↔ Even (r.val + y.val)) := by decide
    have hr := hparity ⟨n % 2, Nat.mod_lt n (by omega)⟩ y
    dsimp only at hr; rw [hr, Nat.even_iff, Nat.even_iff]; omega
  rw [danceFn_eq_ite_card_omegaSubgroup
    (show ((0 : ZMod 4), (3 : ZMod 6)) ∈ goodTorusWalkPMF.support by simp [goodTorusWalkPMF]),
    card_omegaSubgroup_goodTorusWalkPMF]
  by_cases h : Even (n + y.val)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (heqv.mpr h) hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h hc]; norm_num
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd (heqv.mp hc) h,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
/-- Exact spectral radius `\max_{\xi \notin \Omega(p)} |\widehat{p}(\xi)| = \sqrt{2 + \sqrt{3}} / 2`
for `goodTorusWalkPMF`. -/
theorem sSup_norm_fourierTransform_compl_goodTorusWalkPMF :
    sSup ((fun ξ ↦ ‖fourierTransform goodTorusWalkPMF ξ‖) ''
      (omegaSubgroup goodTorusWalkPMF : Set _)ᶜ) = Real.sqrt (2 + Real.sqrt 3) / 2 := by
  have hnorm (η : ZMod 4) (ζ : ZMod 6) :
      ‖fourierTransform goodTorusWalkPMF (Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ)))‖ =
        Real.sqrt (2 + 2 * Real.cos (2 * Real.pi *
          ((((3 * (3 : ZMod 4).val * η.val + 2 * (2 : ZMod 6).val * ζ.val : ℕ) : ZMod 12)).val :
            ℝ) / (12 : ℕ))) / 2 := by
    rw [goodTorusWalkPMF, torus4x6TwoPointPMF_eq, fourierTransform_mkTwoPointPMF]
    let u : Circle := Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ)) (ofAdd (1, 1))
    let v : Circle := Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ)) (ofAdd (0, 3))
    have h1 : ((1 / 2 : ℝ) : ℂ) * charEval (Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ))) (1, 1) +
        ((1 / 2 : ℝ) : ℂ) * charEval (Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ))) (0, 3) =
        (1 / 2 : ℂ) * ((u : ℂ) + (v : ℂ)) := by
      rw [charEval_def, charEval_def]; push_cast; ring
    rw [h1]; refine norm_half_add_circle_eq ?_
    have huv : u⁻¹ * v = Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ))
        (ofAdd ((0, 3) - (1, 1))) := by
      change (Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ)) (ofAdd (1, 1)))⁻¹ *
        Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ)) (ofAdd (0, 3)) = _
      rw [ofAdd_sub, map_div, div_eq_inv_mul, mul_comm]
    rw [huv, toMul_zmodProdDualEquiv_apply, toMul_zmodDualEquiv_eq_toCircle,
      toMul_zmodDualEquiv_eq_toCircle,
      show ((0 : ZMod 4), (3 : ZMod 6)) - (1, 1) = (3, 2) by decide,
      toCircle_prod_4_6_eq_toCircle_12, ZMod.toCircle_eq_circleExp]
    congr 1; push_cast; ring
  have hbounds : ∀ p : ZMod 4 × ZMod 6,
      (3 * ((1 : ZMod 4) - 0).val * p.1.val + 2 * ((1 : ZMod 6) - 3).val * p.2.val) % 12 ≠ 0 →
        1 ≤ (((3 * (3 : ZMod 4).val * p.1.val + 2 * (2 : ZMod 6).val * p.2.val : ℕ) :
          ZMod 12)).val ∧
        (((3 * (3 : ZMod 4).val * p.1.val + 2 * (2 : ZMod 6).val * p.2.val : ℕ) :
          ZMod 12)).val < 12 := by decide
  have hcos6 : 2 + 2 * Real.cos (2 * Real.pi / (12 : ℕ)) = 2 + Real.sqrt 3 := by
    push_cast; rw [show 2 * Real.pi / 12 = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
  rw [← hcos6]
  refine sSup_fourierCompl_eq_of_isGreatest
    ⟨Additive.toMul (zmodProdDualEquiv 4 6 (1, 4)), ?_, ?_⟩ fun χ hχ ↦ ?_
  · rw [goodTorusWalkPMF, mem_omegaSubgroup_torus4x6TwoPointPMF_iff]; decide
  · rw [hnorm, show (((3 * (3 : ZMod 4).val * (1 : ZMod 4).val +
      2 * (2 : ZMod 6).val * (4 : ZMod 6).val : ℕ) : ZMod 12)).val = 1 by decide]
    push_cast; ring_nf
  · obtain ⟨⟨η, ζ⟩, hηζ⟩ := (zmodProdDualEquiv 4 6).surjective (Additive.ofMul χ)
    have hχeq : Additive.toMul (zmodProdDualEquiv 4 6 (η, ζ)) = χ := congrArg Additive.toMul hηζ
    have hnot :
        (3 * ((1 : ZMod 4) - 0).val * η.val + 2 * ((1 : ZMod 6) - 3).val * ζ.val) % 12 ≠ 0 :=
      fun h0 ↦ hχ (hχeq ▸ (mem_omegaSubgroup_torus4x6TwoPointPMF_iff (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (1, 1) (0, 3) η ζ).mpr h0)
    obtain ⟨hm1, hm12⟩ := hbounds (η, ζ) hnot
    rw [← hχeq, hnorm]; gcongr; exact cos_two_pi_mul_div_le (by omega) hm1 hm12
/-- Strict numerical bound `< 0.966` on the spectral radius of `goodTorusWalkPMF`. -/
theorem sSup_norm_fourierTransform_compl_goodTorusWalkPMF_lt :
    sSup ((fun ξ ↦ ‖fourierTransform goodTorusWalkPMF ξ‖) ''
      (omegaSubgroup goodTorusWalkPMF : Set _)ᶜ) < (0.966 : ℝ) := by
  rw [sSup_norm_fourierTransform_compl_goodTorusWalkPMF]
  have hs3 : Real.sqrt 3 < (1.732624 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs : Real.sqrt (2 + Real.sqrt 3) < 2 * (0.966 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  linarith
/-- `finiteSpectralRadius goodTorusWalkPMF = √(2 + √3) / 2`. -/
theorem finiteSpectralRadius_goodTorusWalkPMF :
    finiteSpectralRadius goodTorusWalkPMF = Real.sqrt (2 + Real.sqrt 3) / 2 := by
  rw [finiteSpectralRadius_def]; exact sSup_norm_fourierTransform_compl_goodTorusWalkPMF
/-- `finiteSpectralRadius goodTorusWalkPMF < 0.966`. -/
theorem finiteSpectralRadius_goodTorusWalkPMF_lt :
    finiteSpectralRadius goodTorusWalkPMF < (0.966 : ℝ) := by
  rw [finiteSpectralRadius_def]; exact sSup_norm_fourierTransform_compl_goodTorusWalkPMF_lt
/-- Quantitative uniform local limit bound for `goodTorusWalkPMF` in terms of
`finiteSpectralRadius`. -/
theorem convPow_goodTorusWalkPMF_sub_le (n : ℕ) (x : ZMod 4) (y : ZMod 6) :
    |(convPow goodTorusWalkPMF n (x, y)).toReal -
      (if Even (n + y.val) then (1 / 12 : ℝ) else 0)| ≤
        (11 / 12 : ℝ) * finiteSpectralRadius goodTorusWalkPMF ^ n := by
  have hbd := convPow_sub_danceFn_div_card_le_sharp goodTorusWalkPMF n (x, y)
  have hG : Nat.card (ZMod 4 × ZMod 6) = 24 := by simp
  rw [danceFn_goodTorusWalkPMF, card_walkSubgroup_goodTorusWalkPMF, hG] at hbd
  have h1 : (if Even (n + y.val) then (2 : ℝ) else 0) / (24 : ℕ) =
      if Even (n + y.val) then (1 / 12 : ℝ) else 0 := by split_ifs <;> norm_num
  rw [h1] at hbd; norm_num at hbd ⊢; exact hbd
/-- Concrete quantitative uniform local limit bound for `goodTorusWalkPMF` with exact rate
`(\sqrt{2 + \sqrt{3}} / 2)^n`. -/
theorem convPow_goodTorusWalkPMF_sub_le_exact (n : ℕ) (x : ZMod 4) (y : ZMod 6) :
    |(convPow goodTorusWalkPMF n (x, y)).toReal -
      (if Even (n + y.val) then (1 / 12 : ℝ) else 0)| ≤
        (11 / 12 : ℝ) * (Real.sqrt (2 + Real.sqrt 3) / 2) ^ n := by
  have hbd := convPow_sub_danceFn_div_card_le_sSup goodTorusWalkPMF n (x, y)
  have hG : Nat.card (ZMod 4 × ZMod 6) = 24 := by simp
  rw [danceFn_goodTorusWalkPMF, card_walkSubgroup_goodTorusWalkPMF, hG,
    sSup_norm_fourierTransform_compl_goodTorusWalkPMF] at hbd
  have h1 : (if Even (n + y.val) then (2 : ℝ) else 0) / (24 : ℕ) =
      if Even (n + y.val) then (1 / 12 : ℝ) else 0 := by split_ifs <;> norm_num
  rw [h1] at hbd; norm_num at hbd ⊢; exact hbd
/-- Strict numerical uniform local limit bound `< (11 / 12) \cdot 0.966^n` (`n ≥ 1`) for
`goodTorusWalkPMF`. -/
theorem convPow_goodTorusWalkPMF_sub_lt_num {n : ℕ} (hn : 1 ≤ n) (x : ZMod 4) (y : ZMod 6) :
    |(convPow goodTorusWalkPMF n (x, y)).toReal -
      (if Even (n + y.val) then (1 / 12 : ℝ) else 0)| < (11 / 12 : ℝ) * (0.966 : ℝ) ^ n := by
  have hbd := convPow_goodTorusWalkPMF_sub_le_exact n x y
  have hlt : Real.sqrt (2 + Real.sqrt 3) / 2 < (0.966 : ℝ) :=
    sSup_norm_fourierTransform_compl_goodTorusWalkPMF ▸
      sSup_norm_fourierTransform_compl_goodTorusWalkPMF_lt
  have hpow : (Real.sqrt (2 + Real.sqrt 3) / 2) ^ n < (0.966 : ℝ) ^ n :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  linarith
end DiscreteTorus

end Papers.arxiv_2507_00399
end
