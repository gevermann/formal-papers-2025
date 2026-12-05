module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Elvira, Théo Guyard, Cédric Herzet,
   "A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary
   Material", arXiv:2506.03974, https://arxiv.org/abs/2506.03974. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2506_03974.Parameters

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Conjugate, Subdifferential, and Proximal Operator of the Regularizer

Closed-form characterization of the Legendre–Fenchel conjugate $g^\star$, its effective domain
$\mathrm{dom}\,g^\star$, its zero level set, its subdifferential $\partial g^\star$, and its
proximal operator $\mathrm{prox}_{\gamma g^\star}$ for the sparsity-inducing regularizer
$g(x) = \lambda \|x\|_0 + h(x)$, formalized under standard Lean axioms for Elvira, Guyard, and
Herzet (`arXiv:2506.03974`).

## Main declarations

- **Conjugate formula, effective domain, and zero level set**:
  `fenchelConjugate_regFun_eq`, `mem_dom_fenchelConjugate_regFun_iff`,
  `dom_fenchelConjugate_regFun_eq`, `fenchelConjugate_regFun_eq_zero_iff`,
  `lt_fenchelConjugate_h_of_pertSlope_lt_of_nonneg`,
  `fenchelConjugate_regFun_eq_sub_of_pertSlope_lt`,
  `fenchelConjugate_regFun_eq_sub_of_pertSlope_lt_abs`,
  `le_fenchelConjugate_h_of_pertSlope_le`, `fenchelConjugate_regFun_eq_sub_of_pertSlope_le`.
- **Subdifferential of $g^\star$**:
  `subdifferential_fenchelConjugate_regFun_of_eq_zero`,
  `subdifferential_fenchelConjugate_regFun_of_abs_lt`,
  `subdifferential_fenchelConjugate_regFun_of_abs_eq`,
  `subdifferential_fenchelConjugate_regFun_of_lt_abs`,
  `subdifferential_fenchelConjugate_regFun`.
- **Proximal operator of $g^\star$**:
  `proximalOp_fenchelConjugate_regFun_of_abs_le`,
  `proximalOp_fenchelConjugate_regFun_of_lt_abs_le`,
  `proximalOp_fenchelConjugate_regFun_of_lt`,
  `proximalOp_fenchelConjugate_regFun`,
  `proximalOp_fenchelConjugate_regFun_pos`.

## Source correspondence

- `sections/implementation.tex`:
  `\label{sec:characterisation-g*}`, `\label{eq:prop:operator-prox-gstar}`.
- `sections/proofs-conj-g.tex`:
  `\label{app:proofs-g*}`,
  `\label{proof:operator-prox-g*}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2506_03974

/-! ### Private algebraic and order helpers -/

section PrivateHelpers

private lemma le_iSup_mem {P : ℝ → Prop} (f : ℝ → EReal) {v : ℝ} (hv : P v) :
    f v ≤ ⨆ (u : ℝ) (_ : P u), f u :=
  (le_iSup (fun _ : P v ↦ f v) hv).trans
    (le_iSup (fun u : ℝ ↦ ⨆ (_ : P u), f u) v)

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ x) :
    x = ⊤ := by
  by_contra hne
  rcases eq_or_ne x ⊥ with rfl | hbot
  · exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  · have hlt : x < ((x.toReal + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hne hbot, EReal.coe_lt_coe_iff]
      exact lt_add_one x.toReal
    exact not_le_of_gt hlt (h (x.toReal + 1))

private lemma ereal_sub_coe_le_iff (x a : EReal) (c : ℝ) :
    x - (c : EReal) ≤ a ↔ x ≤ a + (c : EReal) := by
  induction x with
  | bot => simp
  | top =>
    induction a with
    | bot => simp
    | coe ra => simp [← EReal.coe_add]
    | top => simp
  | coe rx =>
    induction a with
    | bot => simp [← EReal.coe_sub]
    | coe ra =>
      rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact sub_le_iff_le_add
    | top => simp

private lemma ereal_le_sub_coe_iff (a x : EReal) (c : ℝ) :
    a ≤ x - (c : EReal) ↔ a + (c : EReal) ≤ x := by
  induction x with
  | bot =>
    induction a with
    | bot => simp
    | coe ra => simp [← EReal.coe_add]
    | top => simp
  | top => simp
  | coe rx =>
    induction a with
    | bot => simp
    | coe ra =>
      rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact le_sub_iff_add_le
    | top => simp [← EReal.coe_sub]

private lemma ereal_coe_sub_add_eq_sub_sub (r lam : ℝ) (y : EReal) :
    (r : EReal) - ((lam : EReal) + y) = ((r : EReal) - y) - (lam : EReal) := by
  induction y with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub]
    ring_nf
  | top => simp

private lemma ereal_coe_sub_eq_neg_sub_coe (r : ℝ) (y : EReal) :
    (r : EReal) - y = -(y - (r : EReal)) := by
  induction y with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg, neg_sub]
  | top => simp

private lemma ereal_neg_iInf {ι : Sort*} (f : ι → EReal) :
    -(⨅ i, f i) = ⨆ i, -(f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.neg_le_neg_iff.2 (iInf_le f i))
  rw [← EReal.neg_le_neg_iff, neg_neg]
  refine le_iInf fun i ↦ ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact le_iSup (fun j ↦ -(f j)) i

private lemma ereal_iSup_sub_coe {ι : Sort*} (f : ι → EReal) (c : ℝ) :
    (⨆ i, f i) - (c : EReal) = ⨆ i, (f i - (c : EReal)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.sub_le_sub (le_iSup f i) le_rfl)
  rw [ereal_sub_coe_le_iff]
  exact iSup_le fun i ↦ (ereal_sub_coe_le_iff (f i) _ c).1
    (le_iSup (fun j ↦ f j - (c : EReal)) i)

private lemma ereal_max_zero_sub_eq_zero_iff (a : EReal) (c : ℝ) :
    max (0 : EReal) (a - (c : EReal)) = 0 ↔ a ≤ (c : EReal) := by
  rw [max_eq_left_iff, ereal_sub_coe_le_iff, zero_add]

private lemma ereal_max_zero_sub_ne_top_iff (a : EReal) (c : ℝ) :
    max (0 : EReal) (a - (c : EReal)) ≠ ⊤ ↔ a ≠ ⊤ := by
  induction a with
  | bot => simp
  | coe r => simp [← EReal.coe_sub]
  | top => simp

private lemma ereal_max_zero_sub_eq_self {a : EReal} {c : ℝ} (hc : (c : EReal) ≤ a) :
    max (0 : EReal) (a - (c : EReal)) = a - (c : EReal) :=
  max_eq_right ((ereal_le_sub_coe_iff 0 a c).2 (by simpa using hc))

private lemma ereal_sub_coe_ne_bot {a : EReal} (ha : a ≠ ⊥) (c : ℝ) :
    a - (c : EReal) ≠ ⊥ := by
  induction a with
  | bot => exact absurd rfl ha
  | coe r => simp [← EReal.coe_sub]
  | top => simp

private lemma coe_nnreal_ereal (γ : ℝ≥0) : (γ : EReal) = ((γ : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal, max_eq_left γ.coe_nonneg]

private lemma div_le_of_coe_le_add_coe_mul {a b c : ℝ} (hc : 0 < c) {μ : EReal}
    (hμ : 0 ≤ μ) (hle : (a : EReal) ≤ (b : EReal) + (c : EReal) * μ) :
    (((a - b) / c : ℝ) : EReal) ≤ μ := by
  induction μ with
  | bot => exact absurd hμ (not_le_of_gt (EReal.bot_lt_coe 0))
  | top => exact le_top
  | coe m =>
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hc]
    linarith

private lemma abs_mul_sign_eq (v : ℝ) : |v| * Real.sign v = v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · simp [abs_of_neg hv, Real.sign_of_neg hv]
  · simp
  · simp [abs_of_pos hv, Real.sign_of_pos hv]

private lemma abs_mul_sign_of_nonneg {τ v : ℝ} (hτ : 0 ≤ τ) (hv : v ≠ 0) :
    |τ * Real.sign v| = τ := by
  rcases lt_or_gt_of_ne hv with hv' | hv'
  · simp [Real.sign_of_neg hv', abs_of_nonneg hτ]
  · simp [Real.sign_of_pos hv', abs_of_nonneg hτ]

private lemma sign_mul_sign_of_pos {τ v : ℝ} (hτ : 0 < τ) (hv : v ≠ 0) :
    Real.sign (τ * Real.sign v) = Real.sign v := by
  rcases lt_or_gt_of_ne hv with hv' | hv'
  · have hneg : τ * (-1) < 0 := by linarith
    rw [Real.sign_of_neg hv']
    exact Real.sign_of_neg hneg
  · have hpos : 0 < τ * 1 := by linarith
    rw [Real.sign_of_pos hv']
    exact Real.sign_of_pos hpos

private lemma mem_subdifferential_neg_iff_of_even {φ : ℝ → EReal} (heven : Function.Even φ)
    (v x : ℝ) :
    x ∈ TauCeti.subdifferential (innerₗ ℝ) φ (-v) ↔
      -x ∈ TauCeti.subdifferential (innerₗ ℝ) φ v := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff, heven v]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h z
  · have hz := h (-z)
    rw [heven z] at hz
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hz ⊢
    rwa [show x * (-z - -v) = -x * (z - v) by ring] at hz
  · have hz := h (-z)
    rw [heven z] at hz
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hz ⊢
    rwa [show -x * (-z - v) = x * (z - -v) by ring] at hz

end PrivateHelpers

/-! ### Conjugate formula, effective domain, and zero level set -/

section ConjugateFormula

/-- Closed-form expression for the Legendre–Fenchel conjugate $g^\star$ of
$g(x) = \lambda \|x\|_0 + h(x)$: for all $\lambda, v \in \mathbb{R}$,
$g^\star(v) = \max\{0, h^\star(v) - \lambda\}$. -/
theorem fenchelConjugate_regFun_eq {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) (lam v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v =
      max (0 : EReal) (TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal)) := by
  rw [TauCeti.fenchelConjugate_apply]
  set F : ℝ → EReal := fun x ↦ ((innerₗ ℝ x v : ℝ) : EReal) - regFun h lam x
  have hsplit : (⨆ x : ℝ, F x) = max (F 0) (⨆ (x : ℝ) (_ : x ≠ 0), F x) := by
    refine le_antisymm (iSup_le fun x ↦ ?_) (max_le (le_iSup F 0) (iSup₂_le fun x _ ↦ le_iSup F x))
    by_cases hx : x = 0
    · subst hx
      exact le_max_left _ _
    · exact (le_iSup_mem F hx).trans (le_max_right _ _)
  have hF0 : F 0 = 0 := by
    simp [F, hh.apply_zero]
  let φ : ℝ → EReal := fun x ↦ h x + ((innerₗ ℝ x (-v) + 0 : ℝ) : EReal)
  have hφ_eq : ∀ x : ℝ, φ x = h x - ((innerₗ ℝ x v : ℝ) : EReal) := fun x ↦ by
    simp only [φ, map_neg, add_zero, EReal.coe_neg, sub_eq_add_neg]
  have hφ_conv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    (TauCeti.convex_epigraph_add_affine_iff (innerₗ ℝ) (-v) 0).2 hconv
  have hφ_bot : ∀ x : ℝ, φ x ≠ ⊥ := fun x ↦ by
    rw [hφ_eq x]
    exact ereal_sub_coe_ne_bot (hh.ne_bot x) (innerₗ ℝ x v)
  have hφ_two : ∃ a b : ℝ, a ≠ b ∧ φ a ≠ ⊤ ∧ φ b ≠ ⊤ := by
    obtain ⟨x₀, hx₀_pos, hx₀_top⟩ := hh.exists_pos_ne_top
    refine ⟨0, x₀, hx₀_pos.ne, ?_, ?_⟩
    · simp [φ, hh.apply_zero]
    · simp only [φ, map_neg, add_zero, EReal.coe_neg]
      exact EReal.add_ne_top hx₀_top (EReal.coe_ne_top _)
  have hpunc : (⨅ (x : ℝ) (_ : x ≠ 0), φ x) = ⨅ x : ℝ, φ x :=
    VariationalAnalysis.iInf_punctured_eq_iInf hφ_conv hφ_bot hφ_two 0
  have hFpunc : (⨆ (x : ℝ) (_ : x ≠ 0), F x) =
      TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal) := by
    have hcongr : (⨆ (x : ℝ) (_ : x ≠ 0), F x) =
        ⨆ (x : ℝ) (_ : x ≠ 0), (-(φ x) - (lam : EReal)) := by
      refine iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
      simp only [F, regFun_of_ne_zero h lam hx, hφ_eq x]
      rw [ereal_coe_sub_add_eq_sub_sub, ereal_coe_sub_eq_neg_sub_coe]
    rw [hcongr]
    simp_rw [← ereal_iSup_sub_coe, ← ereal_neg_iInf]
    rw [hpunc, ereal_neg_iInf, TauCeti.fenchelConjugate_apply]
    congr 1
    refine iSup_congr fun x ↦ ?_
    rw [hφ_eq x, ← ereal_coe_sub_eq_neg_sub_coe]
  rw [hsplit, hF0, hFpunc]

/-- Pointwise effective-domain equivalence $\mathrm{dom}\,g^\star = \mathrm{dom}\,h^\star$. -/
theorem mem_dom_fenchelConjugate_regFun_iff {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) (lam v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v ≠ ⊤ ↔
      TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤ := by
  rw [fenchelConjugate_regFun_eq hh hconv lam v]
  exact ereal_max_zero_sub_ne_top_iff _ lam

/-- Equality of effective domains $\mathrm{dom}\,g^\star = \mathrm{dom}\,h^\star$. -/
theorem dom_fenchelConjugate_regFun_eq {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)}) (lam : ℝ) :
    {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v ≠ ⊤} =
      {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h v ≠ ⊤} := by
  ext v
  exact mem_dom_fenchelConjugate_regFun_iff hh hconv lam v

/-- Zero level-set characterization of $g^\star$: for $\lambda > 0$,
$g^\star(v) = 0 \iff |v| \le \tau$. -/
theorem fenchelConjugate_regFun_eq_zero_iff {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v = 0 ↔ |v| ≤ pertSlope h lam := by
  have heven_g : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) |v| =
      TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v := by
    rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_neg hv, even_fenchelConjugate_regFun heven lam]
  rw [← heven_g, fenchelConjugate_regFun_eq hh hconv lam |v|, ereal_max_zero_sub_eq_zero_iff]
  constructor
  · intro hv_le
    have hle : ((|v| : ℝ) : EReal) ≤ pertSlopeEReal h lam := by
      rw [pertSlopeEReal_def]
      exact le_iSup_mem (fun u : ℝ ↦ (u : EReal)) ⟨abs_nonneg v, hv_le⟩
    rwa [← coe_pertSlope_eq_pertSlopeEReal hh hlam.le, EReal.coe_le_coe_iff] at hle
  · intro hv_le
    have htau_top := pertSlope_mem_dom_fenchelConjugate_h hh hlsc hconv hlam
    have hD_conv : Convex ℝ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} :=
      TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
    have h0_mem : (0 : ℝ) ∈ {u : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h u ≠ ⊤} := by
      simp [fenchelConjugate_h_zero hh]
    have hv_top : TauCeti.fenchelConjugate (innerₗ ℝ) h |v| ≠ ⊤ :=
      hD_conv.ordConnected.out h0_mem htau_top ⟨abs_nonneg v, hv_le⟩
    have hmono := monotoneOn_nonneg_fenchelConjugate_h hh ⟨abs_nonneg v, hv_top⟩
      ⟨pertSlope_nonneg hh hlam.le, htau_top⟩ hv_le
    exact hmono.trans (fenchelConjugate_h_pertSlope_le hh hlsc hconv hlam)

/-- Unconditional strict conjugate lower bound: for $\lambda \ge 0$ and $\tau < v$, we have
$\lambda < h^\star(v)$. -/
theorem lt_fenchelConjugate_h_of_pertSlope_lt_of_nonneg {h : ℝ → EReal} (hh : IsZeroMinimized h)
    {lam : ℝ} (hlam : 0 ≤ lam) {v : ℝ} (hv : pertSlope h lam < v) :
    (lam : EReal) < TauCeti.fenchelConjugate (innerₗ ℝ) h v := by
  by_contra! hle
  have hv0 : 0 ≤ v := (pertSlope_nonneg hh hlam).trans hv.le
  have hsub : (v : EReal) ≤ pertSlopeEReal h lam := by
    rw [pertSlopeEReal_def]
    exact le_iSup_mem (fun u : ℝ ↦ (u : EReal)) ⟨hv0, hle⟩
  rw [← coe_pertSlope_eq_pertSlopeEReal hh hlam, EReal.coe_le_coe_iff] at hsub
  linarith

/-- For $\lambda \ge 0$ and $\tau < v$, $g^\star(v) = h^\star(v) - \lambda$. -/
theorem fenchelConjugate_regFun_eq_sub_of_pertSlope_lt {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 ≤ lam) {v : ℝ} (hv : pertSlope h lam < v) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v =
      TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal) := by
  rw [fenchelConjugate_regFun_eq hh hconv lam v]
  exact ereal_max_zero_sub_eq_self (lt_fenchelConjugate_h_of_pertSlope_lt_of_nonneg hh hlam hv).le

/-- When $h$ is even, $\lambda \ge 0$, and $\tau < |v|$, $g^\star(v) = h^\star(v) - \lambda$. -/
theorem fenchelConjugate_regFun_eq_sub_of_pertSlope_lt_abs {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 ≤ lam) {v : ℝ} (hv : pertSlope h lam < |v|) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v =
      TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal) := by
  rcases le_or_gt 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0] at hv
    exact fenchelConjugate_regFun_eq_sub_of_pertSlope_lt hh hconv hlam hv
  · rw [abs_of_neg hv0] at hv
    rw [← even_fenchelConjugate_regFun heven lam, ← even_fenchelConjugate_h heven]
    exact fenchelConjugate_regFun_eq_sub_of_pertSlope_lt hh hconv hlam hv

/-- When $\tau < \beta$ and $\tau \le v$, we have $\lambda \le h^\star(v)$. -/
theorem le_fenchelConjugate_h_of_pertSlope_le {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hlt : (pertSlope h lam : EReal) < pertDomBound h)
    {v : ℝ} (hv : pertSlope h lam ≤ v) :
    (lam : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) h v := by
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · exact ((fenchelConjugate_h_eq_iff_eq_pertSlope hh hlsc hconv hlam hlt
      (pertSlope_nonneg hh hlam.le)).2 rfl).symm.le
  · exact (lt_fenchelConjugate_h_of_pertSlope_lt_of_nonneg hh hlam.le hv_lt).le

/-- When $\tau < \beta$ and $\tau \le v$, $g^\star(v) = h^\star(v) - \lambda$. -/
theorem fenchelConjugate_regFun_eq_sub_of_pertSlope_le {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) (hlt : (pertSlope h lam : EReal) < pertDomBound h)
    {v : ℝ} (hv : pertSlope h lam ≤ v) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v =
      TauCeti.fenchelConjugate (innerₗ ℝ) h v - (lam : EReal) := by
  rw [fenchelConjugate_regFun_eq hh hconv lam v]
  exact ereal_max_zero_sub_eq_self (le_fenchelConjugate_h_of_pertSlope_le hh hlsc hconv hlam hlt hv)

end ConjugateFormula

/-! ### Subdifferential of $g^\star$ -/

section SubdifferentialGStar

private lemma fenchelConjugate_regFun_eq_top_of_eq_zero_of_pos {h : ℝ → EReal}
    (hz : ∀ x : ℝ, h x = 0) (lam : ℝ) {v : ℝ} (hv : 0 < v) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v = ⊤ := by
  refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
  set x : ℝ := max 1 (r + lam + 1) / v
  have hx_pos : 0 < x := div_pos ((zero_lt_one).trans_le (le_max_left 1 _)) hv
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (regFun h lam) x v
  rw [regFun_of_ne_zero h lam hx_pos.ne', hz x, add_zero] at hsub
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub] at hsub
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
  have hmul : x * v = max 1 (r + lam + 1) := div_mul_cancel₀ _ hv.ne'
  linarith [le_max_right (1 : ℝ) (r + lam + 1)]

private lemma fenchelConjugate_regFun_eq_of_eq_zero {h : ℝ → EReal} (hh : IsZeroMinimized h)
    (heven : Function.Even h) (hz : ∀ x : ℝ, h x = 0) {lam : ℝ} (hlam : 0 ≤ lam) (v : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v = if v = 0 then 0 else ⊤ := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [← even_fenchelConjugate_regFun heven lam,
      fenchelConjugate_regFun_eq_top_of_eq_zero_of_pos hz lam (neg_pos.2 hv)]
    simp [hv.ne]
  · simp [fenchelConjugate_regFun_zero hh hlam]
  · simp [hv.ne', fenchelConjugate_regFun_eq_top_of_eq_zero_of_pos hz lam hv]

/-- Degenerate case $h \equiv 0$: for $\lambda \ge 0$, $\mathrm{dom}\,g^\star = \{0\}$ and
$\partial g^\star(0) = \mathbb{R}$. -/
theorem subdifferential_fenchelConjugate_regFun_of_eq_zero {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (heven : Function.Even h) (hz : ∀ x : ℝ, h x = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    {v : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v ≠ ⊤} = {0} ∧
      TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) 0 = Set.univ := by
  have hval := fenchelConjugate_regFun_eq_of_eq_zero hh heven hz hlam
  refine ⟨?_, ?_⟩
  · ext v
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hval v]
    by_cases hv : v = 0 <;> simp [hv]
  · ext y
    simp only [TauCeti.mem_subdifferential_iff, hval, ↓reduceIte, Set.mem_univ, iff_true]
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun v ↦ ?_⟩
    by_cases hv : v = 0 <;> simp [hv]

private lemma subdifferential_fenchelConjugate_regFun_of_nonneg_lt {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {v : ℝ} (hv0 : 0 ≤ v) (hlt : v < pertSlope h lam) :
    TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v = {0} := by
  set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
  let τ : ℝ := pertSlope h lam
  have hlt' : v < τ := hlt
  have hv_g0 : gStar v = 0 :=
    (fenchelConjugate_regFun_eq_zero_iff hh hlsc hconv heven hlam v).2
      (by rw [abs_of_nonneg hv0]; exact hlt.le)
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    let z₁ : ℝ := v + (τ - v) / 2
    let z₂ : ℝ := v - (τ - v) / 2
    have hz₁_le : |z₁| ≤ pertSlope h lam := by
      dsimp only [z₁, τ]
      rw [abs_le]
      constructor <;> linarith
    have hz₂_le : |z₂| ≤ pertSlope h lam := by
      dsimp only [z₂, τ]
      rw [abs_le]
      constructor <;> linarith
    have hz₁_g0 : gStar z₁ = 0 :=
      (fenchelConjugate_regFun_eq_zero_iff hh hlsc hconv heven hlam z₁).2 hz₁_le
    have hz₂_g0 : gStar z₂ = 0 :=
      (fenchelConjugate_regFun_eq_zero_iff hh hlsc hconv heven hlam z₂).2 hz₂_le
    have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hx z₁
    rw [hv_g0, hz₁_g0, zero_add, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
    have h2 := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hx z₂
    rw [hv_g0, hz₂_g0, zero_add, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at h2
    dsimp only [z₁, z₂, τ] at h1 h2
    have hx_le : x ≤ 0 := by nlinarith
    have hx_ge : 0 ≤ x := by nlinarith
    exact le_antisymm hx_le hx_ge
  · rintro rfl
    rw [TauCeti.mem_subdifferential_iff, hv_g0]
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ ?_⟩
    simpa using fenchelConjugate_regFun_nonneg hh lam z

/-- Interior subdifferential of $g^\star$: if $|v| < \tau$, then $\partial g^\star(v) = \{0\}$. -/
theorem subdifferential_fenchelConjugate_regFun_of_abs_lt {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {v : ℝ} (hv : |v| < pertSlope h lam) :
    TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v = {0} := by
  rcases le_or_gt 0 v with hv0 | hv0
  · exact subdifferential_fenchelConjugate_regFun_of_nonneg_lt hh hlsc hconv heven hlam hv0
      (by simpa [abs_of_nonneg hv0] using hv)
  · ext x
    rw [← neg_neg v, mem_subdifferential_neg_iff_of_even (even_fenchelConjugate_regFun heven lam),
      subdifferential_fenchelConjugate_regFun_of_nonneg_lt hh hlsc hconv heven hlam
        (neg_pos.2 hv0).le (by simpa [abs_of_neg hv0] using hv),
      Set.mem_singleton_iff, Set.mem_singleton_iff, neg_eq_zero]

private lemma subdifferential_fenchelConjugate_regFun_at_pertSlope {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0) :
    TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) (pertSlope h lam) =
      {t : ℝ | 0 ≤ t ∧ (t : EReal) ≤ pertLimit h lam} := by
  set τ : ℝ := pertSlope h lam
  set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
  set hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  have htau_pos : 0 < τ := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
  have htau_g0 : gStar τ = 0 :=
    (fenchelConjugate_regFun_eq_zero_iff hh hlsc hconv heven hlam τ).2 (by rw [abs_of_pos htau_pos])
  rcases eq_or_lt_of_le (pertSlope_le_pertDomBound hh hlam.le) with htau_eq_beta | htau_lt_beta
  · have hmu_top : pertLimit h lam = ⊤ := by
      by_cases hne_sub : (TauCeti.subdifferential (innerₗ ℝ) hStar τ).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hne_sub
        have hv₀_nonneg := nonneg_of_mem_subdifferential_pos (fenchelConjugate_h_zero hh)
          (fenchelConjugate_h_nonneg hh) htau_pos hv₀
        have hright : ∀ y, τ < y → hStar y = ⊤ := fun y hy ↦ by
          by_contra hy_top
          have hle := (le_pertDomBound_of_mem_dom_fenchelConjugate_h hh hy_top).trans_eq
            htau_eq_beta.symm
          rw [EReal.coe_le_coe_iff] at hle
          linarith
        have hray := VariationalAnalysis.Ici_subset_subdifferential_of_rightEndpoint
          (pertSlope_mem_dom_fenchelConjugate_h hh hlsc hconv hlam)
          ((inGamma0_fenchelConjugate_h hh).ne_bot τ) hright hv₀
        rw [pertLimit_eq_iSup ⟨v₀, hv₀⟩]
        refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
        exact (EReal.coe_le_coe_iff.2 (le_max_right v₀ r)).trans
          (le_iSup_mem (fun u : ℝ ↦ (u : EReal))
            ⟨hv₀_nonneg.trans (le_max_left v₀ r), hray (le_max_left v₀ r)⟩)
      · exact pertLimit_eq_top hne_sub
    rw [hmu_top]
    ext t
    simp only [Set.mem_ofPred_eq, le_top, and_true]
    refine ⟨nonneg_of_mem_subdifferential_pos (fenchelConjugate_regFun_zero hh hlam.le)
      (fenchelConjugate_regFun_nonneg hh lam) htau_pos, fun ht ↦ ?_⟩
    rw [TauCeti.mem_subdifferential_iff, htau_g0]
    refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ ?_⟩
    rcases le_or_gt z τ with hz | hz
    · have hmul : (innerₗ ℝ (z - τ) t : EReal) ≤ 0 := by
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_zero,
          EReal.coe_le_coe_iff]
        exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.2 hz)
      simpa using hmul.trans (fenchelConjugate_regFun_nonneg hh lam z)
    · have hz_top : gStar z = ⊤ := by
        by_contra hz_ne
        change TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) z ≠ ⊤ at hz_ne
        rw [mem_dom_fenchelConjugate_regFun_iff hh hconv] at hz_ne
        have hle := (le_pertDomBound_of_mem_dom_fenchelConjugate_h hh hz_ne).trans_eq
          htau_eq_beta.symm
        rw [EReal.coe_le_coe_iff] at hle
        linarith
      rw [hz_top]
      exact le_top
  · have htau_int_h : τ ∈ interior {z : ℝ | hStar z ≠ ⊤} :=
      Ioo_zero_pertDomBound_subset_interior_dom_fenchelConjugate_h hh hlsc hconv
        htau_pos htau_lt_beta
    have htau_int_g : τ ∈ interior {z : ℝ | gStar z ≠ ⊤} := by
      dsimp only [gStar]
      rw [dom_fenchelConjugate_regFun_eq hh hconv lam]
      exact htau_int_h
    have hsub_h := VariationalAnalysis.subdifferential_innerₗ_eq_Icc_of_mem_interior
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
      (inGamma0_fenchelConjugate_h hh).ne_bot htau_int_h
    have hsub_g := VariationalAnalysis.subdifferential_innerₗ_eq_Icc_of_mem_interior
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (regFun h lam))
      (inGamma0_fenchelConjugate_regFun hh hlam.le).ne_bot htau_int_g
    have hL_g : derivWithin (fun z ↦ (gStar z).toReal) (Set.Iio τ) τ = 0 := by
      have hev : (fun z ↦ (gStar z).toReal) =ᶠ[nhdsWithin τ (Set.Iio τ)] fun _ ↦ (0 : ℝ) := by
        refine Filter.eventually_of_mem (Ioo_mem_nhdsLT htau_pos) fun z hz ↦ ?_
        have hzg : gStar z = 0 :=
          (fenchelConjugate_regFun_eq_zero_iff hh hlsc hconv heven hlam z).2
            (by rw [abs_of_pos hz.1]; exact hz.2.le)
        simp [hzg]
      rw [hev.derivWithin_eq (by simp [htau_g0])]
      exact congrFun (derivWithin_const (Set.Iio τ) (0 : ℝ)) τ
    have htau_lt_beta' := htau_lt_beta
    rw [pertDomBound_def] at htau_lt_beta'
    simp only [lt_iSup_iff, exists_prop] at htau_lt_beta'
    obtain ⟨w, ⟨_, hw_top⟩, htau_w⟩ := htau_lt_beta'
    rw [EReal.coe_lt_coe_iff] at htau_w
    have htau_h_eq : hStar τ = (lam : EReal) :=
      (fenchelConjugate_h_eq_iff_eq_pertSlope hh hlsc hconv hlam htau_lt_beta htau_pos.le).2 rfl
    have hD_conv : Convex ℝ {u : ℝ | hStar u ≠ ⊤} :=
      TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
    have hR_g : derivWithin (fun z ↦ (gStar z).toReal) (Set.Ioi τ) τ =
        derivWithin (fun z ↦ (hStar z).toReal) (Set.Ioi τ) τ := by
      have hev : (fun z ↦ (gStar z).toReal) =ᶠ[nhdsWithin τ (Set.Ioi τ)]
          fun z ↦ (hStar z).toReal - lam := by
        refine Filter.eventually_of_mem (Ioo_mem_nhdsGT htau_w) fun z hz ↦ ?_
        have hzg : gStar z = hStar z - (lam : EReal) :=
          fenchelConjugate_regFun_eq_sub_of_pertSlope_lt hh hconv hlam.le hz.1
        have hz_top : hStar z ≠ ⊤ :=
          hD_conv.ordConnected.out (pertSlope_mem_dom_fenchelConjugate_h hh hlsc hconv hlam)
            hw_top ⟨hz.1.le, hz.2.le⟩
        have hz_bot : hStar z ≠ ⊥ := (inGamma0_fenchelConjugate_h hh).ne_bot z
        dsimp only
        rw [hzg, ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_sub]
        exact EReal.toReal_coe _
      have hat : (gStar τ).toReal = (hStar τ).toReal - lam := by
        simp [htau_g0, htau_h_eq]
      rw [hev.derivWithin_eq hat, derivWithin_sub_const]
    set R : ℝ := derivWithin (fun z ↦ (hStar z).toReal) (Set.Ioi τ) τ
    have hne_sub_h := VariationalAnalysis.nonempty_subdifferential_innerₗ_of_mem_interior
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
      (inGamma0_fenchelConjugate_h hh).ne_bot htau_int_h
    rw [hsub_h] at hne_sub_h
    have hR_mem_h : R ∈ TauCeti.subdifferential (innerₗ ℝ) hStar τ := by
      rw [hsub_h]
      exact right_mem_Icc.2 (nonempty_Icc.1 hne_sub_h)
    have hR_nonneg : 0 ≤ R := nonneg_of_mem_subdifferential_pos (fenchelConjugate_h_zero hh)
      (fenchelConjugate_h_nonneg hh) htau_pos hR_mem_h
    have hmu_eq : pertLimit h lam = (R : EReal) := by
      rw [pertLimit_eq_iSup ⟨R, hR_mem_h⟩]
      refine le_antisymm (iSup₂_le fun t ⟨_, ht⟩ ↦ EReal.coe_le_coe_iff.2 ?_)
        (le_iSup_mem (fun u : ℝ ↦ (u : EReal)) ⟨hR_nonneg, hR_mem_h⟩)
      rw [hsub_h, Set.mem_Icc] at ht
      exact ht.2
    rw [hsub_g, hL_g, hR_g, hmu_eq]
    ext t
    simp only [Set.mem_Icc, Set.mem_ofPred_eq, EReal.coe_le_coe_iff]

/-- Breakpoint subdifferential of $g^\star$: if $\exists x \ge 0,\ h(x) \ne 0$ and $|v| = \tau$,
then $\partial g^\star(v) = \mathrm{sign}(v)\,([0, \mu] \cap \mathbb{R})$. -/
theorem subdifferential_fenchelConjugate_regFun_of_abs_eq {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    (hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0) {v : ℝ} (hv : |v| = pertSlope h lam) :
    TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v =
      {x : ℝ | ∃ t : ℝ, 0 ≤ t ∧ (t : EReal) ≤ pertLimit h lam ∧ x = Real.sign v * t} := by
  have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
  rcases le_or_gt 0 v with hv0 | hv0
  · have hv_eq : v = pertSlope h lam := by simpa [abs_of_nonneg hv0] using hv
    subst hv_eq
    rw [subdifferential_fenchelConjugate_regFun_at_pertSlope hh hlsc hconv heven hlam hne]
    ext x
    simp only [Set.mem_ofPred_eq, Real.sign_of_pos htau_pos]
    exact ⟨fun hx ↦ ⟨x, hx.1, hx.2, by ring⟩, by rintro ⟨t, ht0, htμ, rfl⟩; simpa using ⟨ht0, htμ⟩⟩
  · have hv_eq : -v = pertSlope h lam := by simpa [abs_of_neg hv0] using hv
    ext x
    conv_lhs =>
      rw [← neg_neg v, mem_subdifferential_neg_iff_of_even (even_fenchelConjugate_regFun heven lam),
        hv_eq, subdifferential_fenchelConjugate_regFun_at_pertSlope hh hlsc hconv heven hlam hne]
    simp only [Set.mem_ofPred_eq, Real.sign_of_neg hv0]
    constructor
    · rintro ⟨hx0, hxμ⟩
      exact ⟨-x, hx0, hxμ, by ring⟩
    · rintro ⟨t, ht0, htμ, htx⟩
      have hneg : -x = t := by linarith
      rw [hneg]
      exact ⟨ht0, htμ⟩

private lemma subdifferential_fenchelConjugate_regFun_of_nonneg_gt {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) {v : ℝ}
    (hv_dom : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v ≠ ⊤)
    (hgt : pertSlope h lam < v) :
    TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v =
      TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) v := by
  let τ : ℝ := pertSlope h lam
  have hgt' : τ < v := hgt
  set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
  set hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  let ψ : ℝ → EReal := fun z ↦ hStar z + ((innerₗ ℝ z 0 + (-lam) : ℝ) : EReal)
  have hψ_eq : ∀ z : ℝ, ψ z = hStar z - (lam : EReal) := fun z ↦ by
    simp [ψ, sub_eq_add_neg]
  have hψ_conv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ (p.2 : EReal)} :=
    (TauCeti.convex_epigraph_add_affine_iff (innerₗ ℝ) 0 (-lam)).2
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
  have hψ_bot : ∀ z : ℝ, ψ z ≠ ⊥ := fun z ↦ by
    rw [hψ_eq z]
    exact ereal_sub_coe_ne_bot ((inGamma0_fenchelConjugate_h hh).ne_bot z) lam
  have hψ_le : ∀ z : ℝ, ψ z ≤ gStar z := fun z ↦ by
    dsimp only [gStar]
    rw [hψ_eq z, fenchelConjugate_regFun_eq hh hconv lam z]
    exact le_max_right 0 _
  have hψ_eq_of_lt : ∀ {z : ℝ}, τ < z → gStar z = ψ z := fun hz ↦ by
    dsimp only [gStar]
    rw [hψ_eq, fenchelConjugate_regFun_eq_sub_of_pertSlope_lt hh hconv hlam.le hz]
  have hv_eq : gStar v = ψ v := hψ_eq_of_lt hgt'
  have hv_ψ_top : ψ v ≠ ⊤ := hv_eq ▸ hv_dom
  have hsub_ψ : TauCeti.subdifferential (innerₗ ℝ) ψ v =
      TauCeti.subdifferential (innerₗ ℝ) hStar v := by
    ext x
    simpa [ψ] using TauCeti.mem_subdifferential_add_affine_iff (innerₗ ℝ) (f := hStar)
      (x := v) (y := x) 0 (-lam)
  rw [← hsub_ψ]
  ext x
  constructor
  · intro hx
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hv_eq ▸ TauCeti.ne_bot_of_mem_subdifferential (innerₗ ℝ) hx, hv_ψ_top, fun z ↦ ?_⟩
    rcases lt_or_ge τ z with hz | hz
    · rw [← hv_eq, ← hψ_eq_of_lt hz]
      exact TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hx z
    · rcases eq_or_ne (ψ z) ⊤ with hz_top | hz_top
      · rw [hz_top]
        exact le_top
      · let w : ℝ := (τ + v) / 2
        have hzw : z < w := by dsimp only [w, τ]; linarith
        have hwv : w < v := by dsimp only [w, τ]; linarith
        have htau_w : τ < w := by dsimp only [w, τ]; linarith
        have hw_eq : gStar w = ψ w := hψ_eq_of_lt htau_w
        have hzv_pos : 0 < v - z := sub_pos.2 (hzw.trans hwv)
        let a : ℝ := (v - w) / (v - z)
        let b : ℝ := (w - z) / (v - z)
        have ha_pos : 0 < a := div_pos (sub_pos.2 hwv) hzv_pos
        have hb_pos : 0 < b := div_pos (sub_pos.2 hzw) hzv_pos
        have hab : a + b = 1 := by
          simp only [a, b]
          rw [← add_div, div_eq_iff hzv_pos.ne']
          ring
        have hcomb : a • z + b • v = w := by
          simp only [smul_eq_mul, a, b]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hzv_pos.ne']
          ring
        have hcv := TauCeti.le_coe_of_convex_epigraph hψ_conv hz_top hv_ψ_top
          ha_pos.le hb_pos.le hab
        rw [hcomb] at hcv
        have hgx := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hx w
        rw [hv_eq, hw_eq, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hgx
        have htrans := hgx.trans hcv
        conv_lhs at htrans => rw [← EReal.coe_toReal hv_ψ_top (hψ_bot v)]
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at htrans
        have hmul_eq : a * (z - v) = w - v := by
          simp only [a]
          rw [div_mul_eq_mul_div, div_eq_iff hzv_pos.ne']
          ring
        have hineq : a * ((ψ v).toReal + x * (z - v)) ≤ a * (ψ z).toReal := by
          have hb_eq : 1 - b = a := by linarith
          calc a * ((ψ v).toReal + x * (z - v))
              = (1 - b) * (ψ v).toReal + a * (z - v) * x := by rw [hb_eq]; ring
            _ = (ψ v).toReal + x * (w - v) - b * (ψ v).toReal := by rw [hmul_eq]; ring
            _ ≤ a * (ψ z).toReal + b * (ψ v).toReal - b * (ψ v).toReal := by linarith
            _ = a * (ψ z).toReal := by ring
        have hreal : (ψ v).toReal + x * (z - v) ≤ (ψ z).toReal :=
          le_of_mul_le_mul_left hineq ha_pos
        rw [← EReal.coe_toReal hv_ψ_top (hψ_bot v), ← EReal.coe_toReal hz_top (hψ_bot z),
          innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        exact hreal
  · intro hx
    rw [TauCeti.mem_subdifferential_iff] at hx ⊢
    refine ⟨hv_eq ▸ hx.1, hv_eq ▸ hx.2.1, fun z ↦ ?_⟩
    rw [hv_eq]
    exact (hx.2.2 z).trans (hψ_le z)

/-- Outer subdifferential of $g^\star$: for $v \in \mathrm{dom}\,g^\star$ with $|v| > \tau$,
$\partial g^\star(v) = \partial h^\star(v)$. -/
theorem subdifferential_fenchelConjugate_regFun_of_lt_abs {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam) {v : ℝ}
    (hv_dom : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v ≠ ⊤)
    (hv : pertSlope h lam < |v|) :
    TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v =
      TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) v := by
  rcases le_or_gt 0 v with hv0 | hv0
  · exact subdifferential_fenchelConjugate_regFun_of_nonneg_gt hh hconv hlam hv_dom
      (by simpa [abs_of_nonneg hv0] using hv)
  · have hv_neg_dom : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) (-v) ≠ ⊤ := by
      simpa [even_fenchelConjugate_regFun heven lam v] using hv_dom
    ext x
    rw [← neg_neg v, mem_subdifferential_neg_iff_of_even (even_fenchelConjugate_regFun heven lam),
      mem_subdifferential_neg_iff_of_even (even_fenchelConjugate_h heven),
      subdifferential_fenchelConjugate_regFun_of_nonneg_gt hh hconv hlam hv_neg_dom
        (by simpa [abs_of_neg hv0] using hv)]

/-- Complete characterization of $\partial g^\star(v)$ for $v \in \mathrm{dom}\,g^\star$ when
$h$ is not identically zero. -/
theorem subdifferential_fenchelConjugate_regFun {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    (hne : ∃ x : ℝ, h x ≠ 0) {v : ℝ}
    (hv_dom : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v ≠ ⊤) :
    TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) v =
      if |v| < pertSlope h lam then {0}
      else if |v| = pertSlope h lam then
        {x : ℝ | ∃ t : ℝ, 0 ≤ t ∧ (t : EReal) ≤ pertLimit h lam ∧ x = Real.sign v * t}
      else
        TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) v := by
  have hne_nonneg : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    rcases le_or_gt 0 x with hx0 | hx0
    · exact ⟨x, hx0, hx⟩
    · exact ⟨-x, (neg_pos.2 hx0).le, (heven x).trans_ne hx⟩
  rcases lt_trichotomy |v| (pertSlope h lam) with hlt | heq | hgt
  · simp only [hlt, ↓reduceIte]
    exact subdifferential_fenchelConjugate_regFun_of_abs_lt hh hlsc hconv heven hlam hlt
  · simp only [heq, lt_self_iff_false, ↓reduceIte]
    exact subdifferential_fenchelConjugate_regFun_of_abs_eq hh hlsc hconv heven hlam hne_nonneg heq
  · simp only [lt_asymm hgt, hgt.ne', ↓reduceIte]
    exact subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hv_dom hgt

end SubdifferentialGStar

/-! ### Proximal operator of $g^\star$ -/

section ProximalGStar

private lemma proximalOp_neg_of_even {φ : ℝ → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : ℝ × ℝ | φ q.1 ≤ (q.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (heven : Function.Even φ)
    {γ : ℝ≥0} (hγ : 0 < γ) (v : ℝ) :
    VariationalAnalysis.proximalOp φ γ (-v) = -VariationalAnalysis.proximalOp φ γ v := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ hconv hlsc hγ,
    mem_subdifferential_neg_iff_of_even heven]
  convert VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hγ v using 1
  simp only [smul_eq_mul]
  ring

/-- Proximal operator of $g^\star$ in the flat region $|v| \le \tau$:
$\mathrm{prox}_{\gamma g^\star}(v) = v$. -/
theorem proximalOp_fenchelConjugate_regFun_of_abs_le {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) {v : ℝ} (hv : |v| ≤ pertSlope h lam) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) γ v = v := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_fenchelConjugate_regFun hh hlam.le)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (regFun h lam))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (regFun h lam)) hγ]
  have hv0 : TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam) v = 0 :=
    (fenchelConjugate_regFun_eq_zero_iff hh hlsc hconv heven hlam v).2 hv
  rw [sub_self, smul_zero, TauCeti.mem_subdifferential_iff, hv0]
  refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ ?_⟩
  simpa using fenchelConjugate_regFun_nonneg hh lam z

/-- Proximal operator of $g^\star$ in the clamping region $\tau < |v| \le \tau + \gamma\mu$:
$\mathrm{prox}_{\gamma g^\star}(v) = \tau\,\mathrm{sign}(v)$. -/
theorem proximalOp_fenchelConjugate_regFun_of_lt_abs_le {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) {v : ℝ} (hv_lt : pertSlope h lam < |v|)
    (hv_le : ((|v| : ℝ) : EReal) ≤ (pertSlope h lam : EReal) + (γ : EReal) * pertLimit h lam) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) γ v =
      pertSlope h lam * Real.sign v := by
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_fenchelConjugate_regFun hh hlam.le)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (regFun h lam))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (regFun h lam)) hγ]
  by_cases hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0
  · have htau_pos : 0 < pertSlope h lam := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_lt; linarith
    set p : ℝ := pertSlope h lam * Real.sign v
    have hp_abs : |p| = pertSlope h lam := abs_mul_sign_of_nonneg htau_pos.le hv_ne
    have hp_sign : Real.sign p = Real.sign v := sign_mul_sign_of_pos htau_pos hv_ne
    rw [subdifferential_fenchelConjugate_regFun_of_abs_eq hh hlsc hconv heven hlam hne hp_abs,
      hp_sign]
    set t : ℝ := (|v| - pertSlope h lam) / (γ : ℝ)
    have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
    have hv_le' : ((|v| : ℝ) : EReal) ≤
        (pertSlope h lam : EReal) + ((γ : ℝ) : EReal) * pertLimit h lam := by
      simpa only [coe_nnreal_ereal] using hv_le
    refine ⟨t, div_nonneg (sub_nonneg.2 hv_lt.le) hγ_pos.le,
      div_le_of_coe_le_add_coe_mul hγ_pos (pertLimit_nonneg hh hlsc hconv hlam) hv_le', ?_⟩
    simp only [smul_eq_mul, t, p]
    have habs : |v| * Real.sign v = v := abs_mul_sign_eq v
    calc (γ : ℝ)⁻¹ * (v - pertSlope h lam * Real.sign v)
        = (γ : ℝ)⁻¹ * (|v| * Real.sign v - pertSlope h lam * Real.sign v) := by rw [habs]
      _ = Real.sign v * ((|v| - pertSlope h lam) / (γ : ℝ)) := by ring
  · push Not at hne
    have hz_all : ∀ x : ℝ, h x = 0 := eq_zero_of_even_of_eq_zero_on_nonneg heven hne
    have htau0 : pertSlope h lam = 0 := pertSlope_eq_zero_of_eq_zero_on_nonneg hh hne lam
    have hsub_univ := (subdifferential_fenchelConjugate_regFun_of_eq_zero hh heven hz_all hlam.le).2
    simp only [htau0, zero_mul, hsub_univ, Set.mem_univ]

private lemma proximalOp_fenchelConjugate_regFun_of_pos_lt {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) {v : ℝ}
    (hv : (pertSlope h lam : EReal) + (γ : EReal) * pertLimit h lam < (v : EReal)) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) γ v =
      VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ ℝ) h) γ v := by
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hv' : (pertSlope h lam : EReal) + ((γ : ℝ) : EReal) * pertLimit h lam < (v : EReal) := by
    simpa only [coe_nnreal_ereal] using hv
  have hmu_lt : pertLimit h lam < ⊤ := by
    by_contra! htop
    have hmu_eq : pertLimit h lam = ⊤ := top_le_iff.1 htop
    rw [hmu_eq, EReal.coe_mul_top_of_pos hγ_pos, EReal.coe_add_top] at hv'
    exact not_top_lt hv'
  have hne : ∃ x : ℝ, 0 ≤ x ∧ h x ≠ 0 := by
    by_contra! hz
    exact hmu_lt.ne (pertLimit_eq_top_of_eq_zero_on_nonneg hh hz lam)
  set τ : ℝ := pertSlope h lam
  set m : ℝ := (pertLimit h lam).toReal
  have htau_pos : 0 < τ := (pertSlope_pos_iff hh hlsc hconv hlam).2 hne
  have hm_eq : (m : EReal) = pertLimit h lam :=
    coe_pertLimit_eq_of_lt_top hh hlsc hconv hlam hmu_lt
  have hm_pos : 0 < m := by
    have hp := pertLimit_pos hh hlsc hconv hlam
    rwa [← hm_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hp
  have hv_real : τ + (γ : ℝ) * m < v := by
    rwa [← hm_eq, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hv'
  set y : ℝ := τ + (γ : ℝ) * m
  have hy_pos : 0 < y := by positivity
  have hy_prox : VariationalAnalysis.proximalOp
      (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) γ y = τ := by
    have hy_gt : τ < |y| := by
      rw [abs_of_pos hy_pos]
      nlinarith
    have hy_le : ((|y| : ℝ) : EReal) ≤ (τ : EReal) + (γ : EReal) * pertLimit h lam := by
      rw [abs_of_pos hy_pos, coe_nnreal_ereal, ← hm_eq, ← EReal.coe_mul, ← EReal.coe_add]
    simpa [Real.sign_of_pos hy_pos] using
      proximalOp_fenchelConjugate_regFun_of_lt_abs_le hh hlsc hconv heven hlam hγ hy_gt hy_le
  set gStar := TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)
  set hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  set p : ℝ := VariationalAnalysis.proximalOp gStar γ v
  have hmono := VariationalAnalysis.isMonotoneOperator_proximalOp
    (isProperPotential_fenchelConjugate_regFun hh hlam.le)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (regFun h lam))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (regFun h lam)) hγ v y
  rw [hy_prox, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial] at hmono
  have htau_le_p : τ ≤ p := by
    have hsub_pos : 0 < v - y := sub_pos.2 hv_real
    linarith [nonneg_of_mul_nonneg_right hmono hsub_pos]
  have hp_sub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    (isProperPotential_fenchelConjugate_regFun hh hlam.le)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (regFun h lam))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (regFun h lam)) hγ v
  change (γ : ℝ)⁻¹ • (v - p) ∈ TauCeti.subdifferential (innerₗ ℝ) gStar p at hp_sub
  have htau_ne_p : τ ≠ p := by
    intro htau_p
    rw [← htau_p, subdifferential_fenchelConjugate_regFun_of_abs_eq hh hlsc hconv heven hlam hne
      (abs_of_pos htau_pos), Set.mem_ofPred_eq] at hp_sub
    obtain ⟨t, _, ht_le, ht_eq⟩ := hp_sub
    rw [Real.sign_of_pos htau_pos, one_mul, smul_eq_mul] at ht_eq
    rw [← ht_eq, ← hm_eq, EReal.coe_le_coe_iff] at ht_le
    have hmul : v - τ ≤ (γ : ℝ) * m := by
      have h1 := mul_le_mul_of_nonneg_left ht_le hγ_pos.le
      have h2 : (γ : ℝ) * ((γ : ℝ)⁻¹ * (v - τ)) = v - τ := by field_simp [hγ_pos.ne']
      linarith
    linarith
  have htau_lt_p : τ < p := lt_of_le_of_ne htau_le_p htau_ne_p
  have hp_pos : 0 < p := htau_pos.trans htau_lt_p
  have hp_dom : gStar p ≠ ⊤ := VariationalAnalysis.apply_proximalOp_ne_top
    (isProperPotential_fenchelConjugate_regFun hh hlam.le)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (regFun h lam))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (regFun h lam)) hγ v
  rw [subdifferential_fenchelConjugate_regFun_of_lt_abs hh hconv heven hlam hp_dom
    (by rwa [abs_of_pos hp_pos])] at hp_sub
  exact (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_fenchelConjugate_h hh)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h) hγ).2 hp_sub

/-- Proximal operator of $g^\star$ in the outer region $|v| > \tau + \gamma\mu$:
$\mathrm{prox}_{\gamma g^\star}(v) = \mathrm{prox}_{\gamma h^\star}(v)$. -/
theorem proximalOp_fenchelConjugate_regFun_of_lt {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) {v : ℝ}
    (hv : (pertSlope h lam : EReal) + (γ : EReal) * pertLimit h lam < ((|v| : ℝ) : EReal)) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) γ v =
      VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ ℝ) h) γ v := by
  rcases le_or_gt 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0] at hv
    exact proximalOp_fenchelConjugate_regFun_of_pos_lt hh hlsc hconv heven hlam hγ hv
  · rw [abs_of_neg hv0] at hv
    have hg_neg := proximalOp_neg_of_even
      (isProperPotential_fenchelConjugate_regFun hh hlam.le)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (regFun h lam))
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (regFun h lam))
      (even_fenchelConjugate_regFun heven lam) hγ (-v)
    have hh_neg := proximalOp_neg_of_even
      (isProperPotential_fenchelConjugate_h hh)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h)
      (even_fenchelConjugate_h heven) hγ (-v)
    rw [neg_neg] at hg_neg hh_neg
    rw [hg_neg, hh_neg,
      proximalOp_fenchelConjugate_regFun_of_pos_lt hh hlsc hconv heven hlam hγ hv]

/-- Closed-form expression for the proximal operator $\mathrm{prox}_{\gamma g^\star}(v)$ for
$\gamma > 0$. -/
theorem proximalOp_fenchelConjugate_regFun {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ≥0} (hγ : 0 < γ) (v : ℝ) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) γ v =
      if |v| ≤ pertSlope h lam then v
      else if ((|v| : ℝ) : EReal) ≤ (pertSlope h lam : EReal) + (γ : EReal) * pertLimit h lam then
        pertSlope h lam * Real.sign v
      else
        VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ ℝ) h) γ v := by
  rcases le_or_gt |v| (pertSlope h lam) with hle1 | hgt1
  · simp only [hle1, ↓reduceIte]
    exact proximalOp_fenchelConjugate_regFun_of_abs_le hh hlsc hconv heven hlam hγ hle1
  · simp only [not_le_of_gt hgt1, ↓reduceIte]
    rcases le_or_gt ((|v| : ℝ) : EReal)
        ((pertSlope h lam : EReal) + (γ : EReal) * pertLimit h lam) with hle2 | hgt2
    · simp only [hle2, ↓reduceIte]
      exact proximalOp_fenchelConjugate_regFun_of_lt_abs_le hh hlsc hconv heven hlam hγ hgt1 hle2
    · simp only [not_le_of_gt hgt2, ↓reduceIte]
      exact proximalOp_fenchelConjugate_regFun_of_lt hh hlsc hconv heven hlam hγ hgt2

/-- Real step-size convenience form of `proximalOp_fenchelConjugate_regFun` for `(γ : ℝ)` with
`0 < γ`. -/
theorem proximalOp_fenchelConjugate_regFun_pos {h : ℝ → EReal}
    (hh : IsZeroMinimized h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (heven : Function.Even h) {lam : ℝ} (hlam : 0 < lam)
    {γ : ℝ} (hγ : 0 < γ) (v : ℝ) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ ℝ) (regFun h lam)) ⟨γ, hγ.le⟩ v =
      if |v| ≤ pertSlope h lam then v
      else if ((|v| : ℝ) : EReal) ≤ (pertSlope h lam : EReal) + (γ : EReal) * pertLimit h lam then
        pertSlope h lam * Real.sign v
      else
        VariationalAnalysis.proximalOp
          (TauCeti.fenchelConjugate (innerₗ ℝ) h) ⟨γ, hγ.le⟩ v := by
  have hγ_nn : (0 : ℝ≥0) < ⟨γ, hγ.le⟩ := hγ
  have hres := proximalOp_fenchelConjugate_regFun hh hlsc hconv heven hlam hγ_nn v
  rwa [coe_nnreal_ereal ⟨γ, hγ.le⟩] at hres

end ProximalGStar

end Papers.arxiv_2506_03974
