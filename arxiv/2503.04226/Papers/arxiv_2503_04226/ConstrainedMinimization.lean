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

public import Papers.arxiv_2503_04226.DualFarkas

import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Data.EReal.Operations

/-!
# Constrained Convex Minimization: Optimality, Lagrangian Duality, and Stable Strong Duality

This module formalizes the constrained convex minimization theory of Nguyen Dinh, Miguel A.
Goberna, and Michel Volle, *Primal and Dual Characterizations for Farkas type Lemmas in Terms of
Closedness Criteria* (`arXiv:2503.04226v1`), stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms.

Given real topological vector spaces $X$ and $Y$, a continuous linear map $\mathbb{A} : X \to Y$,
subsets $C \subseteq X$ and $D \subseteq Y$, and an objective $f : X \to \overline{\mathbb{R}}$,
we study the constrained minimization problem
$$(P) \qquad \inf \{ f(x) \mid x \in C,\; \mathbb{A}(x) \in D \},$$
its subdifferential and Fenchel-type optimality conditions, its Rockafellar perturbation
Lagrangian $L$ and Lagrangian dual problem $(P')$, weak duality, strong duality via weak$^\star$
closedness of $\mathrm{epi}\,f^\star + K$ regarding $\{0_{X'}\} \times \mathbb{R}$, and stable
strong duality under linear perturbations via global weak$^\star$ closedness of
$\mathrm{epi}\,f^\star + K$.

## Main declarations

- `Papers.arxiv_2503_04226.primalOptVal`, `Papers.arxiv_2503_04226.IsPrimalOptimal`,
  `Papers.arxiv_2503_04226.IsPrimalOptimal.primalOptVal_eq`: optimal value $\inf (P)$ and
  primal optimality for $(P)$.
- `Papers.arxiv_2503_04226.subdifferential_add_normalCone_subset`,
  `Papers.arxiv_2503_04226.weakDualMap_image_normalCone_subset`,
  `Papers.arxiv_2503_04226.optimality_cond_two_imp_three`,
  `Papers.arxiv_2503_04226.optimality_cond_three_imp_one`,
  `Papers.arxiv_2503_04226.optimality_tfae`,
  `Papers.arxiv_2503_04226.optimality_tfae_of_eq_zero`: unconditional subdifferential sum
  inclusions and Fenchel/subdifferential optimality characterizations for $(P)$.
- `Papers.arxiv_2503_04226.exists_counterexample_prop61nw_zero_ref`: genuine-carrier
  counterexample on $X = \mathbb{R} \times \mathbb{R}$, $Y = \mathbb{R}$ showing that the printed
  reference point $\{(0_{X'}, 0)\}$ does not suffice when $f(\bar{x}) \neq 0$.
- `Papers.arxiv_2503_04226.lagrangianL`, `Papers.arxiv_2503_04226.lagrangianL_eq_ite`,
  `Papers.arxiv_2503_04226.dualOptVal`, `Papers.arxiv_2503_04226.dualOptVal_eq_iSup`,
  `Papers.arxiv_2503_04226.dualOptVal_le_primalOptVal`,
  `Papers.arxiv_2503_04226.StrongDuality`,
  `Papers.arxiv_2503_04226.strongDuality_of_primalOptVal_eq_bot`: Rockafellar Lagrangian $L$,
  explicit dual objective $(P')$, weak duality, and strong duality (including $\inf (P) = -\infty$).
- For `\label{lem63nw}`, and `\label{prop64nw}`, see
  `Papers.arxiv_2503_04226.StrongDuality`.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`, Section 6.1,
lines 2396–2546):

- Constrained problem $(P)$ (lines 2415–2429): `primalOptVal`, `IsPrimalOptimal`,
  `IsPrimalOptimal.primalOptVal_eq`.
- Proposition `\label{prop61nw}` (lines 2431–2497): `subdifferential_add_normalCone_subset`,
  `weakDualMap_image_normalCone_subset`, `optimality_cond_two_imp_three`,
  `optimality_cond_three_imp_one`, `optimality_tfae`,
  `isPrimalOptimal_iff_exists_fenchelConjugate_le`,
  `isPrimalOptimal_iff_zero_mem_subdifferential_sum`, `optimality_tfae_of_eq_zero`,
  `exists_counterexample_prop61nw_zero_ref`.
- Lagrangian $L$, dual $(P')$, weak and strong duality (lines 2499–2546): `lagrangianL`,
  `lagrangianL_eq_ite`, `dualOptVal`, `dualOptVal_eq_iSup`, `dualOptVal_le_primalOptVal`,
  `StrongDuality`, `strongDuality_of_primalOptVal_eq_bot`.

## Formalization notes

In Proposition `\label{prop61nw}` (`DGV_25_3_3.tex:2431–2434`), the closedness hypothesis is
printed as weak$^\star$-closedness of $\mathrm{epi}\,f^\star + K$ regarding $\{(0_{X'}, 0)\}$.
In the proof of $\mathrm{(i)} \Longrightarrow \mathrm{(ii)}$ (`DGV_25_3_3.tex:2456–2469`),
Theorem `\label{Th3}` is applied with $f$ replaced by $f - \alpha$ where $\alpha = f(\bar{x})$.
Because $\mathrm{epi}\,(f - \alpha)^\star + K = \{(0_{X'}, \alpha)\} + (\mathrm{epi}\,f^\star + K)$,
closedness of $\mathrm{epi}\,(f - \alpha)^\star + K$ regarding $\{(0_{X'}, 0)\}$ is equivalent to
closedness of $\mathrm{epi}\,f^\star + K$ regarding $\{(0_{X'}, -f(\bar{x}))\}$ (which coincides
with $\{(0_{X'}, 0)\}$ when $f(\bar{x}) = 0$, and follows from vertical-line closedness regarding
$\{0_{X'}\} \times \mathbb{R}$ as in Proposition `\label{prop62nw}`). Theorem
`exists_counterexample_prop61nw_zero_ref` exhibits a concrete problem on $X = \mathbb{R} \times
\mathbb{R}$, $Y = \mathbb{R}$ satisfying all standing and printed hypotheses of Proposition
`\label{prop61nw}` with $f(\bar{x}) = -1$ for which $\bar{x}$ is optimal yet both $\mathrm{(ii)}$
and $\mathrm{(iii)}$ fail; `optimality_tfae` states the sharp repaired reference point
$\{(0_{X'}, -(f(\bar{x})).\mathrm{toReal})\}$. See `Papers/arxiv_2503_04226/README.md`.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Internal extended-real and affine-shift helpers -/

section PrivateHelpers

private lemma ereal_neg_le_neg_iff {a b : EReal} : -a ≤ -b ↔ b ≤ a := by
  cases a <;> cases b <;> simp

private lemma ereal_le_neg_iff {a b : EReal} : a ≤ -b ↔ b ≤ -a := by
  rw [← neg_neg a, ereal_neg_le_neg_iff, neg_neg]

private lemma ereal_neg_le_iff {a b : EReal} : -a ≤ b ↔ -b ≤ a := by
  rw [← neg_neg b, ereal_neg_le_neg_iff, neg_neg]

private lemma ereal_add_coe_le_iff {z w : EReal} {c : ℝ} :
    z + (c : EReal) ≤ w ↔ z ≤ w - (c : EReal) := by
  cases z with
  | bot => simp
  | top =>
    cases w with
    | bot => simp
    | top => simp
    | coe y => simp [← EReal.coe_sub]
  | coe x =>
    cases w with
    | bot => simp [EReal.bot_sub]
    | top => simp [← EReal.coe_add]
    | coe y =>
      rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_lt_add_coe_iff {a : EReal} {m r : ℝ} :
    (m : EReal) < a + (r : EReal) ↔ ((m - r : ℝ) : EReal) < a := by
  cases a with
  | bot => simp
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot r)]
    exact ⟨fun _ ↦ EReal.coe_lt_top _, fun _ ↦ EReal.coe_lt_top _⟩
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_coe_lt_add_of_lt {a b : EReal} {ra rb : ℝ}
    (ha : (ra : EReal) < a) (hb : (rb : EReal) < b) :
    ((ra + rb : ℝ) : EReal) < a + b := by
  cases a with
  | bot => exact absurd ha not_lt_bot
  | top =>
    rw [EReal.top_add_of_ne_bot (ne_bot_of_gt hb)]; exact EReal.coe_lt_top _
  | coe xa =>
    cases b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot xa)]; exact EReal.coe_lt_top _
    | coe xb =>
      rw [← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.mpr
        (add_lt_add (EReal.coe_lt_coe_iff.mp ha) (EReal.coe_lt_coe_iff.mp hb))

private lemma ereal_neg_iSup {ι : Sort*} (g : ι → EReal) : -(⨆ i, g i) = ⨅ i, -g i := by
  refine le_antisymm (le_iInf fun i ↦ ereal_neg_le_neg_iff.mpr (le_iSup g i)) ?_
  rw [ereal_le_neg_iff]
  exact iSup_le fun i ↦ ereal_le_neg_iff.mpr (iInf_le (fun j ↦ -g j) i)

private lemma ereal_le_iSup₂_of_top_left {α β : Sort*} {g : α → EReal} {h : β → EReal}
    (hga_top : ⨆ a, g a = ⊤) (hh : ⨆ b, h b ≠ ⊥) (m : ℝ) :
    (m : EReal) ≤ ⨆ (a : α) (b : β), (g a + h b) := by
  obtain ⟨a₀, ha₀_bot⟩ := lt_iSup_iff.mp (bot_lt_iff_ne_bot.mpr (hga_top ▸ top_ne_bot))
  obtain ⟨b₀, hb₀_bot⟩ := lt_iSup_iff.mp (bot_lt_iff_ne_bot.mpr hh)
  by_cases hb₀_top : h b₀ = ⊤
  · have htop : g a₀ + h b₀ = ⊤ := hb₀_top ▸ EReal.add_top_of_ne_bot ha₀_bot.ne'
    exact le_top.trans (htop ▸ le_iSup₂ (f := fun a b ↦ g a + h b) a₀ b₀)
  · have hrb : h b₀ = ((h b₀).toReal : EReal) := (EReal.coe_toReal hb₀_top hb₀_bot.ne').symm
    obtain ⟨a₁, ha₁⟩ := lt_iSup_iff.mp
      (hga_top ▸ EReal.coe_lt_top (m - (h b₀).toReal) :
        ((m - (h b₀).toReal : ℝ) : EReal) < ⨆ a, g a)
    exact (ereal_lt_add_coe_iff.mpr ha₁).le.trans
      (hrb ▸ le_iSup₂ (f := fun a b ↦ g a + h b) a₁ b₀)

private lemma ereal_iSup_add_iSup {α β : Sort*} {g : α → EReal} {h : β → EReal}
    (hg : ⨆ a, g a ≠ ⊥) (hh : ⨆ b, h b ≠ ⊥) :
    (⨆ a, g a) + (⨆ b, h b) = ⨆ (a : α) (b : β), (g a + h b) := by
  refine le_antisymm ?_ (iSup₂_le fun a b ↦ add_le_add (le_iSup g a) (le_iSup h b))
  by_contra hnot
  obtain ⟨m, hm_gt, hm_lt⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
  by_cases hga_top : ⨆ a, g a = ⊤
  · exact not_lt_of_ge (ereal_le_iSup₂_of_top_left hga_top hh m) hm_gt
  · by_cases hhb_top : ⨆ b, h b = ⊤
    · have hle := ereal_le_iSup₂_of_top_left hhb_top hg m
      have hcomm : (⨆ (b : β) (a : α), (h b + g a)) = ⨆ (a : α) (b : β), (g a + h b) := by
        rw [iSup_comm]
        exact iSup_congr fun a ↦ iSup_congr fun b ↦ add_comm (h b) (g a)
      rw [hcomm] at hle
      exact not_lt_of_ge hle hm_gt
    · let ra : ℝ := (⨆ a, g a).toReal
      let rb : ℝ := (⨆ b, h b).toReal
      have hra : ⨆ a, g a = (ra : EReal) := (EReal.coe_toReal hga_top hg).symm
      have hrb : ⨆ b, h b = (rb : EReal) := (EReal.coe_toReal hhb_top hh).symm
      rw [hra, hrb, ← EReal.coe_add] at hm_lt
      have hm_real : m < ra + rb := EReal.coe_lt_coe_iff.mp hm_lt
      let ε : ℝ := (ra + rb - m) / 2
      obtain ⟨a₁, ha₁⟩ := lt_iSup_iff.mp (by
        rw [hra]; exact EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith) :
          ((ra - ε : ℝ) : EReal) < ⨆ a, g a)
      obtain ⟨b₁, hb₁⟩ := lt_iSup_iff.mp (by
        rw [hrb]; exact EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith) :
          ((rb - ε : ℝ) : EReal) < ⨆ b, h b)
      have hsum_gt : (m : EReal) < g a₁ + h b₁ := by
        have h := ereal_coe_lt_add_of_lt ha₁ hb₁
        have heq : (ra - ε) + (rb - ε) = m := by dsimp [ε]; ring
        rwa [heq] at h
      exact not_lt_of_ge (le_iSup₂ (f := fun a b ↦ g a + h b) a₁ b₁) (hm_gt.trans hsum_gt)

/-- Conjugate of $f + \delta_S$ expressed as the negated infimum over $S$. -/
theorem fenchelConjugate_add_charIndicator_eq_neg_biInf
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (S : Set X) (x' : WeakDual ℝ X) :
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (f +
      charIndicator S) x' =
      -(⨅ x ∈ S, (f x - ((x' x : ℝ) : EReal))) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.fenchelConjugate_le_iff]
    intro x
    rw [Pi.add_apply, TauCeti.weakDualPairing_flip_apply]
    by_cases hx : x ∈ S
    · rw [charIndicator_of_mem hx, add_zero, ← EReal.neg_sub_coe, ereal_neg_le_neg_iff]
      exact biInf_le (fun z ↦ f z - ((x' z : ℝ) : EReal)) hx
    · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hf_bot x), EReal.sub_top]
      exact bot_le
  · rw [ereal_neg_le_iff]
    refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    rw [ereal_neg_le_iff, EReal.neg_sub_coe]
    have h := TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip)
      (f + charIndicator S) x x'
    rwa [Pi.add_apply, charIndicator_of_mem hx, add_zero, TauCeti.weakDualPairing_flip_apply] at h

private lemma fenchelConjugate_sub_const
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (f : X → EReal) (α : ℝ) (u' : WeakDual ℝ X) :
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x ↦ f x -
      (α : EReal)) u' =
      fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
        (α : EReal) := by
  have heq : (fun x ↦ f x - (α : EReal)) = fun x ↦ f x + ((-α : ℝ) : EReal) := by
    ext x; rw [EReal.coe_neg, ← sub_eq_add_neg]
  rw [heq, TauCeti.fenchelConjugate_add_const, EReal.coe_neg, sub_eq_add_neg, neg_neg]

private lemma epigraph_fenchelConjugate_sub_const_add_dualConeK
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) (α : ℝ) :
    epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x ↦ f x -
      (α : EReal))) +
        dualConeK A C D =
      ({((0 : WeakDual ℝ X), α)} : Set (WeakDual ℝ X × ℝ)) +
        (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
          dualConeK A C D) := by
  have hepi : epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x ↦ f x -
    (α : EReal))) =
      ({((0 : WeakDual ℝ X), α)} : Set (WeakDual ℝ X × ℝ)) +
        epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) := by
    ext ⟨u', s⟩
    rw [mem_epigraph_iff, fenchelConjugate_sub_const, ereal_add_coe_le_iff, ← EReal.coe_sub]
    constructor
    · intro h
      refine ⟨(0, α), rfl, (u', s - α), mem_epigraph_iff.mpr h, ?_⟩
      ext <;> simp
    · rintro ⟨⟨w', c⟩, hw'c, ⟨v', t⟩, hv't, hsum⟩
      rw [Set.mem_singleton_iff] at hw'c
      have hw' : w' = 0 := congr_arg Prod.fst hw'c
      have hc : c = α := congr_arg Prod.snd hw'c
      have hu : v' = u' := by
        have hfst : w' + v' = u' := congr_arg Prod.fst hsum
        rwa [hw', zero_add] at hfst
      have ht : t = s - α := by
        have hs : c + t = s := congr_arg Prod.snd hsum
        linarith
      rw [hu, ht] at hv't
      rwa [mem_epigraph_iff] at hv't
  rw [hepi, add_assoc]

/-- Linear translation formula for the Fenchel conjugate:
$(f - x')^\star(u') = f^\star(u' + x')$. -/
theorem fenchelConjugate_sub_linear
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (f : X → EReal) (x' u' : WeakDual ℝ X) :
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x ↦ f x -
      ((x' x : ℝ) : EReal)) u' =
      fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') := by
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  rw [TauCeti.weakDualPairing_flip_apply, TauCeti.weakDualPairing_flip_apply,
    EReal.sub_sub_coe_eq_add_coe_sub,
    ← EReal.coe_add]
  rfl

/-- Multiplier upper bound membership in $\mathrm{epi}\,f^\star + K$. -/
theorem mem_epigraph_fenchelConjugate_add_dualConeK_of_le
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_dom : (effectiveDomain f).Nonempty) (hCne : C.Nonempty) (hDne : D.Nonempty)
    {x' u' v' : WeakDual ℝ X} {y' : WeakDual ℝ Y} {s : ℝ}
    (huv : u' + v' = -A.weakDualMap y')
    (hle : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
      supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
        supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ (s : EReal)) :
    (x', s) ∈ epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D := by
  obtain ⟨x₀, hx₀⟩ := hf_dom
  rw [mem_effectiveDomain_iff] at hx₀
  have ha : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') ≠
    ⊥ :=
    TauCeti.fenchelConjugate_ne_bot ((TauCeti.weakDualPairing ℝ X).flip) hx₀ (u' +
      x')
  have hb : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ X).flip) hCne v'
  have hc : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ Y).flip) hDne y'
  have hab_bot :
      fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≠ ⊥ :=
    fun h ↦ (EReal.add_eq_bot_iff.mp h).elim ha hb
  have habc_top :
      fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≠ ⊤ :=
    ne_of_lt (hle.trans_lt (EReal.coe_lt_top s))
  have ha_top : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') ≠
    ⊤ := fun h ↦
    habc_top (by rw [h, EReal.top_add_of_ne_bot hb, EReal.top_add_of_ne_bot hc])
  have hb_top : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≠ ⊤ := fun h ↦
    habc_top (by rw [h, EReal.add_top_of_ne_bot ha, EReal.top_add_of_ne_bot hc])
  have hc_top : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≠ ⊤ := fun h ↦
    habc_top (by rw [h, EReal.add_top_of_ne_bot hab_bot])
  let ru : ℝ := (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' +
    x')).toReal
  let rv : ℝ := (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v').toReal
  let ry : ℝ := (supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y').toReal
  have hru : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') =
    (ru : EReal) :=
    (EReal.coe_toReal ha_top ha).symm
  have hrv : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' = (rv : EReal) :=
    (EReal.coe_toReal hb_top hb).symm
  have hry : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' = (ry : EReal) :=
    (EReal.coe_toReal hc_top hc).symm
  have hreal_le : ru + rv + ry ≤ s := by
    rw [hru, hrv, hry, ← EReal.coe_add, ← EReal.coe_add] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hu'_mem : (u' +
    x', s - rv - ry) ∈ epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) := by
    rw [mem_epigraph_iff, hru]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hy'_mem : (A.weakDualMap y', ry) ∈ dualSetLambda A D :=
    mem_dualSetLambda_iff.mpr ⟨y', rfl, hry⟩
  have hv'_mem : (v',
    rv) ∈ epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C) := by
    rw [mem_epigraph_iff, hrv]
  rw [dualConeK_def]
  refine ⟨(u' + x', s - rv - ry), hu'_mem, (A.weakDualMap y' + v', ry + rv),
    Set.add_mem_add hy'_mem hv'_mem, ?_⟩
  ext
  · change (u' + x') + (A.weakDualMap y' + v') = x'
    have hzero : u' + v' + A.weakDualMap y' = 0 := by rw [huv, neg_add_cancel]
    calc
      (u' + x') + (A.weakDualMap y' + v') = (u' + v' + A.weakDualMap y') + x' := by abel
      _ = x' := by rw [hzero, zero_add]
  · dsimp
    linarith

/-- Dual certificate extraction from a uniform lower bound $\alpha \le f(x)$ on
$C \cap \mathbb{A}^{-1}(D)$ under closedness regarding $\{(0_{X'}, -\alpha)\}$. -/
theorem exists_dual_certificate_of_forall_coe_le
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hfeas : (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty) (α : ℝ)
    (hprimal : ∀ x ∈ C ∩ A ⁻¹' D, (α : EReal) ≤ f x)
    (hcl : (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D).IsClosedRegarding
      {((0 : WeakDual ℝ X), -α)}) :
    ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
    ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
    ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
      fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
        supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ ((-α : ℝ) : EReal) ∧
      u' + v' = -A.weakDualMap y' := by
  obtain ⟨x₀, hx₀CB, hx₀Dom⟩ := hfeas
  let g : X → EReal := fun x ↦ f x - (α : EReal)
  have hg : InGamma g := by
    have h0 := hf.sub_affine (0 : WeakDual ℝ X) α
    have heq : (fun x : X ↦ f x + (((-(0 : WeakDual ℝ X) x - α : ℝ)) : EReal)) = g := by
      ext x
      have hz : (0 : WeakDual ℝ X) x = 0 := rfl
      rw [hz, neg_zero, zero_sub, EReal.coe_neg, ← sub_eq_add_neg]
    rwa [heq] at h0
  have hfeas_g : (C ∩ A ⁻¹' D ∩ effectiveDomain g).Nonempty := by
    refine ⟨x₀, hx₀CB, ?_⟩
    rw [mem_effectiveDomain_iff] at hx₀Dom ⊢
    dsimp [g]
    rw [← EReal.coe_toReal hx₀Dom (hf.ne_bot x₀), ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hcl_g :
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) g) +
        dualConeK A C D).IsClosedRegarding
        {((0 : WeakDual ℝ X), (0 : ℝ))} := by
    rw [epigraph_fenchelConjugate_sub_const_add_dualConeK]
    have hneg : (-((0 : WeakDual ℝ X), -α) : WeakDual ℝ X × ℝ) = (0, α) := by ext <;> simp
    rw [← hneg]
    exact (Set.isClosedRegarding_neg_singleton_add_zero_iff
      (a := ((0 : WeakDual ℝ X), -α))).mpr hcl
  have hprimal_g : FarkasPrimal A C D g := by
    rw [farkasPrimal_iff]
    intro x hx
    dsimp [g]
    rw [← ereal_add_coe_le_iff, zero_add]
    exact hprimal x hx
  have hdual_g : FarkasDual A C D g :=
    ((farkasPrimal_iff_farkasDual_iff_dualConeK hg hCconv hCcl hDconv hDcl hfeas_g).mpr
      hcl_g).mp hprimal_g
  rw [farkasDual_def] at hdual_g
  rcases hdual_g with ⟨u', hu'Dom, v', hv'Barr, y', hy'Barr, hsum_le, huv_eq⟩
  rw [mem_effectiveDomain_iff, fenchelConjugate_sub_const] at hu'Dom
  have hu'_top : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' ≠ ⊤ :=
    fun htop ↦
    hu'Dom (by rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot α)])
  refine ⟨u', mem_effectiveDomain_iff.mpr hu'_top, v', hv'Barr, y', hy'Barr, ?_, huv_eq⟩
  rw [fenchelConjugate_sub_const] at hsum_le
  have hassoc :
      (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' + (α : EReal)) +
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
            supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' =
        (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
            supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
              supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y') +
          (α : EReal) := by ac_rfl
  rw [hassoc, ereal_add_coe_le_iff, zero_sub, ← EReal.coe_neg] at hsum_le
  exact hsum_le

end PrivateHelpers

/-! ### Constrained convex minimization problem $(P)$ -/

section PrimalProblem

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The primal optimal value $\inf (P) := \inf \{ f(x) \mid x \in C \cap \mathbb{A}^{-1}(D) \}$
of the constrained minimization problem $(P)$. -/
noncomputable def primalOptVal (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    EReal :=
  ⨅ x ∈ C ∩ A ⁻¹' D, f x

/-- Definitional unfolding of `primalOptVal`. -/
theorem primalOptVal_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    primalOptVal A C D f = ⨅ x ∈ C ∩ A ⁻¹' D, f x := by rfl

/-- Every feasible point $x \in C \cap \mathbb{A}^{-1}(D)$ bounds `primalOptVal A C D f` from
above by $f(x)$. -/
theorem primalOptVal_le_of_mem {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    {x : X} (hx : x ∈ C ∩ A ⁻¹' D) : primalOptVal A C D f ≤ f x := by
  rw [primalOptVal_def]
  exact biInf_le f hx

/-- Lower-bound characterization of `primalOptVal`. -/
theorem le_primalOptVal_iff {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    {z : EReal} : z ≤ primalOptVal A C D f ↔ ∀ x ∈ C ∩ A ⁻¹' D, z ≤ f x := by
  rw [primalOptVal_def]
  exact le_iInf₂_iff

/-- A point $\bar{x} \in X$ is an *optimal solution* of $(P)$ if $\bar{x} \in C \cap
\mathbb{A}^{-1}(D)$ and $f(\bar{x}) \le f(x)$ for every feasible $x \in C \cap
\mathbb{A}^{-1}(D)$. -/
def IsPrimalOptimal (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) (xBar : X) : Prop :=
  xBar ∈ C ∩ A ⁻¹' D ∧ ∀ x ∈ C ∩ A ⁻¹' D, f xBar ≤ f x

/-- Definitional unfolding of `IsPrimalOptimal`. -/
theorem isPrimalOptimal_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) (xBar : X) :
    IsPrimalOptimal A C D f xBar =
      (xBar ∈ C ∩ A ⁻¹' D ∧ ∀ x ∈ C ∩ A ⁻¹' D, f xBar ≤ f x) := by rfl

@[simp, grind =]
theorem isPrimalOptimal_iff {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} {xBar : X} :
    IsPrimalOptimal A C D f xBar ↔
      xBar ∈ C ∩ A ⁻¹' D ∧ ∀ x ∈ C ∩ A ⁻¹' D, f xBar ≤ f x := by rfl

/-- If $\bar{x}$ is an optimal solution of $(P)$, then the primal optimal value equals
$f(\bar{x})$. -/
theorem IsPrimalOptimal.primalOptVal_eq {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {f : X → EReal} {xBar : X} (h : IsPrimalOptimal A C D f xBar) :
    primalOptVal A C D f = f xBar :=
  le_antisymm (primalOptVal_le_of_mem h.1) (le_primalOptVal_iff.mpr h.2)

/-- If $\inf (P) \neq +\infty$, then the feasible effective domain $C \cap \mathbb{A}^{-1}(D) \cap
\mathrm{dom}\,f$ is nonempty. -/
theorem nonempty_feas_of_primalOptVal_ne_top {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {f : X → EReal} (hopt : primalOptVal A C D f ≠ ⊤) :
    (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  apply hopt
  rw [primalOptVal_def, iInf_eq_top]
  intro x
  rw [iInf_eq_top]
  intro hx
  by_contra hfx
  have hmem : x ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f := ⟨hx, mem_effectiveDomain_iff.mpr hfx⟩
  rw [hemp] at hmem
  exact hmem

end PrimalProblem

/-! ### Unconditional subdifferential inclusions and optimality implications -/

section SubdifferentialAndUnconditionalOptimality

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Adding the normal cone $N(C, \bar{x})$ to $\partial f(\bar{x})$ is always contained in
$\partial(f + \delta_C)(\bar{x})$. -/
theorem subdifferential_add_normalCone_subset (f : X → EReal) (C : Set X) (xBar : X) :
    subdifferential ((TauCeti.weakDualPairing ℝ X).flip) f xBar +
      normalCone C xBar ⊆
      subdifferential ((TauCeti.weakDualPairing ℝ X).flip) (f +
        charIndicator C) xBar := by
  rintro _ ⟨u', hu', v', hv', rfl⟩
  have hfx_bot : ∀ x, f x ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (B := (TauCeti.weakDualPairing ℝ X).flip) hu'
  rw [TauCeti.mem_subdifferential_iff] at hu' ⊢
  rcases hu' with ⟨hbot, htop, hu'⟩
  rw [mem_normalCone_iff] at hv'
  rcases hv' with ⟨hxBarC, hv'⟩
  rw [Pi.add_apply, charIndicator_of_mem hxBarC, add_zero]
  refine ⟨hbot, htop, fun x ↦ ?_⟩
  rw [Pi.add_apply]
  by_cases hxC : x ∈ C
  · rw [charIndicator_of_mem hxC, add_zero, TauCeti.weakDualPairing_flip_apply]
    have hadd : (u' + v') (x - xBar) = u' (x - xBar) + v' (x - xBar) := rfl
    have hvle : (u' + v') (x - xBar) ≤ u' (x - xBar) := by linarith [hv' x hxC]
    calc
      f xBar + (((u' + v') (x - xBar) : ℝ) : EReal)
          ≤ f xBar + ((u' (x - xBar) : ℝ) : EReal) :=
            add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hvle)
      _ ≤ f x := by simpa [TauCeti.weakDualPairing_flip_apply] using hu' x
  · rw [charIndicator_of_notMem hxC, EReal.add_top_of_ne_bot (hfx_bot x)]
    exact le_top

/-- Direct image of the normal cone $N(D, \mathbb{A}\bar{x})$ under the adjoint map
$\mathbb{A}^\#$ is contained in the normal cone $N(\mathbb{A}^{-1}(D), \bar{x})$. -/
theorem weakDualMap_image_normalCone_subset (A : X →L[ℝ] Y) (D : Set Y) (xBar : X) :
    A.weakDualMap '' normalCone D (A xBar) ⊆ normalCone (A ⁻¹' D) xBar := by
  rintro _ ⟨y', hy', rfl⟩
  rw [mem_normalCone_iff] at hy' ⊢
  rcases hy' with ⟨hAxBar, hy'⟩
  refine ⟨hAxBar, fun x hx ↦ ?_⟩
  rw [A.weakDualMap_apply, map_sub]
  exact hy' (A x) hx

/-- Unconditional implication $\mathrm{(ii)} \Longrightarrow \mathrm{(iii)}$ in the optimality
characterization for $(P)$: any dual Fenchel–support certificate at $\bar{x} \in C \cap
\mathbb{A}^{-1}(D) \cap \mathrm{dom}\,f$ yields $0_{X'} \in \partial f(\bar{x}) + N(C, \bar{x})
+ \mathbb{A}^\#(N(D, \mathbb{A}\bar{x}))$. -/
theorem optimality_cond_two_imp_three
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} {xBar : X}
    (hxBar : xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f)
    (h : ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
      ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
      ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
        fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ -f xBar ∧
        u' + v' = -A.weakDualMap y') :
    (0 : WeakDual ℝ X) ∈
      subdifferential ((TauCeti.weakDualPairing ℝ X).flip) f xBar +
        normalCone C xBar +
        A.weakDualMap '' normalCone D (A xBar) := by
  rcases hxBar with ⟨⟨hxBarC, hxBarD⟩, hxBarDom⟩
  rcases h with ⟨u', hu'Dom, v', hv'Barr, y', hy'Barr, hsum_le, huv_eq⟩
  rw [mem_effectiveDomain_iff] at hxBarDom hu'Dom
  rw [mem_barrierCone_iff] at hv'Barr hy'Barr
  have hfxBar_bot : f xBar ≠ ⊥ := fun hbot ↦
    hu'Dom (TauCeti.fenchelConjugate_eq_top_of_eq_bot ((TauCeti.weakDualPairing ℝ X).flip) hbot u')
  have hu'_bot : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot ((TauCeti.weakDualPairing ℝ X).flip) hxBarDom u'
  have hv'_bot : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ X).flip) ⟨xBar,
      hxBarC⟩ v'
  have hy'_bot : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≠ ⊥ :=
    supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ Y).flip) ⟨A xBar,
      hxBarD⟩ y'
  let rf : ℝ := (f xBar).toReal
  let ru : ℝ := (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u').toReal
  let rv : ℝ := (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v').toReal
  let ry : ℝ := (supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y').toReal
  have hrf : f xBar = (rf : EReal) := (EReal.coe_toReal hxBarDom hfxBar_bot).symm
  have hru : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' =
    (ru : EReal) :=
    (EReal.coe_toReal hu'Dom hu'_bot).symm
  have hrv : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' = (rv : EReal) :=
    (EReal.coe_toReal hv'Barr hv'_bot).symm
  have hry : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' = (ry : EReal) :=
    (EReal.coe_toReal hy'Barr hy'_bot).symm
  have hsum_real : ru + rv + ry ≤ -rf := by
    rw [hrf, hru, hrv, hry, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add] at hsum_le
    exact EReal.coe_le_coe_iff.mp hsum_le
  have hfy : u' xBar ≤ rf + ru := by
    have h := TauCeti.le_toReal_add_toReal_fenchelConjugate
      ((TauCeti.weakDualPairing ℝ X).flip) hxBarDom hu'Dom
    rwa [TauCeti.weakDualPairing_flip_apply] at h
  have hvx : v' xBar ≤ rv := by
    have h := le_supportFun ((TauCeti.weakDualPairing ℝ X).flip) hxBarC v'
    rw [TauCeti.weakDualPairing_flip_apply, hrv] at h
    exact EReal.coe_le_coe_iff.mp h
  have hyAx : y' (A xBar) ≤ ry := by
    have h := le_supportFun ((TauCeti.weakDualPairing ℝ Y).flip) hxBarD y'
    rw [TauCeti.weakDualPairing_flip_apply, hry] at h
    exact EReal.coe_le_coe_iff.mp h
  have hcancel : u' xBar + v' xBar + y' (A xBar) = 0 := by
    have happ := congr_arg (fun w' : WeakDual ℝ X ↦ w' xBar) huv_eq
    have h1 : (u' + v') xBar = u' xBar + v' xBar := rfl
    have h2 : (-A.weakDualMap y') xBar = -(A.weakDualMap y' xBar) := rfl
    rw [h1, h2, A.weakDualMap_apply] at happ
    linarith
  have hu'_sub : u' ∈ subdifferential ((TauCeti.weakDualPairing ℝ X).flip) f xBar := by
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, hrf, hru, ← EReal.coe_add,
      TauCeti.weakDualPairing_flip_apply]
    exact EReal.coe_eq_coe_iff.mpr (by linarith)
  have hv'_norm : v' ∈ normalCone C xBar := by
    rw [mem_normalCone_iff_supportFun_le, hrv]
    exact ⟨hxBarC, EReal.coe_le_coe_iff.mpr (by linarith)⟩
  have hy'_norm : y' ∈ normalCone D (A xBar) := by
    rw [mem_normalCone_iff_supportFun_le, hry]
    exact ⟨hxBarD, EReal.coe_le_coe_iff.mpr (by linarith)⟩
  refine ⟨u' + v', Set.add_mem_add hu'_sub hv'_norm, A.weakDualMap y', ⟨y', hy'_norm, rfl⟩, ?_⟩
  change (u' + v') + A.weakDualMap y' = 0
  rw [huv_eq, neg_add_cancel]

/-- Unconditional implication $\mathrm{(iii)} \Longrightarrow \mathrm{(i)}$ in the optimality
characterization for $(P)$: if $0_{X'} \in \partial f(\bar{x}) + N(C, \bar{x}) +
\mathbb{A}^\#(N(D, \mathbb{A}\bar{x}))$, then $\bar{x}$ is an optimal solution of $(P)$. -/
theorem optimality_cond_three_imp_one
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} {xBar : X}
    (h : (0 : WeakDual ℝ X) ∈
      subdifferential ((TauCeti.weakDualPairing ℝ X).flip) f xBar +
        normalCone C xBar +
        A.weakDualMap '' normalCone D (A xBar)) :
    IsPrimalOptimal A C D f xBar := by
  rcases h with ⟨_, ⟨u', hu', v', hv', rfl⟩, w', hw', hsum⟩
  have hxBarC : xBar ∈ C := (mem_normalCone_iff.mp hv').1
  have hxBarD : xBar ∈ A ⁻¹' D :=
    (mem_normalCone_iff.mp (weakDualMap_image_normalCone_subset A D xBar hw')).1
  have hfeas : xBar ∈ C ∩ A ⁻¹' D := ⟨hxBarC, hxBarD⟩
  have huv_mem : u' +
    v' ∈ subdifferential ((TauCeti.weakDualPairing ℝ X).flip) (f +
      charIndicator C) xBar :=
    subdifferential_add_normalCone_subset f C xBar (Set.add_mem_add hu' hv')
  have hw'_mem : w' ∈ normalCone (A ⁻¹' D) xBar :=
    weakDualMap_image_normalCone_subset A D xBar hw'
  have h0_mem : (0 : WeakDual ℝ X) ∈
      subdifferential ((TauCeti.weakDualPairing ℝ X).flip) ((f + charIndicator C) +
        charIndicator (A ⁻¹' D))
        xBar := by
    rw [← hsum]
    exact subdifferential_add_normalCone_subset (f + charIndicator C) (A ⁻¹' D) xBar
      (Set.add_mem_add huv_mem hw'_mem)
  rw [add_assoc, ← charIndicator_inter C (A ⁻¹' D), TauCeti.mem_subdifferential_iff] at h0_mem
  rw [isPrimalOptimal_iff]
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  have hineq := h0_mem.2.2 x
  rw [Pi.add_apply, charIndicator_of_mem hfeas, add_zero, Pi.add_apply,
    charIndicator_of_mem hx, add_zero, TauCeti.weakDualPairing_flip_apply] at hineq
  have h0 : (0 : WeakDual ℝ X) (x - xBar) = 0 := rfl
  simpa [h0] using hineq

end SubdifferentialAndUnconditionalOptimality

/-! ### Optimality characterization for $(P)$ and reference-point counterexample -/

section OptimalityCharacterization

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

private lemma optimality_cond_one_imp_two
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} {xBar : X}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hxBar : xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f)
    (hcl : (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D).IsClosedRegarding
      {((0 : WeakDual ℝ X), -(f xBar).toReal)})
    (hopt : IsPrimalOptimal A C D f xBar) :
    ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
    ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
    ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
      fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
        supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ -f xBar ∧
      u' + v' = -A.weakDualMap y' := by
  have hxBar_top : f xBar ≠ ⊤ := mem_effectiveDomain_iff.mp hxBar.2
  have hfxBar_eq : f xBar = ((f xBar).toReal : EReal) :=
    (EReal.coe_toReal hxBar_top (hf.ne_bot xBar)).symm
  have hcert := exists_dual_certificate_of_forall_coe_le hf hCconv hCcl hDconv hDcl
    ⟨xBar, hxBar⟩ (f xBar).toReal (fun x hx ↦ hfxBar_eq ▸ hopt.2 x hx) hcl
  rwa [EReal.coe_neg, ← hfxBar_eq] at hcert

/-- **Optimality condition for $(P)$.** Let $f \in \Gamma(X)$, let $C \subseteq X$ and
$D \subseteq Y$ be closed convex sets, and let $\bar{x} \in C \cap \mathbb{A}^{-1}(D) \cap
\mathrm{dom}\,f$. If $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed regarding
$\{(0_{X'}, -(f(\bar{x})).\mathrm{toReal})\}$, then the following are equivalent:
1. $\bar{x}$ is an optimal solution of $(P)$;
2. there exist $u' \in \mathrm{dom}\,f^\star$, $v' \in \beta(C)$, and $\lambda \in \beta(D)$
   with $f^\star(u') + \sigma_C(v') + \sigma_D(\lambda) \le -f(\bar{x})$ and
   $u' + v' = -\mathbb{A}^\#\lambda$;
3. $0_{X'} \in \partial f(\bar{x}) + N(C, \bar{x}) + \mathbb{A}^\#(N(D, \mathbb{A}\bar{x}))$. -/
theorem optimality_tfae
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} {xBar : X}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hxBar : xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f)
    (hcl : (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D).IsClosedRegarding
      {((0 : WeakDual ℝ X), -(f xBar).toReal)}) :
    List.TFAE
      [IsPrimalOptimal A C D f xBar,
       ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
         ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
         ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
           fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
             supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
             supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ -f xBar ∧
           u' + v' = -A.weakDualMap y',
       (0 : WeakDual ℝ X) ∈
         subdifferential ((TauCeti.weakDualPairing ℝ X).flip) f xBar +
           normalCone C xBar +
           A.weakDualMap '' normalCone D (A xBar)] := by
  tfae_have 1 → 2 := optimality_cond_one_imp_two hf hCconv hCcl hDconv hDcl hxBar hcl
  tfae_have 2 → 3 := optimality_cond_two_imp_three hxBar
  tfae_have 3 → 1 := optimality_cond_three_imp_one
  tfae_finish

/-- Equivalence $\mathrm{(i)} \Longleftrightarrow \mathrm{(ii)}$ in the optimality characterization
for $(P)$. -/
theorem isPrimalOptimal_iff_exists_fenchelConjugate_le
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} {xBar : X}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hxBar : xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f)
    (hcl : (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D).IsClosedRegarding
      {((0 : WeakDual ℝ X), -(f xBar).toReal)}) :
    IsPrimalOptimal A C D f xBar ↔
      ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
      ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
      ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
        fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ -f xBar ∧
        u' + v' = -A.weakDualMap y' :=
  ⟨optimality_cond_one_imp_two hf hCconv hCcl hDconv hDcl hxBar hcl,
    fun h2 ↦ optimality_cond_three_imp_one (optimality_cond_two_imp_three hxBar h2)⟩

/-- Equivalence $\mathrm{(i)} \Longleftrightarrow \mathrm{(iii)}$ in the optimality
characterization for $(P)$. -/
theorem isPrimalOptimal_iff_zero_mem_subdifferential_sum
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} {xBar : X}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hxBar : xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f)
    (hcl : (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D).IsClosedRegarding
      {((0 : WeakDual ℝ X), -(f xBar).toReal)}) :
    IsPrimalOptimal A C D f xBar ↔
      (0 : WeakDual ℝ X) ∈
        subdifferential ((TauCeti.weakDualPairing ℝ X).flip) f xBar +
          normalCone C xBar +
          A.weakDualMap '' normalCone D (A xBar) :=
  ⟨fun h1 ↦ optimality_cond_two_imp_three hxBar
      (optimality_cond_one_imp_two hf hCconv hCcl hDconv hDcl hxBar hcl h1),
    optimality_cond_three_imp_one⟩

/-- Specialization of `optimality_tfae` when $f(\bar{x}) = 0$, recovering the reference point
$\{(0_{X'}, 0)\}$. -/
theorem optimality_tfae_of_eq_zero
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal} {xBar : X}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hxBar : xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f) (hf0 : f xBar = 0)
    (hcl : (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D).IsClosedRegarding
      {((0 : WeakDual ℝ X), (0 : ℝ))}) :
    List.TFAE
      [IsPrimalOptimal A C D f xBar,
       ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f),
         ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
         ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
           fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
             supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
             supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ -f xBar ∧
           u' + v' = -A.weakDualMap y',
       (0 : WeakDual ℝ X) ∈
         subdifferential ((TauCeti.weakDualPairing ℝ X).flip) f xBar +
           normalCone C xBar +
           A.weakDualMap '' normalCone D (A xBar)] :=
  optimality_tfae hf hCconv hCcl hDconv hDcl hxBar (by simpa [hf0] using hcl)

end OptimalityCharacterization

section OptimalityCounterexample

/-- Genuine-carrier counterexample on $X = \mathbb{R} \times \mathbb{R}$ and $Y = \mathbb{R}$
demonstrating that weak$^\star$-closedness of $\mathrm{epi}\,f^\star + K$ regarding
$\{(0_{X'}, 0)\}$ does not imply the dual or subdifferential optimality conditions when
$f(\bar{x}) \neq 0$. -/
theorem exists_counterexample_prop61nw_zero_ref :
    ∃ (A : (ℝ × ℝ) →L[ℝ] ℝ) (C : Set (ℝ × ℝ)) (D : Set ℝ)
      (f : ℝ × ℝ → EReal) (xBar : ℝ × ℝ),
      InGamma f ∧ C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      D.Nonempty ∧ Convex ℝ D ∧ IsClosed D ∧
      xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f ∧
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f) +
        dualConeK A C D).IsClosedRegarding {((0 : WeakDual ℝ (ℝ × ℝ)), (0 : ℝ))} ∧
      IsPrimalOptimal A C D f xBar ∧
      ¬ (∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f),
          ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) C,
          ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ ℝ).flip) D,
            fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f u' +
              supportFun ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) C v' +
              supportFun ((TauCeti.weakDualPairing ℝ ℝ).flip) D y' ≤ -f xBar ∧
            u' + v' = -A.weakDualMap y') ∧
      (0 : WeakDual ℝ (ℝ × ℝ)) ∉
        subdifferential ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f xBar +
          normalCone C xBar +
          A.weakDualMap '' normalCone D (A xBar) := by
  let A : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}
  let D : Set ℝ := {(0 : ℝ)}
  let u₀' : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (-ContinuousLinearMap.fst ℝ ℝ ℝ)
  let f : ℝ × ℝ → EReal := fun p ↦ ((u₀' p + (-1 : ℝ) : ℝ) : EReal)
  let xBar : ℝ × ℝ := (0, 0)
  have hf : InGamma f := inGamma_affine u₀' (-1)
  have hCne : C.Nonempty := ⟨(0, 0), by simp [C]⟩
  have hCconv : Convex ℝ C := by
    intro p hp q hq a b ha hb hab
    change (a * p.1 + b * q.1) ^ 2 ≤ a * p.2 + b * q.2
    have hpC : p.1 ^ 2 ≤ p.2 := hp
    have hqC : q.1 ^ 2 ≤ q.2 := hq
    have hdiff : (a * p.1 ^ 2 + b * q.1 ^ 2) - (a * p.1 + b * q.1) ^ 2 =
        (1 - a - b) * (a * p.1 ^ 2 + b * q.1 ^ 2) + a * b * (p.1 - q.1) ^ 2 := by ring
    have h0 : 1 - a - b = 0 := by linarith
    rw [h0, zero_mul, zero_add] at hdiff
    have hnn : 0 ≤ a * b * (p.1 - q.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hpC ha, mul_le_mul_of_nonneg_left hqC hb]
  have hCcl : IsClosed C := isClosed_le (continuous_fst.pow 2) continuous_snd
  have hDne : D.Nonempty := Set.singleton_nonempty 0
  have hDconv : Convex ℝ D := convex_singleton 0
  have hDcl : IsClosed D := isClosed_singleton
  have hxBar_feas : xBar ∈ C ∩ A ⁻¹' D := ⟨by simp [C, xBar], by simp [A, D, xBar]⟩
  have hxBar : xBar ∈ C ∩ A ⁻¹' D ∩ effectiveDomain f :=
    ⟨hxBar_feas, mem_effectiveDomain_iff.mpr (EReal.coe_ne_top _)⟩
  have hfeas_eq : ∀ x ∈ C ∩ A ⁻¹' D, x = xBar := by
    rintro ⟨x₁, x₂⟩ ⟨hxC, hxD⟩
    have hx₂ : x₂ = 0 := by simpa [A, D] using hxD
    have hx₁_sq : x₁ ^ 2 ≤ x₂ := hxC
    have hx₁ : x₁ = 0 := by nlinarith [sq_nonneg x₁]
    ext <;> simp [xBar, hx₁, hx₂]
  have hopt : IsPrimalOptimal A C D f xBar :=
    isPrimalOptimal_iff.mpr ⟨hxBar_feas, fun x hx ↦ by rw [hfeas_eq x hx]⟩
  have hcl_zero :
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f) +
        dualConeK A C D).IsClosedRegarding {((0 : WeakDual ℝ (ℝ × ℝ)), (0 : ℝ))} := by
    rw [Set.isClosedRegarding_singleton_iff,
      ← epigraph_fenchelConjugate_add_charIndicator_inter_preimage_eq_closure
        hf hCconv hCcl hDconv hDcl ⟨xBar, hxBar⟩,
      zero_mem_epigraph_fenchelConjugate_add_charIndicator_iff hf.ne_bot]
    intro hfp
    have hge := farkasPrimal_iff.mp hfp xBar hxBar_feas
    have hfxBar : f xBar = ((-1 : ℝ) : EReal) := by
      change (((-(0 : ℝ) + (-1 : ℝ) : ℝ)) : EReal) = ((-1 : ℝ) : EReal); norm_num
    rw [hfxBar] at hge
    linarith [EReal.coe_nonneg.mp hge]
  have hnot_three :
      (0 : WeakDual ℝ (ℝ × ℝ)) ∉
        subdifferential ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f xBar +
          normalCone C xBar +
          A.weakDualMap '' normalCone D (A xBar) := by
    rintro ⟨_, ⟨u', hu', v', hv', rfl⟩, w', ⟨y', _, rfl⟩, hsum⟩
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (0, 1)
    have hu'_le : u' e₁ ≤ -1 := by
      rw [TauCeti.mem_subdifferential_iff] at hu'
      have h := hu'.2.2 e₁
      have hfxBar : f xBar = ((-1 : ℝ) : EReal) := by
        change (((-(0 : ℝ) + (-1 : ℝ) : ℝ)) : EReal) = ((-1 : ℝ) : EReal); norm_num
      have hfe₁ : f e₁ = ((-2 : ℝ) : EReal) := by
        change (((-(1 : ℝ) + (-1 : ℝ) : ℝ)) : EReal) = ((-2 : ℝ) : EReal); norm_num
      have hsub : e₁ - xBar = e₁ := by ext <;> simp [e₁, xBar]
      rw [hfxBar, hfe₁, hsub, TauCeti.weakDualPairing_flip_apply, ← EReal.coe_add] at h
      linarith [EReal.coe_le_coe_iff.mp h]
    have hv'_le : v' e₁ ≤ 0 := by
      by_contra hv_pos_not
      have ha : 0 < v' e₁ := lt_of_not_ge hv_pos_not
      let b : ℝ := v' e₂
      let d : ℝ := |b| + 1
      have hd_pos : 0 < d := by positivity
      let t : ℝ := v' e₁ / d
      have ht_pos : 0 < t := div_pos ha hd_pos
      have hv_parab := (mem_normalCone_iff.mp hv').2 (t, t ^ 2) (by simp [C])
      have hdecomp : ((t, t ^ 2) : ℝ × ℝ) - xBar = t • e₁ + (t ^ 2) • e₂ := by
        ext <;> simp [e₁, e₂, xBar]
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hv_parab
      have hdb : 1 ≤ d + b := by dsimp [d]; linarith [neg_abs_le b]
      have hmul : d * (v' e₁ + t * b) = v' e₁ * (d + b) := by dsimp [t]; field_simp [hd_pos.ne']
      have hpos1 : 0 < d * (v' e₁ + t * b) := hmul ▸ mul_pos ha (by linarith)
      have hpos2 : 0 < v' e₁ + t * b := pos_of_mul_pos_right hpos1 hd_pos.le
      have hpos3 : 0 < t * (v' e₁ + t * b) := mul_pos ht_pos hpos2
      have hexpand : t * (v' e₁ + t * b) = t * v' e₁ + t ^ 2 * v' e₂ := by dsimp [b]; ring
      linarith
    have hw'_eq : A.weakDualMap y' e₁ = 0 := by
      rw [A.weakDualMap_apply]
      exact map_zero y'
    have happ := congr_arg (fun z' : WeakDual ℝ (ℝ × ℝ) ↦ z' e₁) hsum
    have hadd_eval : (u' + v' + A.weakDualMap y') e₁ =
        u' e₁ + v' e₁ + A.weakDualMap y' e₁ := rfl
    have h0_eval : (0 : WeakDual ℝ (ℝ × ℝ)) e₁ = 0 := rfl
    rw [hadd_eval, h0_eval, hw'_eq] at happ
    linarith
  exact ⟨A, C, D, f, xBar, hf, hCne, hCconv, hCcl, hDne, hDconv, hDcl, hxBar, hcl_zero, hopt,
    fun h2 ↦ hnot_three (optimality_cond_two_imp_three hxBar h2), hnot_three⟩

end OptimalityCounterexample

/-! ### Rockafellar Lagrangian $L$, dual problem $(P')$, weak duality, and strong duality -/

section LagrangianAndDuality

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The Lagrangian $L : X \times (\mathrm{WeakDual}\,\mathbb{R}\,X \times
\mathrm{WeakDual}\,\mathbb{R}\,Y) \to \overline{\mathbb{R}}$ associated with the perturbation
function `perturbationF`. -/
noncomputable def lagrangianL (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x : X) (p : WeakDual ℝ X × WeakDual ℝ Y) : EReal :=
  ⨅ uy : X × Y, (perturbationF A C D f x uy + ((p.1 uy.1 + p.2 uy.2 : ℝ) : EReal))

/-- Definitional unfolding of `lagrangianL`. -/
theorem lagrangianL_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x : X) (p : WeakDual ℝ X × WeakDual ℝ Y) :
    lagrangianL A C D f x p =
      ⨅ uy : X × Y, (perturbationF A C D f x uy + ((p.1 uy.1 + p.2 uy.2 : ℝ) : EReal)) := by
  rfl

private lemma ereal_lagrangian_term_eq (a : EReal) (uz c yd : ℝ) :
    a + ((c - uz - yd : ℝ) : EReal) = -(((uz : EReal) - a - (c : EReal)) + (yd : EReal)) := by
  cases a with
  | bot => simp [EReal.sub_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot yd)]
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top, EReal.bot_sub, EReal.bot_add,
      EReal.neg_bot]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_neg]
    exact EReal.coe_eq_coe_iff.mpr (by ring)

/-- Explicit piecewise representation of the Lagrangian $L(x, (u', \lambda))$ when $D$ and
$\mathrm{dom}\,f$ are nonempty. -/
theorem lagrangianL_eq_ite {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hDne : D.Nonempty) (hf_dom : (effectiveDomain f).Nonempty)
    (x : X) (u' : WeakDual ℝ X) (y' : WeakDual ℝ Y) :
    lagrangianL A C D f x (u', y') =
      (by classical exact if x ∈ C then
            -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' -
                (((u' + A.weakDualMap y') x : ℝ) : EReal) +
                  supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y')
          else ⊤) := by
  classical
  rw [lagrangianL_def]
  by_cases hxC : x ∈ C
  · simp only [hxC, ↓reduceIte]
    obtain ⟨x₀, hx₀⟩ := hf_dom
    rw [mem_effectiveDomain_iff] at hx₀
    let c : ℝ := (u' + A.weakDualMap y') x
    have hc_eq : c = u' x + y' (A x) := by
      change (u' + A.weakDualMap y') x = u' x + y' (A x)
      have h1 : (u' + A.weakDualMap y') x = u' x + A.weakDualMap y' x := rfl
      rw [h1, A.weakDualMap_apply]
    have hg_bot : (⨆ z : X, (((u' z : ℝ) : EReal) - f z - (c : EReal))) ≠ ⊥ := by
      intro hbot
      have hle : ((u' x₀ : ℝ) : EReal) - f x₀ - (c : EReal) ≤ ⊥ :=
        hbot ▸ le_iSup (fun z : X ↦ ((u' z : ℝ) : EReal) - f z - (c : EReal)) x₀
      cases hfx₀ : f x₀ with
      | top => exact hx₀ hfx₀
      | bot =>
        have htop : ((u' x₀ : ℝ) : EReal) - ⊥ = ⊤ := by rfl
        rw [hfx₀, htop, EReal.top_sub_coe] at hle
        exact top_ne_bot (le_bot_iff.mp hle)
      | coe r =>
        rw [hfx₀, ← EReal.coe_sub, ← EReal.coe_sub] at hle
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
    have hh_bot : (⨆ d : D, ((y' (d : Y) : ℝ) : EReal)) ≠ ⊥ := by
      obtain ⟨d₀, hd₀⟩ := hDne
      exact fun hbot ↦ EReal.coe_ne_bot _ (le_bot_iff.mp
        (hbot ▸ le_iSup (fun d : D ↦ ((y' (d : Y) : ℝ) : EReal)) ⟨d₀, hd₀⟩))
    have hconj_sub : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' -
      (c : EReal) =
        ⨆ z : X, (((u' z : ℝ) : EReal) - f z - (c : EReal)) := by
      rw [TauCeti.fenchelConjugate_apply, ← EReal.iSup_sub_coe]
      exact iSup_congr fun z ↦ by rw [TauCeti.weakDualPairing_flip_apply]
    have hsupp_eq : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' =
      ⨆ d : D, ((y' (d : Y) : ℝ) : EReal) := by
      rw [supportFun_apply, iSup_subtype]
      exact iSup_congr fun d ↦ iSup_congr fun _ ↦ by rw [TauCeti.weakDualPairing_flip_apply]
    rw [show ((u' + A.weakDualMap y') x : ℝ) = c from rfl, hconj_sub, hsupp_eq,
      ereal_iSup_add_iSup hg_bot hh_bot, ereal_neg_iSup]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun z ↦ ?_
      rw [ereal_neg_iSup]
      refine le_iInf fun ⟨d, hd⟩ ↦ ?_
      let uy : X × Y := (x - z, A x - d)
      refine (iInf_le (fun w : X × Y ↦
        perturbationF A C D f x w + ((u' w.1 + y' w.2 : ℝ) : EReal)) uy).trans ?_
      have hd_mem : A x - uy.2 ∈ D := by dsimp [uy]; simpa using hd
      rw [perturbationF_of_mem hxC hd_mem]
      have hxz : x - uy.1 = z := by dsimp [uy]; abel
      have hlin : u' uy.1 + y' uy.2 = c - u' z - y' d := by
        dsimp [uy]; rw [map_sub, map_sub, hc_eq]; ring
      change f (x - uy.1) + ((u' uy.1 + y' uy.2 : ℝ) : EReal) ≤ _
      rw [hxz, hlin, ereal_lagrangian_term_eq]
    · refine le_iInf fun uy ↦ ?_
      rw [perturbationF_def]
      by_cases hd : A x - uy.2 ∈ D
      · have hcond : x ∈ C ∧ A x - uy.2 ∈ D := ⟨hxC, hd⟩
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot]
        let z : X := x - uy.1
        let d : D := ⟨A x - uy.2, hd⟩
        refine (iInf_le _ z).trans ?_
        rw [ereal_neg_iSup]
        refine (iInf_le _ d).trans ?_
        have hlin : u' uy.1 + y' uy.2 = c - u' z - y' (d : Y) := by
          dsimp [z, d]; rw [hc_eq, map_sub, map_sub]; ring
        change _ ≤ f z + ((u' uy.1 + y' uy.2 : ℝ) : EReal)
        rw [hlin, ereal_lagrangian_term_eq]
      · have hcond : ¬ (x ∈ C ∧ A x - uy.2 ∈ D) := fun h ↦ hd h.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  · simp [perturbationF_def, hxC]

/-- The Lagrangian dual optimal value $\sup (P') := \sup_{(u', \lambda) \in X' \times Y'}
\inf_{x \in X} L(x, (u', \lambda))$. -/
noncomputable def dualOptVal (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) : EReal :=
  ⨆ p : WeakDual ℝ X × WeakDual ℝ Y, ⨅ x : X, lagrangianL A C D f x p

/-- Definitional unfolding of `dualOptVal`. -/
theorem dualOptVal_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    dualOptVal A C D f =
      ⨆ p : WeakDual ℝ X × WeakDual ℝ Y, ⨅ x : X, lagrangianL A C D f x p := by rfl

/-- Explicit Fenchel–support representation of the dual problem $(P')$ when $C$, $D$, and
$\mathrm{dom}\,f$ are nonempty. -/
theorem dualOptVal_eq_iSup {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCne : C.Nonempty) (hDne : D.Nonempty) (hf_dom : (effectiveDomain f).Nonempty) :
    dualOptVal A C D f =
      ⨆ (u' : WeakDual ℝ X) (v' : WeakDual ℝ X) (y' : WeakDual ℝ Y)
        (_ : u' + v' = -A.weakDualMap y'),
        -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y') := by
  classical
  obtain ⟨x₀, hx₀⟩ := hf_dom
  rw [mem_effectiveDomain_iff] at hx₀
  have hinner : ∀ (u' : WeakDual ℝ X) (y' : WeakDual ℝ Y),
      (⨅ x : X, lagrangianL A C D f x (u', y')) =
        -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (-A.weakDualMap y' -
            u') +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y') := by
    intro u' y'
    let v' : WeakDual ℝ X := -A.weakDualMap y' - u'
    let a : EReal := fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u'
    let b : EReal := supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y'
    have ha_bot : a ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot ((TauCeti.weakDualPairing ℝ X).flip) hx₀ u'
    have hb_bot : b ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ Y).flip) hDne y'
    have hterm : ∀ x : X, lagrangianL A C D f x (u', y') =
        if x ∈ C then -(a + ((v' x : ℝ) : EReal) + b) else ⊤ := by
      intro x
      rw [lagrangianL_eq_ite hDne ⟨x₀, mem_effectiveDomain_iff.mpr hx₀⟩ x u' y']
      by_cases hxC : x ∈ C
      · simp only [hxC, ↓reduceIte]
        have hvx : -((u' + A.weakDualMap y') x) = v' x := by
          change -(u' x + A.weakDualMap y' x) = -(A.weakDualMap y' x) - u' x; ring
        rw [sub_eq_add_neg, ← EReal.coe_neg, hvx]
      · simp [hxC]
    have hiInf_C : (⨅ x : X, lagrangianL A C D f x (u', y')) =
        ⨅ x : C, -(a + ((v' (x : X) : ℝ) : EReal) + b) := by
      refine le_antisymm
        (le_iInf fun x ↦ (iInf_le _ (x : X)).trans (by simp [hterm (x : X), x.2]))
        (le_iInf fun x ↦ ?_)
      rw [hterm x]
      by_cases hxC : x ∈ C
      · simpa [hxC] using iInf_le (fun z : C ↦ -(a + ((v' (z : X) : ℝ) : EReal) + b)) ⟨x, hxC⟩
      · simp [hxC]
    rw [hiInf_C, ← ereal_neg_iSup]
    congr 1
    have hsuppC : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' =
      ⨆ x : C, ((v' (x : X) : ℝ) : EReal) := by
      rw [supportFun_apply, iSup_subtype]
      exact iSup_congr fun x ↦ iSup_congr fun _ ↦ by rw [TauCeti.weakDualPairing_flip_apply]
    rw [hsuppC]
    obtain ⟨c₀, hc₀⟩ := hCne
    have hC_bot : (⨆ x : C, ((v' (x : X) : ℝ) : EReal)) ≠ ⊥ := fun hbot ↦
      EReal.coe_ne_bot _ (le_bot_iff.mp
        (hbot ▸ le_iSup (fun x : C ↦ ((v' (x : X) : ℝ) : EReal)) ⟨c₀, hc₀⟩))
    have hab_bot : (⨆ _ : Unit, (a + b)) ≠ ⊥ := by
      rw [iSup_const]
      exact fun hbot ↦ (EReal.add_eq_bot_iff.mp hbot).elim ha_bot hb_bot
    have hsum := ereal_iSup_add_iSup hab_bot hC_bot
    rw [iSup_const] at hsum
    calc
      (⨆ x : C, (a + ((v' (x : X) : ℝ) : EReal) + b))
          = ⨆ (_ : Unit) (x : C), ((a + b) + ((v' (x : X) : ℝ) : EReal)) := by
            rw [iSup_const]; exact iSup_congr fun _ ↦ by ac_rfl
      _ = (a + b) + ⨆ x : C, ((v' (x : X) : ℝ) : EReal) := hsum.symm
      _ = a + (⨆ x : C, ((v' (x : X) : ℝ) : EReal)) + b := by ac_rfl
  rw [dualOptVal_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨u', y'⟩ ↦ ?_
    rw [hinner u' y']
    have huv : u' + (-A.weakDualMap y' - u') = -A.weakDualMap y' := by abel
    exact le_iSup₂_of_le u' (-A.weakDualMap y' - u') (le_iSup₂_of_le y' huv le_rfl)
  · refine iSup₂_le fun u' v' ↦ iSup₂_le fun y' huv ↦ ?_
    have hv_eq : v' = -A.weakDualMap y' - u' := by rw [← huv]; abel
    subst hv_eq; rw [← hinner u' y']
    exact le_iSup (fun p : WeakDual ℝ X × WeakDual ℝ Y ↦ ⨅ x : X, lagrangianL A C D f x p) (u', y')

/-- **Weak duality between $(P)$ and $(P')$**: $\sup (P') \le \inf (P)$. -/
theorem dualOptVal_le_primalOptVal (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    dualOptVal A C D f ≤ primalOptVal A C D f := by
  rw [dualOptVal_def, le_primalOptVal_iff]
  refine fun x hx ↦ iSup_le fun p ↦ (iInf_le _ x).trans ?_
  rw [lagrangianL_def]
  refine (iInf_le _ (0, 0)).trans ?_
  have hp0 : ((p.1 (0 : X) + p.2 (0 : Y) : ℝ) : EReal) = 0 := by simp
  rw [hp0, add_zero, perturbationF_zero_right]
  classical
  simp [hx]

/-- Weak duality inequality for any multiplier decomposition $u' + v' = -\mathbb{A}^\# y'$. -/
theorem neg_fenchelConjugate_add_supportFun_le_primalOptVal
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    {u' v' : WeakDual ℝ X} {y' : WeakDual ℝ Y} (huv : u' + v' = -A.weakDualMap y') :
    -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
        supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y') ≤
          primalOptVal A C D f := by
  rw [le_primalOptVal_iff]
  intro x hx
  by_cases hfx : f x = ⊤
  · exact hfx ▸ le_top
  · calc
      -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y')
          ≤ dualOptVal A C D f := by
            rw [dualOptVal_eq_iSup ⟨x, hx.1⟩ ⟨A x, hx.2⟩ ⟨x, mem_effectiveDomain_iff.mpr hfx⟩]
            exact le_iSup₂_of_le u' v' (le_iSup₂_of_le y' huv le_rfl)
      _ ≤ primalOptVal A C D f := dualOptVal_le_primalOptVal A C D f
      _ ≤ f x := primalOptVal_le_of_mem hx

/-- **Strong duality** between $(P)$ and $(P')$, written $\inf (P) = \max (P')$: there exist
$u', v' \in \mathrm{WeakDual}\,\mathbb{R}\,X$ and $\lambda \in \mathrm{WeakDual}\,\mathbb{R}\,Y$
such that $u' + v' = -\mathbb{A}^\#\lambda$ and
$\inf (P) = -\big(f^\star(u') + \sigma_C(v') + \sigma_D(\lambda)\big)$. -/
def StrongDuality (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) : Prop :=
  ∃ (u' v' : WeakDual ℝ X) (y' : WeakDual ℝ Y),
    u' + v' = -A.weakDualMap y' ∧
    primalOptVal A C D f =
      -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
        supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y')

/-- Definitional unfolding of `StrongDuality`. -/
theorem strongDuality_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    StrongDuality A C D f =
      (∃ (u' v' : WeakDual ℝ X) (y' : WeakDual ℝ Y),
        u' + v' = -A.weakDualMap y' ∧
        primalOptVal A C D f =
          -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
            supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
            supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y')) := by rfl

/-- Strong duality holds unconditionally whenever $\inf (P) = -\infty$, witnessed by
$(0_{X'}, 0_{X'}, 0_{Y'})$. -/
theorem strongDuality_of_primalOptVal_eq_bot
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hbot : primalOptVal A C D f = ⊥) : StrongDuality A C D f := by
  have hCB : (C ∩ A ⁻¹' D).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [primalOptVal_def, hemp] at hbot
    simp at hbot
  obtain ⟨x₀, hx₀C, hx₀D⟩ := hCB
  have hf0_top : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f 0 =
    ⊤ := by
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    have hlt : ⨅ x ∈ C ∩ A ⁻¹' D, f x < ((-r : ℝ) : EReal) := by
      rw [← primalOptVal_def, hbot]; exact EReal.bot_lt_coe (-r)
    obtain ⟨x, hlt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨_, hfx⟩ := iInf_lt_iff.mp hlt
    refine lt_of_lt_of_le ?_
      (TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x 0)
    have h0x : (0 : WeakDual ℝ X) x = 0 := rfl
    rw [TauCeti.weakDualPairing_flip_apply, h0x, EReal.coe_zero, zero_sub]
    cases hval : f x with
    | bot => simp
    | top => rw [hval] at hfx; exact absurd hfx (not_lt_of_ge le_top)
    | coe s =>
      rw [hval] at hfx
      rw [← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hfx])
  rw [strongDuality_def]
  refine ⟨0, 0, 0, by simp, ?_⟩
  rw [hbot, hf0_top,
    supportFun_zero_right ((TauCeti.weakDualPairing ℝ X).flip) ⟨x₀, hx₀C⟩,
    supportFun_zero_right ((TauCeti.weakDualPairing ℝ Y).flip) ⟨A x₀, hx₀D⟩]
  simp

end LagrangianAndDuality

end Papers.arxiv_2503_04226
