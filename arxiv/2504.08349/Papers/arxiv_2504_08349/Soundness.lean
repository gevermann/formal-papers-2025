module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Ekaterina
   Piotrovskaya, Elaine Pimentel, "A Proof-Theoretic Approach to the Semantics of Classical
   Linear Logic", arXiv:2504.08349, https://arxiv.org/abs/2504.08349, DOI:
   https://doi.org/10.46298/entics.16888. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08349.BaseExtension
import Mathlib.Data.Multiset.AddSub

/-!
# Soundness of Classical $\mathrm{MALL}$

This module formalizes Section 4 (Soundness) and the corresponding Appendix proof of
Barroso-Nascimento, Piotrovskaya, and Pimentel, *"A Proof-Theoretic Approach to the Semantics of
Classical Linear Logic"* (`arXiv:2504.08349`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_08349.infSupports_raa`: semantic *reductio ad absurdum* in inferential
  support: if $\Gamma, \neg \phi \Vdash_{\mathcal{B}} \bot$, then
  $\Gamma \Vdash_{\mathcal{B}} \phi$.
- `Papers.arxiv_2504_08349.valid_ax`, `Papers.arxiv_2504_08349.valid_tensorI`,
  `Papers.arxiv_2504_08349.valid_tensorE`, `Papers.arxiv_2504_08349.valid_lolliI`,
  `Papers.arxiv_2504_08349.valid_lolliE`, `Papers.arxiv_2504_08349.valid_oneI`,
  `Papers.arxiv_2504_08349.valid_oneE`, `Papers.arxiv_2504_08349.valid_parrI`,
  `Papers.arxiv_2504_08349.valid_parrE`, `Papers.arxiv_2504_08349.valid_raa`,
  `Papers.arxiv_2504_08349.valid_ampI`, `Papers.arxiv_2504_08349.valid_ampE₁`,
  `Papers.arxiv_2504_08349.valid_ampE₂`, `Papers.arxiv_2504_08349.valid_plusI₁`,
  `Papers.arxiv_2504_08349.valid_plusI₂`, `Papers.arxiv_2504_08349.valid_plusE`,
  `Papers.arxiv_2504_08349.valid_topI`, `Papers.arxiv_2504_08349.valid_zeroE`: semantic
  validity of all inference rules of Classical $\mathrm{MALL}$.
- `Papers.arxiv_2504_08349.soundness`: soundness of Classical $\mathrm{MALL}$ with respect to
  base-extension semantics: if $\Gamma \vdash_{\mathrm{MALL}} \phi$, then $\Gamma \Vdash \phi$.

## Source correspondence

Corresponds to `soundness.tex` (Section 4) and
`appendix.tex` (Appendix proof of semantic *reductio ad absurdum*):

- Semantic *reductio ad absurdum*: `infSupports_raa`.
- Rule admissibility for validity: `valid_ax`, `valid_tensorI`, `valid_tensorE`, `valid_lolliI`,
  `valid_lolliE`, `valid_oneI`, `valid_oneE`, `valid_parrI`, `valid_parrE`, `valid_raa`,
  `valid_ampI`, `valid_ampE₁`, `valid_ampE₂`, `valid_plusI₁`, `valid_plusI₂`, `valid_plusE`,
  `valid_topI`, `valid_zeroE`.
- Soundness theorem: `soundness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_08349

open LinearLogic

universe u

variable {α : Type u}

/-! ### Semantic reductio ad absurdum -/

private theorem supports_neg_of_forall {D : AtomicBase α} {Ξ : Multiset (BaseAtom α)}
    {φ : MALLFormula α}
    (h : ∀ E, D ≤ E → ∀ Θ, Supports E Θ φ → Supports E (Θ + Ξ) .bot) :
    Supports D Ξ φ.neg :=
  infSupports_singleton_bot_iff.mp (infSupports_singleton_iff_forall.mpr h)

/-- Semantic *reductio ad absurdum* for inferential support: if
`\Gamma, \neg \phi \Vdash_{\mathcal{B}} \bot`, then `\Gamma \Vdash_{\mathcal{B}} \phi`. -/
theorem infSupports_raa {B : AtomicBase α} {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h : InfSupports B (Γ + {φ.neg}) 0 .bot) : InfSupports B Γ 0 φ := by
  induction φ generalizing B Γ with
  | atom a =>
    intro C hBC M hmap hsupp D hCD Ξ hderiv
    have hpart : InfSupports C {(MALLFormula.atom a).neg} ((M.map Prod.snd).sum + 0) .bot :=
      h.partial hBC hmap hsupp
    have hbot : Supports D (Ξ + {BaseAtom.atom a}) .bot := supports_bot_iff.mpr hderiv
    have hmap' : ({BaseAtom.atom a} : Multiset (BaseAtom α)).map BaseAtom.toFormula =
        {MALLFormula.atom a} := by simp
    have hinf : InfSupports D {MALLFormula.atom a} Ξ .bot := by
      rw [← hmap']
      exact infSupports_map_bot_iff.mpr (by simpa [add_comm] using hbot)
    have hneg : Supports D Ξ (MALLFormula.atom a).neg := infSupports_singleton_bot_iff.mp hinf
    have hres := (infSupports_singleton_iff_forall.mp hpart) D hCD Ξ hneg
    exact supports_bot_iff.mp (by simpa [add_comm, add_left_comm, add_assoc] using hres)
  | bot =>
    intro C hBC M hmap hsupp
    have hpart : InfSupports C {MALLFormula.bot.neg} ((M.map Prod.snd).sum + 0) .bot :=
      h.partial hBC hmap hsupp
    have hmap' : ({BaseAtom.bot} : Multiset (BaseAtom α)).map BaseAtom.toFormula =
        {.bot} := by simp
    have hinf : InfSupports C {.bot} 0 .bot := by
      rw [← hmap']
      exact infSupports_map_bot_iff.mpr (supports_bot_iff.mpr (BaseDerives.ax C .bot))
    have hneg : Supports C 0 MALLFormula.bot.neg := infSupports_singleton_bot_iff.mp hinf
    have hres := (infSupports_singleton_iff_forall.mp hpart) C le_rfl 0 hneg
    simpa using hres
  | tensor φ ψ _ _ =>
    intro C hBC M hmap hsupp
    have hpart : InfSupports C {(φ.tensor ψ).neg} ((M.map Prod.snd).sum + 0) .bot :=
      h.partial hBC hmap hsupp
    rw [supports_tensor_iff]
    intro D hCD Ξ hΞ
    have hneg : Supports D Ξ (φ.tensor ψ).neg := by
      refine supports_neg_of_forall (fun E hDE Θ hΘ => ?_)
      exact (supports_tensor_iff.mp hΘ) E le_rfl Ξ (hΞ.mono hDE)
    have hres := (infSupports_singleton_iff_forall.mp hpart) D hCD Ξ hneg
    simpa [add_comm, add_left_comm, add_assoc] using hres
  | lolli φ ψ _ _ =>
    intro C hBC M hmap hsupp
    have hpart : InfSupports C {(φ.lolli ψ).neg} ((M.map Prod.snd).sum + 0) .bot :=
      h.partial hBC hmap hsupp
    rw [supports_lolli_iff]
    intro D hCD Ξ Ω hΞ hΩ
    have hneg : Supports D (Ξ + Ω) (φ.lolli ψ).neg := by
      refine supports_neg_of_forall (fun E hDE Θ hΘ => ?_)
      have h1 := (supports_lolli_iff.mp hΘ) E le_rfl Ξ Ω (hΞ.mono hDE) (hΩ.mono hDE)
      simpa [add_assoc] using h1
    have hres := (infSupports_singleton_iff_forall.mp hpart) D hCD (Ξ + Ω) hneg
    simpa [add_comm, add_left_comm, add_assoc] using hres
  | one =>
    intro C hBC M hmap hsupp
    have hpart : InfSupports C {(MALLFormula.one).neg} ((M.map Prod.snd).sum + 0) .bot :=
      h.partial hBC hmap hsupp
    rw [supports_one_iff]
    intro D hCD Ξ hΞ
    have hneg : Supports D Ξ (MALLFormula.one).neg := by
      refine supports_neg_of_forall (fun E hDE Θ hΘ => ?_)
      exact (supports_one_iff.mp hΘ) E le_rfl Ξ (hΞ.mono hDE)
    have hres := (infSupports_singleton_iff_forall.mp hpart) D hCD Ξ hneg
    simpa [add_comm, add_left_comm, add_assoc] using hres
  | parr φ ψ _ _ =>
    intro C hBC M hmap hsupp
    have hpart : InfSupports C {(φ.parr ψ).neg} ((M.map Prod.snd).sum + 0) .bot :=
      h.partial hBC hmap hsupp
    rw [supports_parr_iff]
    intro D hCD Ξ Ω hΞ hΩ
    have hneg : Supports D (Ξ + Ω) (φ.parr ψ).neg := by
      refine supports_neg_of_forall (fun E hDE Θ hΘ => ?_)
      have h1 := (supports_parr_iff.mp hΘ) E le_rfl Ξ Ω (hΞ.mono hDE) (hΩ.mono hDE)
      simpa [add_assoc] using h1
    have hres := (infSupports_singleton_iff_forall.mp hpart) D hCD (Ξ + Ω) hneg
    simpa [add_comm, add_left_comm, add_assoc] using hres
  | amp φ ψ ih₁ ih₂ =>
    have hφbot : InfSupports B (Γ + {φ.neg}) 0 .bot := by
      rw [infSupports_add_iff]
      intro C hBC M₁ hmap₁ hsupp₁
      have hpart : InfSupports C {(φ.amp ψ).neg} ((M₁.map Prod.snd).sum + 0) .bot :=
        h.partial hBC hmap₁ hsupp₁
      rw [infSupports_singleton_iff_forall]
      intro D hCD Ξ hΞ
      have hneg : Supports D Ξ (φ.amp ψ).neg := by
        refine supports_neg_of_forall (fun E hDE Θ hΘ => ?_)
        have h1 : Supports E Θ φ := (supports_amp_iff.mp hΘ).1
        have h2 : InfSupports E {φ} Ξ .bot :=
          (infSupports_singleton_bot_iff.mpr hΞ).mono hDE
        exact (infSupports_singleton_iff_forall.mp h2) E le_rfl Θ h1
      have hres := (infSupports_singleton_iff_forall.mp hpart) D hCD Ξ hneg
      simpa [add_comm, add_left_comm, add_assoc] using hres
    have hψbot : InfSupports B (Γ + {ψ.neg}) 0 .bot := by
      rw [infSupports_add_iff]
      intro C hBC M₁ hmap₁ hsupp₁
      have hpart : InfSupports C {(φ.amp ψ).neg} ((M₁.map Prod.snd).sum + 0) .bot :=
        h.partial hBC hmap₁ hsupp₁
      rw [infSupports_singleton_iff_forall]
      intro D hCD Ξ hΞ
      have hneg : Supports D Ξ (φ.amp ψ).neg := by
        refine supports_neg_of_forall (fun E hDE Θ hΘ => ?_)
        have h1 : Supports E Θ ψ := (supports_amp_iff.mp hΘ).2
        have h2 : InfSupports E {ψ} Ξ .bot :=
          (infSupports_singleton_bot_iff.mpr hΞ).mono hDE
        exact (infSupports_singleton_iff_forall.mp h2) E le_rfl Θ h1
      have hres := (infSupports_singleton_iff_forall.mp hpart) D hCD Ξ hneg
      simpa [add_comm, add_left_comm, add_assoc] using hres
    have hφ : InfSupports B Γ 0 φ := ih₁ hφbot
    have hψ : InfSupports B Γ 0 ψ := ih₂ hψbot
    intro C hBC M hmap hsupp
    exact supports_amp_iff.mpr ⟨hφ C hBC M hmap hsupp, hψ C hBC M hmap hsupp⟩
  | plus φ ψ _ _ =>
    intro C hBC M hmap hsupp
    have hpart : InfSupports C {(φ.plus ψ).neg} ((M.map Prod.snd).sum + 0) .bot :=
      h.partial hBC hmap hsupp
    rw [supports_plus_iff]
    intro D hCD Ξ h₁ h₂
    have hneg : Supports D Ξ (φ.plus ψ).neg := by
      refine supports_neg_of_forall (fun E hDE Θ hΘ => ?_)
      exact (supports_plus_iff.mp hΘ) E le_rfl Ξ (h₁.mono hDE) (h₂.mono hDE)
    have hres := (infSupports_singleton_iff_forall.mp hpart) D hCD Ξ hneg
    simpa [add_comm, add_left_comm, add_assoc] using hres
  | top =>
    intro C hBC M hmap hsupp
    exact supports_top_iff.mpr trivial
  | zero =>
    intro C hBC M hmap hsupp
    have hpart : InfSupports C {(MALLFormula.zero).neg} ((M.map Prod.snd).sum + 0) .bot :=
      h.partial hBC hmap hsupp
    rw [supports_zero_iff]
    intro Δ
    have hneg : Supports C Δ (MALLFormula.zero).neg := by
      refine supports_neg_of_forall (fun E _ Θ hΘ => ?_)
      exact (supports_zero_iff.mp hΘ) Δ
    have hres := (infSupports_singleton_iff_forall.mp hpart) C le_rfl Δ hneg
    simpa [add_comm, add_left_comm, add_assoc] using hres

/-! ### Semantic rule admissibility and soundness -/

/-- Semantic admissibility of the identity rule `(Ax)`: `\phi \Vdash \phi`. -/
theorem valid_ax (φ : MALLFormula α) : Valid {φ} φ := by
  rw [valid_iff_infSupports_structural, infSupports_singleton_iff_forall]
  intro B _ Ξ hΞ
  simpa using hΞ

/-- Semantic admissibility of tensor introduction `(\otimes I)`:
from `\Gamma \Vdash \phi` and `\Delta \Vdash \psi`, infer
`\Gamma, \Delta \Vdash \phi \otimes \psi`. -/
theorem valid_tensorI {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : Valid Γ φ) (h₂ : Valid Δ ψ) : Valid (Γ + Δ) (φ.tensor ψ) := by
  intro B
  rw [infSupports_add_iff_forall]
  intro C _ M₁ M₂ hmap₁ hmap₂ hsupp₁ hsupp₂
  have hφ : Supports C (M₁.map Prod.snd).sum φ := by
    simpa using h₁ C C le_rfl M₁ hmap₁ hsupp₁
  have hψ : Supports C (M₂.map Prod.snd).sum ψ := by
    simpa using h₂ C C le_rfl M₂ hmap₂ hsupp₂
  rw [add_zero, supports_tensor_iff]
  intro D hCD Ξ hΞ
  exact (infSupports_pair_iff_forall.mp hΞ) D le_rfl
    (M₁.map Prod.snd).sum (M₂.map Prod.snd).sum (hφ.mono hCD) (hψ.mono hCD)

/-- Semantic admissibility of tensor elimination `(\otimes E)`:
from `\Gamma \Vdash \phi \otimes \psi` and `\Delta, \phi, \psi \Vdash \chi`, infer
`\Gamma, \Delta \Vdash \chi`. -/
theorem valid_tensorE {Γ Δ : Multiset (MALLFormula α)} {φ ψ χ : MALLFormula α}
    (h₁ : Valid Γ (φ.tensor ψ)) (h₂ : Valid (Δ + {φ, ψ}) χ) : Valid (Γ + Δ) χ := by
  intro B
  rw [infSupports_add_iff_forall]
  intro C _ M₁ M₂ hmap₁ hmap₂ hsupp₁ hsupp₂
  have htens : Supports C (M₁.map Prod.snd).sum (φ.tensor ψ) := by
    simpa using h₁ C C le_rfl M₁ hmap₁ hsupp₁
  have hinf : InfSupports C {φ, ψ} (M₂.map Prod.snd).sum χ := by
    simpa using (h₂ C).partial_add le_rfl hmap₂ hsupp₂
  simpa using supports_generic_tensor htens hinf

/-- Semantic admissibility of linear implication introduction `(\multimap I)`:
from `\Gamma, \phi \Vdash \psi`, infer `\Gamma \Vdash \phi \multimap \psi`. -/
theorem valid_lolliI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : Valid (Γ + {φ}) ψ) : Valid Γ (φ.lolli ψ) := by
  intro B C hBC M hmap hsupp
  exact infSupports_singleton_iff.mp ((h B).partial hBC hmap hsupp)

/-- Semantic admissibility of linear implication elimination `(\multimap E)`:
from `\Gamma \Vdash \phi \multimap \psi` and `\Delta \Vdash \phi`, infer
`\Gamma, \Delta \Vdash \psi`. -/
theorem valid_lolliE {Γ Δ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : Valid Γ (φ.lolli ψ)) (h₂ : Valid Δ φ) : Valid (Γ + Δ) ψ := by
  intro B
  rw [infSupports_add_iff_forall]
  intro C _ M₁ M₂ hmap₁ hmap₂ hsupp₁ hsupp₂
  have hlolli : Supports C (M₁.map Prod.snd).sum (φ.lolli ψ) := by
    simpa using h₁ C C le_rfl M₁ hmap₁ hsupp₁
  have hφ : Supports C (M₂.map Prod.snd).sum φ := by
    simpa using h₂ C C le_rfl M₂ hmap₂ hsupp₂
  have hψ : InfSupports C {ψ} 0 ψ :=
    infSupports_singleton_iff_forall.mpr (fun _ _ Ξ hΞ => by simpa using hΞ)
  exact supports_generic_lolli hlolli hφ hψ

/-- Semantic admissibility of multiplicative unit introduction `(1I)`: `\Vdash 1`. -/
theorem valid_oneI : Valid (0 : Multiset (MALLFormula α)) .one := by
  intro B
  rw [infSupports_zero_iff, supports_one_iff]
  intro C _ Δ hΔ
  simpa using hΔ

/-- Semantic admissibility of multiplicative unit elimination `(1E)`:
from `\Gamma \Vdash \phi` and `\Delta \Vdash 1`, infer `\Gamma, \Delta \Vdash \phi`. -/
theorem valid_oneE {Γ Δ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h₁ : Valid Γ φ) (h₂ : Valid Δ .one) : Valid (Γ + Δ) φ := by
  intro B
  rw [infSupports_add_iff_forall]
  intro C _ M₁ M₂ hmap₁ hmap₂ hsupp₁ hsupp₂
  have hφ : Supports C (M₁.map Prod.snd).sum φ := by
    simpa using h₁ C C le_rfl M₁ hmap₁ hsupp₁
  have hone : Supports C (M₂.map Prod.snd).sum .one := by
    simpa using h₂ C C le_rfl M₂ hmap₂ hsupp₂
  simpa [add_comm] using supports_generic_one hone hφ

/-- Semantic admissibility of multiplicative disjunction introduction `(\parr I)`:
from `\Gamma, \neg \phi, \neg \psi \Vdash \bot`, infer
`\Gamma \Vdash \phi \parr \psi`. -/
theorem valid_parrI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : Valid (Γ + {φ.neg, ψ.neg}) .bot) : Valid Γ (φ.parr ψ) := by
  intro B C hBC M hmap hsupp
  have hinf : InfSupports C {φ.neg, ψ.neg} (M.map Prod.snd).sum .bot := by
    simpa using (h B).partial_add hBC hmap hsupp
  rw [add_zero, supports_parr_iff]
  intro D hCD Ξ Ω hΞ hΩ
  have hnegφ : Supports D Ξ φ.neg := infSupports_singleton_bot_iff.mp hΞ
  have hnegψ : Supports D Ω ψ.neg := infSupports_singleton_bot_iff.mp hΩ
  have hres := (infSupports_pair_iff_forall.mp hinf) D hCD Ξ Ω hnegφ hnegψ
  simpa [add_comm, add_left_comm, add_assoc] using hres

/-- Semantic admissibility of multiplicative disjunction elimination `(\parr E)`:
from `\Gamma \Vdash \phi \parr \psi`, `\Delta, \phi \Vdash \bot`, and
`\Theta, \psi \Vdash \bot`, infer `\Gamma, \Delta, \Theta \Vdash \bot`. -/
theorem valid_parrE {Γ Δ Θ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : Valid Γ (φ.parr ψ)) (h₂ : Valid (Δ + {φ}) .bot) (h₃ : Valid (Θ + {ψ}) .bot) :
    Valid (Γ + Δ + Θ) .bot := by
  intro B
  rw [add_assoc, infSupports_add_iff]
  intro C _ M₁ hmap₁ hsupp₁
  rw [infSupports_add_iff]
  intro D hCD M₂ hmap₂ hsupp₂ E hDE M₃ hmap₃ hsupp₃
  have hsupp₁E : ∀ x ∈ M₁, Supports E x.2 x.1 :=
    fun x hx => (hsupp₁ x hx).mono (le_trans hCD hDE)
  have hsupp₂E : ∀ x ∈ M₂, Supports E x.2 x.1 :=
    fun x hx => (hsupp₂ x hx).mono hDE
  have hparr : Supports E (M₁.map Prod.snd).sum (φ.parr ψ) := by
    simpa using h₁ E E le_rfl M₁ hmap₁ hsupp₁E
  have hφ : InfSupports E {φ} (M₂.map Prod.snd).sum .bot := by
    simpa using (h₂ E).partial le_rfl hmap₂ hsupp₂E
  have hψ : InfSupports E {ψ} (M₃.map Prod.snd).sum .bot := by
    simpa using (h₃ E).partial le_rfl hmap₃ hsupp₃
  have hres := (supports_parr_iff.mp hparr) E le_rfl
    (M₂.map Prod.snd).sum (M₃.map Prod.snd).sum hφ hψ
  simpa [add_comm, add_left_comm, add_assoc] using hres

/-- Semantic admissibility of classical *reductio ad absurdum* `(Raa)`:
from `\Gamma, \neg \phi \Vdash \bot`, infer `\Gamma \Vdash \phi`. -/
theorem valid_raa {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h : Valid (Γ + {φ.neg}) .bot) : Valid Γ φ :=
  valid_iff_infSupports_structural.mpr
    (infSupports_raa (valid_iff_infSupports_structural.mp h))

/-- Semantic admissibility of additive conjunction introduction `(\with I)`:
from `\Gamma \Vdash \phi` and `\Gamma \Vdash \psi`, infer `\Gamma \Vdash \phi \with \psi`. -/
theorem valid_ampI {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h₁ : Valid Γ φ) (h₂ : Valid Γ ψ) : Valid Γ (φ.amp ψ) := by
  intro B C hBC M hmap hsupp
  exact supports_amp_iff.mpr ⟨h₁ B C hBC M hmap hsupp, h₂ B C hBC M hmap hsupp⟩

/-- Semantic admissibility of first additive conjunction projection `(\with E_1)`:
from `\Gamma \Vdash \phi \with \psi`, infer `\Gamma \Vdash \phi`. -/
theorem valid_ampE₁ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : Valid Γ (φ.amp ψ)) : Valid Γ φ := by
  intro B C hBC M hmap hsupp
  exact (supports_amp_iff.mp (h B C hBC M hmap hsupp)).1

/-- Semantic admissibility of second additive conjunction projection `(\with E_2)`:
from `\Gamma \Vdash \phi \with \psi`, infer `\Gamma \Vdash \psi`. -/
theorem valid_ampE₂ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : Valid Γ (φ.amp ψ)) : Valid Γ ψ := by
  intro B C hBC M hmap hsupp
  exact (supports_amp_iff.mp (h B C hBC M hmap hsupp)).2

/-- Semantic admissibility of left additive disjunction injection `(\oplus I_1)`:
from `\Gamma \Vdash \phi`, infer `\Gamma \Vdash \phi \oplus \psi`. -/
theorem valid_plusI₁ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : Valid Γ φ) : Valid Γ (φ.plus ψ) := by
  intro B C hBC M hmap hsupp
  rw [supports_plus_iff]
  intro D hCD Ξ hΞ₁ _
  have hφ : Supports D ((M.map Prod.snd).sum + 0) φ := (h B C hBC M hmap hsupp).mono hCD
  have hres := (infSupports_singleton_iff_forall.mp hΞ₁) D le_rfl ((M.map Prod.snd).sum + 0) hφ
  simpa [add_comm, add_left_comm, add_assoc] using hres

/-- Semantic admissibility of right additive disjunction injection `(\oplus I_2)`:
from `\Gamma \Vdash \psi`, infer `\Gamma \Vdash \phi \oplus \psi`. -/
theorem valid_plusI₂ {Γ : Multiset (MALLFormula α)} {φ ψ : MALLFormula α}
    (h : Valid Γ ψ) : Valid Γ (φ.plus ψ) := by
  intro B C hBC M hmap hsupp
  rw [supports_plus_iff]
  intro D hCD Ξ _ hΞ₂
  have hψ : Supports D ((M.map Prod.snd).sum + 0) ψ := (h B C hBC M hmap hsupp).mono hCD
  have hres := (infSupports_singleton_iff_forall.mp hΞ₂) D le_rfl ((M.map Prod.snd).sum + 0) hψ
  simpa [add_comm, add_left_comm, add_assoc] using hres

/-- Semantic admissibility of additive disjunction elimination `(\oplus E)`:
from `\Gamma \Vdash \phi \oplus \psi`, `\Delta, \phi \Vdash \chi`, and
`\Delta, \psi \Vdash \chi`, infer `\Gamma, \Delta \Vdash \chi`. -/
theorem valid_plusE {Γ Δ : Multiset (MALLFormula α)} {φ ψ χ : MALLFormula α}
    (h₁ : Valid Γ (φ.plus ψ)) (h₂ : Valid (Δ + {φ}) χ) (h₃ : Valid (Δ + {ψ}) χ) :
    Valid (Γ + Δ) χ := by
  intro B
  rw [infSupports_add_iff_forall]
  intro C _ M₁ M₂ hmap₁ hmap₂ hsupp₁ hsupp₂
  have hplus : Supports C (M₁.map Prod.snd).sum (φ.plus ψ) := by
    simpa using h₁ C C le_rfl M₁ hmap₁ hsupp₁
  have hφ : InfSupports C {φ} (M₂.map Prod.snd).sum χ := by
    simpa using (h₂ C).partial le_rfl hmap₂ hsupp₂
  have hψ : InfSupports C {ψ} (M₂.map Prod.snd).sum χ := by
    simpa using (h₃ C).partial le_rfl hmap₂ hsupp₂
  simpa using supports_generic_plus hplus hφ hψ

/-- Semantic admissibility of additive truth introduction `(\top I)`:
`\Gamma \Vdash \top`. -/
theorem valid_topI (Γ : Multiset (MALLFormula α)) : Valid Γ .top := by
  intro _ _ _ _ _ _
  exact supports_top_iff.mpr trivial

/-- Semantic admissibility of additive falsum elimination `(0E)`:
from `\Gamma \Vdash 0`, infer `\Gamma, \Delta \Vdash \phi`. -/
theorem valid_zeroE {Γ Δ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h : Valid Γ .zero) : Valid (Γ + Δ) φ := by
  intro B
  rw [infSupports_add_iff_forall]
  intro C _ M₁ M₂ hmap₁ _ hsupp₁ _
  have hzero : Supports C (M₁.map Prod.snd).sum .zero := by
    simpa using h C C le_rfl M₁ hmap₁ hsupp₁
  simpa using supports_generic_zero (Δ := (M₂.map Prod.snd).sum) hzero

/-- Soundness of Classical $\mathrm{MALL}$ with respect to base-extension semantics:
if `\Gamma \vdash_{\mathrm{MALL}} \phi`, then `\Gamma \Vdash \phi`. -/
theorem soundness {Γ : Multiset (MALLFormula α)} {φ : MALLFormula α}
    (h : MALLProves Γ φ) : Valid Γ φ := by
  obtain ⟨d⟩ := h
  induction d with
  | ax φ => exact valid_ax φ
  | raa _ ih => exact valid_raa ih
  | topI Γ => exact valid_topI Γ
  | zeroE _ _ _ ih => exact valid_zeroE ih
  | tensorI _ _ ih₁ ih₂ => exact valid_tensorI ih₁ ih₂
  | tensorE _ _ ih₁ ih₂ => exact valid_tensorE ih₁ ih₂
  | oneI => exact valid_oneI
  | oneE _ _ ih₁ ih₂ => exact valid_oneE ih₁ ih₂
  | lolliI _ ih => exact valid_lolliI ih
  | lolliE _ _ ih₁ ih₂ => exact valid_lolliE ih₁ ih₂
  | parrI _ ih => exact valid_parrI ih
  | parrE _ _ _ ih₁ ih₂ ih₃ => exact valid_parrE ih₁ ih₂ ih₃
  | ampI _ _ ih₁ ih₂ => exact valid_ampI ih₁ ih₂
  | ampE₁ _ ih => exact valid_ampE₁ ih
  | ampE₂ _ ih => exact valid_ampE₂ ih
  | plusI₁ _ ih => exact valid_plusI₁ ih
  | plusI₂ _ ih => exact valid_plusI₂ ih
  | plusE _ _ _ ih₁ ih₂ ih₃ => exact valid_plusE ih₁ ih₂ ih₃

end Papers.arxiv_2504_08349
