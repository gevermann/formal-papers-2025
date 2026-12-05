module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Kuldeep
   Saha, "Corrigendum to "Topology of matching complexes of complete graphs via discrete Morse
   theory'' [arXiv:2305.02973, Discrete Math. Theor. Comput. Sci. 26:3#13 (2024)]",
   arXiv:2505.01477 (v1), https://arxiv.org/abs/2505.01477. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01477.BaseField
import Mathlib.Tactic.FinCases

/-!
# Explicit Gradient Paths, Classification, and Unique Bijections on $M_7$

This module constructs the seven explicit $\mathcal{M}^*$-gradient paths from the codimension-one
faces of the critical $2$-simplices $\eta_1, \eta_2, \eta_3$ to the critical $1$-simplices
$\sigma_1, \sigma_2, \sigma_3, \sigma_4$ in $M_7$ (Figures 1–3 of `arXiv:2505.01477v1`), proves
exhaustive step-by-step classifications of all face-to-critical paths from $\eta_1, \eta_2, \eta_3$
with respect to $\mathcal{M}^*$, refutes the motivating premise of Conjecture 5.1 of `[mms]`, and
establishes path uniqueness `(i)–(iii)` and permutation uniqueness for both two-pair and three-pair
simultaneous cancellation.

## Main declarations

- `pathEta3Sigma1`, `pathEta3Sigma2`, `pathEta3Sigma3`, `pathEta1Sigma4`, `pathEta1Sigma1`,
  `pathEta2Sigma2`, `pathEta2Sigma3`: the seven explicit gradient paths in Figures 1–3, together
  with `_isFaceToCritPath` proofs.
- `isFaceToCritPath_eta3_iff`, `isFaceToCritPath_eta1_iff`, `isFaceToCritPath_eta2_iff`:
  exhaustive classifications of all face-to-critical $\mathcal{M}^*$-paths from $\eta_3, \eta_1,
  \eta_2$ to any critical simplex.
- `not_exists_faceToCritPath_eta3_sigma4`, `exists_faceToCritPath_eta3_sigma1`,
  `not_mms_conjecture51_premise`: Section 1 refutation of the Conjecture 5.1 premise.
- `unique_faceToCritPath_eta1_sigma4`, `unique_faceToCritPath_eta2_sigma3`,
  `unique_faceToCritPath_eta3_sigma1`: Section 2 uniqueness `(i)–(iii)`.
- `cancelEta3`, `cancelSigma3`, `cancelGamma3`, `hersh_unique_perm_three`, `cancelEta2`,
  `cancelSigma2`, `cancelGamma2`, `hersh_unique_perm_two`: simultaneous cancellation tuples and
  unique bijection theorems for $\mathcal{M}^\odot$ and $\mathcal{M}^{**}$.

## Source correspondence

- `matching-complex-corrigendum.tex` (`arXiv:2505.01477v1`):
  - Section 1 (L54–L588, Figure 1 `\label{eta3}`): `pathEta3Sigma1`–`pathEta3Sigma3`,
    `isFaceToCritPath_eta3_iff`, `not_exists_faceToCritPath_eta3_sigma4`,
    `exists_faceToCritPath_eta3_sigma1`, `not_mms_conjecture51_premise`,
    `cancelEta2`–`cancelGamma2`, `hersh_unique_perm_two`.
  - Section 2 (L589–L1327, Figures 2 `\label{eta1}` and 3 `\label{eta2}`):
    `pathEta1Sigma4`, `pathEta1Sigma1`, `pathEta2Sigma2`, `pathEta2Sigma3`,
    `isFaceToCritPath_eta1_iff`, `isFaceToCritPath_eta2_iff`,
    `unique_faceToCritPath_eta1_sigma4`, `unique_faceToCritPath_eta2_sigma3`,
    `unique_faceToCritPath_eta3_sigma1`, `cancelEta3`–`cancelGamma3`, `hersh_unique_perm_three`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2505_01477

open Finset AbstractSimplicialComplex

/-! ### 1. Explicit gradient paths from Figures 1–3 -/

@[expose] public section

/-- Gradient path from a face of $\eta_3$ to $\sigma_1$ (Figure 1, top branch). -/
def pathEta3Sigma1 : List (Finset K7.edgeSet) :=
  [ {mkEdge v11 v22, mkEdge v12 v23},
    {mkEdge v12 v23, mkEdge v13 v31},
    {mkEdge v13 v31, mkEdge v21 v22},
    sigma1 ]

/-- Gradient path from a face of $\eta_3$ to $\sigma_2$ (Figure 1, middle branch). -/
def pathEta3Sigma2 : List (Finset K7.edgeSet) :=
  [ {mkEdge v11 v22, mkEdge v12 v23},
    {mkEdge v11 v22, mkEdge v13 v31},
    {mkEdge v13 v31, mkEdge v21 v23},
    sigma2 ]

/-- Gradient path from a face of $\eta_3$ to $\sigma_3$ (Figure 1, bottom branch). -/
def pathEta3Sigma3 : List (Finset K7.edgeSet) :=
  [ {mkEdge v11 v22, mkEdge v12 v23},
    {mkEdge v12 v23, mkEdge v13 v31},
    {mkEdge v12 v23, mkEdge v21 v22},
    sigma3 ]

/-- Gradient path from a face of $\eta_1$ to $\sigma_4$ (Figure 2, top branch). -/
def pathEta1Sigma4 : List (Finset K7.edgeSet) :=
  [ {mkEdge v12 v22, mkEdge v13 v23},
    {mkEdge v12 v22, mkEdge v11 v31},
    {mkEdge v12 v22, mkEdge v21 v23},
    sigma4 ]

/-- Gradient path from a face of $\eta_1$ to $\sigma_1$ (Figure 2, bottom branch). -/
def pathEta1Sigma1 : List (Finset K7.edgeSet) :=
  [ {mkEdge v12 v22, mkEdge v13 v23},
    {mkEdge v13 v23, mkEdge v11 v31},
    {mkEdge v13 v23, mkEdge v21 v22},
    sigma1 ]

/-- Gradient path from a face of $\eta_2$ to $\sigma_2$ (Figure 3, top branch). -/
def pathEta2Sigma2 : List (Finset K7.edgeSet) :=
  [ {mkEdge v11 v22, mkEdge v12 v21},
    {mkEdge v11 v22, mkEdge v13 v31},
    {mkEdge v13 v31, mkEdge v21 v23},
    sigma2 ]

/-- Gradient path from a face of $\eta_2$ to $\sigma_3$ (Figure 3, bottom branch). -/
def pathEta2Sigma3 : List (Finset K7.edgeSet) :=
  [ {mkEdge v12 v21, mkEdge v23 v31},
    {mkEdge v11 v13, mkEdge v23 v31},
    sigma3 ]

end

/-! ### 2. General path construction and exhaustive search helpers -/

private lemma mkStep {α α' : Finset K7.edgeSet} (e : K7.edgeSet)
    (hup : cascadeUpFrom isMatching7 mStarSeq α = some (insert e α))
    (hsub : α' ⊂ insert e α) (hcard : (insert e α).card = α'.card + 1)
    (hne : α' ≠ α) : mStar.GradStep α α' :=
  ⟨insert e α, by rw [mStar_up_apply]; exact hup, ⟨hsub, hcard⟩, hne⟩

private lemma isFaceToCritPath_of_chain {η α₀ : Finset K7.edgeSet}
    {tail : List (Finset K7.edgeSet)} {σ : Finset K7.edgeSet} {e : K7.edgeSet}
    (he : e ∈ η) (h0 : η.erase e = α₀)
    (htail : tail ≠ []) (hmem : ∀ α ∈ tail, α ∈ M7)
    (hchain : (α₀ :: tail).IsChain mStar.GradStep)
    (hstep0 : mStar.GradStep α₀ (tail.head htail))
    (hlast : tail.getLast htail = σ) :
    mStar.IsFaceToCritPath η σ (α₀ :: tail) := by
  refine ⟨List.cons_ne_nil α₀ tail, ⟨List.cons_ne_nil α₀ tail, ?_, hchain⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hstep0.mem_and_card_eq.1
    · exact hmem x hxt
  · exact isCodimOneFace_iff_exists_erase.mpr ⟨e, he, h0.symm⟩
  · simpa [List.getLast_cons htail] using hlast

private lemma isFaceToCritPath_chain4 {η α₀ α₁ α₂ σ : Finset K7.edgeSet}
    {e : K7.edgeSet} (he : e ∈ η) (h0 : η.erase e = α₀)
    (s0 : mStar.GradStep α₀ α₁) (s1 : mStar.GradStep α₁ α₂) (s2 : mStar.GradStep α₂ σ) :
    mStar.IsFaceToCritPath η σ [α₀, α₁, α₂, σ] :=
  isFaceToCritPath_of_chain he h0 (List.cons_ne_nil α₁ [α₂, σ])
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact s1.mem_and_card_eq.1
      · exact s2.mem_and_card_eq.1
      · exact s2.mem_and_card_eq.2.1)
    (List.isChain_cons_cons.mpr ⟨s0, List.isChain_cons_cons.mpr
      ⟨s1, List.isChain_cons_cons.mpr ⟨s2, List.isChain_singleton σ⟩⟩⟩)
    s0 rfl

private lemma isFaceToCritPath_chain3 {η α₀ α₁ σ : Finset K7.edgeSet}
    {e : K7.edgeSet} (he : e ∈ η) (h0 : η.erase e = α₀)
    (s0 : mStar.GradStep α₀ α₁) (s1 : mStar.GradStep α₁ σ) :
    mStar.IsFaceToCritPath η σ [α₀, α₁, σ] :=
  isFaceToCritPath_of_chain he h0 (List.cons_ne_nil α₁ [σ])
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact s1.mem_and_card_eq.1
      · exact s1.mem_and_card_eq.2.1)
    (List.isChain_cons_cons.mpr ⟨s0, List.isChain_cons_cons.mpr ⟨s1, List.isChain_singleton σ⟩⟩)
    s0 rfl

private def IsDeadTail (α : Finset K7.edgeSet) : Prop :=
  ∀ {σ : Finset K7.edgeSet} {rest : List (Finset K7.edgeSet)},
    mStar.IsCritical σ → mStar.IsGradientPath (α :: rest) →
    (α :: rest).getLast (List.cons_ne_nil α rest) = σ → False

private lemma isDeadTail_of_eq {α α' : Finset K7.edgeSet} (h : α = α')
    (hd : IsDeadTail α') : IsDeadTail α := h ▸ hd

private lemma isDeadTail_of_down {α : Finset K7.edgeSet}
    (hdown : (cascadeDownFrom isMatching7 mStarSeq α).isSome = true) : IsDeadTail α := by
  intro σ rest hσ hpath hlast
  rw [← mStar_down_apply] at hdown
  cases hd : mStar.down α with
  | none => rw [hd] at hdown; cases hdown
  | some δ =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      have hdn := hσ.down_eq_none
      rw [← hlast, hd] at hdn; cases hdn
    | cons α' rest' =>
      obtain ⟨β, hup', hfc, hne⟩ := (List.isChain_cons_cons.mp hpath.2.2).1
      rw [mStar.up_none_of_down_some hd] at hup'; cases hup'

private lemma critical_leaf_eq {α σ : Finset K7.edgeSet} {rest : List (Finset K7.edgeSet)}
    (hup : mStar.up α = none) (hpath : mStar.IsGradientPath (α :: rest))
    (hlast : (α :: rest).getLast (List.cons_ne_nil α rest) = σ) :
    σ = α ∧ rest = [] := by
  cases rest with
  | nil => simp only [List.getLast_singleton] at hlast; exact ⟨hlast.symm, rfl⟩
  | cons α' rest' =>
    exfalso; obtain ⟨β, hup', hfc, hne⟩ := (List.isChain_cons_cons.mp hpath.2.2).1
    rw [hup] at hup'; cases hup'

private lemma up_three_cases {α : Finset K7.edgeSet} (α₁ α₂ : Finset K7.edgeSet)
    (e₀ e₁ e₂ : K7.edgeSet) (hup : cascadeUpFrom isMatching7 mStarSeq α = some {e₀, e₁, e₂})
    (h0 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₀ = α)
    (h1 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₁ = α₁)
    (h2 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₂ = α₂)
    {σ : Finset K7.edgeSet} {rest : List (Finset K7.edgeSet)}
    (hσ : mStar.IsCritical σ) (hpath : mStar.IsGradientPath (α :: rest))
    (hlast : (α :: rest).getLast (List.cons_ne_nil α rest) = σ) :
    ∃ rest', (rest = α₁ :: rest' ∧ mStar.IsGradientPath (α₁ :: rest') ∧
        (α₁ :: rest').getLast (List.cons_ne_nil α₁ rest') = σ) ∨
      (rest = α₂ :: rest' ∧ mStar.IsGradientPath (α₂ :: rest') ∧
        (α₂ :: rest').getLast (List.cons_ne_nil α₂ rest') = σ) := by
  rw [← mStar_up_apply] at hup
  cases rest with
  | nil =>
    exfalso; simp only [List.getLast_singleton] at hlast
    have hu := hσ.up_eq_none; rw [← hlast, hup] at hu; cases hu
  | cons α' rest' =>
    have hchain := List.isChain_cons_cons.mp hpath.2.2
    have htail : mStar.IsGradientPath (α' :: rest') :=
      ⟨List.cons_ne_nil α' rest', fun x hx ↦ hpath.2.1 x (List.mem_cons_of_mem α hx), hchain.2⟩
    have hlast' : (α' :: rest').getLast (List.cons_ne_nil α' rest') = σ := by
      simpa [List.getLast_cons (List.cons_ne_nil α' rest')] using hlast
    obtain ⟨β', hup', hface, hne⟩ := hchain.1
    rw [hup] at hup'; cases hup'
    obtain ⟨x, hx, hα'⟩ := isCodimOneFace_iff_exists_erase.mp hface
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hne (hα'.trans h0)).elim
    · have ha : α' = α₁ := hα'.trans h1; subst ha; exact ⟨rest', Or.inl ⟨rfl, htail, hlast'⟩⟩
    · have ha : α' = α₂ := hα'.trans h2; subst ha; exact ⟨rest', Or.inr ⟨rfl, htail, hlast'⟩⟩

private lemma isDeadTail_of_up {α : Finset K7.edgeSet} (e₀ e₁ e₂ : K7.edgeSet)
    (hup : cascadeUpFrom isMatching7 mStarSeq α = some {e₀, e₁, e₂})
    (h0 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₀ = α)
    (h1 : IsDeadTail (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₁))
    (h2 : IsDeadTail (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₂)) :
    IsDeadTail α := by
  intro σ rest hσ hpath hlast
  rcases up_three_cases (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₁)
      (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₂)
      e₀ e₁ e₂ hup h0 rfl rfl hσ hpath hlast with
    ⟨r', ⟨rfl, h', hl'⟩ | ⟨rfl, h', hl'⟩⟩
  · exact h1 hσ h' hl'
  · exact h2 hσ h' hl'

private lemma isDeadTail_of_up_downs {α : Finset K7.edgeSet} (e₀ e₁ e₂ : K7.edgeSet)
    (hup : cascadeUpFrom isMatching7 mStarSeq α = some {e₀, e₁, e₂})
    (h0 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₀ = α)
    (hd1 : (cascadeDownFrom isMatching7 mStarSeq
      (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₁)).isSome = true)
    (hd2 : (cascadeDownFrom isMatching7 mStarSeq
      (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₂)).isSome = true) :
    IsDeadTail α :=
  isDeadTail_of_up e₀ e₁ e₂ hup h0 (isDeadTail_of_down hd1) (isDeadTail_of_down hd2)

private lemma up_three_live_dead {α : Finset K7.edgeSet} (α₁ : Finset K7.edgeSet)
    (e₀ e₁ e₂ : K7.edgeSet) (hup : cascadeUpFrom isMatching7 mStarSeq α = some {e₀, e₁, e₂})
    (h0 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₀ = α)
    (h1 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₁ = α₁)
    (hdead : IsDeadTail (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₂))
    {σ : Finset K7.edgeSet} {rest : List (Finset K7.edgeSet)}
    (hσ : mStar.IsCritical σ) (hpath : mStar.IsGradientPath (α :: rest))
    (hlast : (α :: rest).getLast (List.cons_ne_nil α rest) = σ) :
    ∃ rest', rest = α₁ :: rest' ∧ mStar.IsGradientPath (α₁ :: rest') ∧
      (α₁ :: rest').getLast (List.cons_ne_nil α₁ rest') = σ := by
  rcases up_three_cases α₁ (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₂)
      e₀ e₁ e₂ hup h0 h1 rfl hσ hpath hlast with
    ⟨r', ⟨rfl, h', hl'⟩ | ⟨rfl, h', hl'⟩⟩
  · exact ⟨r', rfl, h', hl'⟩
  · exact (hdead hσ h' hl').elim

private lemma up_three_to_crit {α σ' : Finset K7.edgeSet}
    (e₀ e₁ e₂ : K7.edgeSet) (hup : cascadeUpFrom isMatching7 mStarSeq α = some {e₀, e₁, e₂})
    (h0 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₀ = α)
    (h1 : ({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₁ = σ')
    (hcrit : mStar.up σ' = none)
    (hdead : IsDeadTail (({e₀, e₁, e₂} : Finset K7.edgeSet).erase e₂))
    {σ : Finset K7.edgeSet} {rest : List (Finset K7.edgeSet)}
    (hσ : mStar.IsCritical σ) (hpath : mStar.IsGradientPath (α :: rest))
    (hlast : (α :: rest).getLast (List.cons_ne_nil α rest) = σ) :
    σ = σ' ∧ rest = [σ'] := by
  obtain ⟨r', rfl, h', hl'⟩ := up_three_live_dead σ' e₀ e₁ e₂ hup h0 h1 hdead hσ hpath hlast
  obtain ⟨rfl, rfl⟩ := critical_leaf_eq hcrit h' hl'
  exact ⟨rfl, rfl⟩

private lemma faceToCritPath_split_three {η : Finset K7.edgeSet}
    (α₁ α₂ α₃ : Finset K7.edgeSet) {σ : Finset K7.edgeSet}
    {e₁ e₂ e₃ : K7.edgeSet} {γ : List (Finset K7.edgeSet)}
    (hη : η = {e₁, e₂, e₃})
    (h1 : η.erase e₁ = α₁) (h2 : η.erase e₂ = α₂) (h3 : η.erase e₃ = α₃)
    (h : mStar.IsFaceToCritPath η σ γ) :
    ∃ rest,
      (γ = α₁ :: rest ∧ mStar.IsGradientPath (α₁ :: rest) ∧
        (α₁ :: rest).getLast (List.cons_ne_nil α₁ rest) = σ) ∨
      (γ = α₂ :: rest ∧ mStar.IsGradientPath (α₂ :: rest) ∧
        (α₂ :: rest).getLast (List.cons_ne_nil α₂ rest) = σ) ∨
      (γ = α₃ :: rest ∧ mStar.IsGradientPath (α₃ :: rest) ∧
        (α₃ :: rest).getLast (List.cons_ne_nil α₃ rest) = σ) := by
  obtain ⟨hne, hpath, hface, hlast⟩ := h
  cases γ with
  | nil => exact (hne rfl).elim
  | cons α₀ rest =>
    simp only [List.head_cons] at hface
    obtain ⟨e, he, hα₀⟩ := isCodimOneFace_iff_exists_erase.mp hface
    rw [hη] at he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have ha : α₀ = α₁ := hα₀.trans h1; subst ha; exact ⟨rest, Or.inl ⟨rfl, hpath, hlast⟩⟩
    · have ha : α₀ = α₂ := hα₀.trans h2
      subst ha; exact ⟨rest, Or.inr (Or.inl ⟨rfl, hpath, hlast⟩)⟩
    · have ha : α₀ = α₃ := hα₀.trans h3
      subst ha; exact ⟨rest, Or.inr (Or.inr ⟨rfl, hpath, hlast⟩)⟩

/-! ### 3. Criticality checks and shared dead/convergent subtrees -/

private lemma isCritical_of_remAt {σ : Finset K7.edgeSet}
    (h : cascadeRemAt isMatching7 mStarSeq 9 σ = true) : mStar.IsCritical σ :=
  (isCritical_mStar_iff_remAt σ).mpr h

private lemma isCritical_eta3 : mStar.IsCritical eta3 := isCritical_of_remAt (by decide)
private lemma isCritical_sigma1 : mStar.IsCritical sigma1 := isCritical_of_remAt (by decide)
private lemma isCritical_sigma2 : mStar.IsCritical sigma2 := isCritical_of_remAt (by decide)
private lemma isCritical_sigma3 : mStar.IsCritical sigma3 := isCritical_of_remAt (by decide)
private lemma isCritical_sigma4 : mStar.IsCritical sigma4 := isCritical_of_remAt (by decide)

private lemma isDeadTail_2131_2223 : IsDeadTail {mkEdge v21 v31, mkEdge v22 v23} :=
  isDeadTail_of_up_downs (mkEdge v12 v13) (mkEdge v21 v31) (mkEdge v22 v23)
    (by decide) (by decide) (by decide) (by decide)

private lemma isDeadTail_2131_1113 : IsDeadTail {mkEdge v21 v31, mkEdge v11 v13} :=
  isDeadTail_of_up (mkEdge v22 v23) (mkEdge v21 v31) (mkEdge v11 v13) (by decide) (by decide)
    (isDeadTail_of_down (by decide)) (isDeadTail_of_eq (by decide) isDeadTail_2131_2223)

private lemma isDeadTail_2131_1112 : IsDeadTail {mkEdge v21 v31, mkEdge v11 v12} :=
  isDeadTail_of_up (mkEdge v22 v23) (mkEdge v21 v31) (mkEdge v11 v12) (by decide) (by decide)
    (isDeadTail_of_down (by decide)) (isDeadTail_of_eq (by decide) isDeadTail_2131_2223)

private lemma u3A2_crit_cases {σ : Finset K7.edgeSet} {rest : List (Finset K7.edgeSet)}
    (hσ : mStar.IsCritical σ)
    (hpath : mStar.IsGradientPath ({mkEdge v11 v22, mkEdge v13 v31} :: rest))
    (hlast : ({mkEdge v11 v22, mkEdge v13 v31} :: rest).getLast (List.cons_ne_nil _ _) = σ) :
    σ = sigma2 ∧ rest = [{mkEdge v13 v31, mkEdge v21 v23}, sigma2] := by
  obtain ⟨r1, rfl, h1, hl1⟩ := up_three_live_dead {mkEdge v13 v31, mkEdge v21 v23}
    (mkEdge v21 v23) (mkEdge v11 v22) (mkEdge v13 v31) (by decide) (by decide) (by decide)
    (isDeadTail_of_up_downs (mkEdge v12 v13) (mkEdge v11 v22) (mkEdge v21 v23)
      (by decide) (by decide) (by decide) (by decide))
    hσ hpath hlast
  obtain ⟨rfl, rfl⟩ := up_three_to_crit (mkEdge v11 v12) (mkEdge v13 v31) (mkEdge v21 v23)
    (by decide) (by decide) (by decide) isCritical_sigma2.up_eq_none
    (isDeadTail_of_down (by decide)) hσ h1 hl1
  exact ⟨rfl, rfl⟩

/-! ### 4. Verification of the seven explicit gradient paths -/

public section

/-- `pathEta3Sigma1` is a valid face-to-critical `mStar`-path from `eta3` to `sigma1`. -/
theorem pathEta3Sigma1_isFaceToCritPath : mStar.IsFaceToCritPath eta3 sigma1 pathEta3Sigma1 :=
  isFaceToCritPath_chain4 (e := mkEdge v21 v31) (by decide) (by decide)
    (mkStep (mkEdge v13 v31) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v21 v22) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v11 v12) (by decide) (by decide) (by decide) (by decide))

/-- `pathEta3Sigma2` is a valid face-to-critical `mStar`-path from `eta3` to `sigma2`. -/
theorem pathEta3Sigma2_isFaceToCritPath : mStar.IsFaceToCritPath eta3 sigma2 pathEta3Sigma2 :=
  isFaceToCritPath_chain4 (e := mkEdge v21 v31) (by decide) (by decide)
    (mkStep (mkEdge v13 v31) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v21 v23) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v11 v12) (by decide) (by decide) (by decide) (by decide))

/-- `pathEta3Sigma3` is a valid face-to-critical `mStar`-path from `eta3` to `sigma3`. -/
theorem pathEta3Sigma3_isFaceToCritPath : mStar.IsFaceToCritPath eta3 sigma3 pathEta3Sigma3 :=
  isFaceToCritPath_chain4 (e := mkEdge v21 v31) (by decide) (by decide)
    (mkStep (mkEdge v13 v31) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v21 v22) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v11 v13) (by decide) (by decide) (by decide) (by decide))

/-- `pathEta1Sigma4` is a valid face-to-critical `mStar`-path from `eta1` to `sigma4`. -/
theorem pathEta1Sigma4_isFaceToCritPath : mStar.IsFaceToCritPath eta1 sigma4 pathEta1Sigma4 :=
  isFaceToCritPath_chain4 (e := mkEdge v21 v31) (by decide) (by decide)
    (mkStep (mkEdge v11 v31) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v21 v23) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v11 v13) (by decide) (by decide) (by decide) (by decide))

/-- `pathEta1Sigma1` is a valid face-to-critical `mStar`-path from `eta1` to `sigma1`. -/
theorem pathEta1Sigma1_isFaceToCritPath : mStar.IsFaceToCritPath eta1 sigma1 pathEta1Sigma1 :=
  isFaceToCritPath_chain4 (e := mkEdge v21 v31) (by decide) (by decide)
    (mkStep (mkEdge v11 v31) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v21 v22) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v11 v12) (by decide) (by decide) (by decide) (by decide))

/-- `pathEta2Sigma2` is a valid face-to-critical `mStar`-path from `eta2` to `sigma2`. -/
theorem pathEta2Sigma2_isFaceToCritPath : mStar.IsFaceToCritPath eta2 sigma2 pathEta2Sigma2 :=
  isFaceToCritPath_chain4 (e := mkEdge v23 v31) (by decide) (by decide)
    (mkStep (mkEdge v13 v31) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v21 v23) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v11 v12) (by decide) (by decide) (by decide) (by decide))

/-- `pathEta2Sigma3` is a valid face-to-critical `mStar`-path from `eta2` to `sigma3`. -/
theorem pathEta2Sigma3_isFaceToCritPath : mStar.IsFaceToCritPath eta2 sigma3 pathEta2Sigma3 :=
  isFaceToCritPath_chain3 (e := mkEdge v11 v22) (by decide) (by decide)
    (mkStep (mkEdge v11 v13) (by decide) (by decide) (by decide) (by decide))
    (mkStep (mkEdge v21 v22) (by decide) (by decide) (by decide) (by decide))

end

/-! ### 5. Exhaustive classification of face-to-critical paths -/

public section

/-- Exhaustive classification of all `mStar` face-to-critical paths starting from `eta3`. -/
theorem isFaceToCritPath_eta3_iff {σ : Finset K7.edgeSet} {γ : List (Finset K7.edgeSet)}
    (hσ : mStar.IsCritical σ) :
    mStar.IsFaceToCritPath eta3 σ γ ↔
      (σ = sigma1 ∧ γ = pathEta3Sigma1) ∨
      (σ = sigma2 ∧ γ = pathEta3Sigma2) ∨
      (σ = sigma3 ∧ γ = pathEta3Sigma3) := by
  constructor
  · intro h
    rcases faceToCritPath_split_three {mkEdge v11 v22, mkEdge v12 v23}
        {mkEdge v21 v31, mkEdge v12 v23} {mkEdge v21 v31, mkEdge v11 v22}
        (rfl : eta3 = _) (by decide) (by decide) (by decide) h with
      ⟨r0, ⟨rfl, h0, hl0⟩ | ⟨rfl, h0, hl0⟩ | ⟨rfl, h0, hl0⟩⟩
    · rcases up_three_cases {mkEdge v12 v23, mkEdge v13 v31} {mkEdge v11 v22, mkEdge v13 v31}
          (mkEdge v13 v31) (mkEdge v11 v22) (mkEdge v12 v23)
          (by decide) (by decide) (by decide) (by decide) hσ h0 hl0 with
        ⟨r1, ⟨rfl, h1, hl1⟩ | ⟨rfl, h1, hl1⟩⟩
      · rcases up_three_cases {mkEdge v13 v31, mkEdge v21 v22} {mkEdge v12 v23, mkEdge v21 v22}
            (mkEdge v21 v22) (mkEdge v12 v23) (mkEdge v13 v31)
            (by decide) (by decide) (by decide) (by decide) hσ h1 hl1 with
          ⟨r2, ⟨rfl, h2, hl2⟩ | ⟨rfl, h2, hl2⟩⟩
        · obtain ⟨rfl, rfl⟩ := up_three_to_crit (mkEdge v11 v12) (mkEdge v13 v31) (mkEdge v21 v22)
            (by decide) (by decide) (by decide) isCritical_sigma1.up_eq_none
            (isDeadTail_of_down (by decide)) hσ h2 hl2
          exact Or.inl ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl⟩ := up_three_to_crit (mkEdge v11 v13) (mkEdge v12 v23) (mkEdge v21 v22)
            (by decide) (by decide) (by decide) isCritical_sigma3.up_eq_none
            (isDeadTail_of_down (by decide)) hσ h2 hl2
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := u3A2_crit_cases hσ h1 hl1
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact (isDeadTail_of_up (mkEdge v11 v13) (mkEdge v21 v31) (mkEdge v12 v23)
        (by decide) (by decide) (isDeadTail_of_down (by decide))
        (isDeadTail_of_eq (by decide) isDeadTail_2131_1113) hσ h0 hl0).elim
    · exact (isDeadTail_of_up_downs (mkEdge v12 v13) (mkEdge v21 v31) (mkEdge v11 v22)
        (by decide) (by decide) (by decide) (by decide) hσ h0 hl0).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact pathEta3Sigma1_isFaceToCritPath
    · exact pathEta3Sigma2_isFaceToCritPath
    · exact pathEta3Sigma3_isFaceToCritPath

/-- Exhaustive classification of all `mStar` face-to-critical paths starting from `eta1`. -/
theorem isFaceToCritPath_eta1_iff {σ : Finset K7.edgeSet} {γ : List (Finset K7.edgeSet)}
    (hσ : mStar.IsCritical σ) :
    mStar.IsFaceToCritPath eta1 σ γ ↔
      (σ = sigma4 ∧ γ = pathEta1Sigma4) ∨ (σ = sigma1 ∧ γ = pathEta1Sigma1) := by
  constructor
  · intro h
    rcases faceToCritPath_split_three {mkEdge v13 v23, mkEdge v21 v31}
        {mkEdge v12 v22, mkEdge v21 v31} {mkEdge v12 v22, mkEdge v13 v23}
        (rfl : eta1 = _) (by decide) (by decide) (by decide) h with
      ⟨r0, ⟨rfl, h0, hl0⟩ | ⟨rfl, h0, hl0⟩ | ⟨rfl, h0, hl0⟩⟩
    · exact (isDeadTail_of_up (mkEdge v11 v12) (mkEdge v13 v23) (mkEdge v21 v31)
        (by decide) (by decide) (isDeadTail_of_eq (by decide) isDeadTail_2131_1112)
        (isDeadTail_of_down (by decide)) hσ h0 hl0).elim
    · exact (isDeadTail_of_up (mkEdge v11 v13) (mkEdge v12 v22) (mkEdge v21 v31)
        (by decide) (by decide) (isDeadTail_of_eq (by decide) isDeadTail_2131_1113)
        (isDeadTail_of_down (by decide)) hσ h0 hl0).elim
    · rcases up_three_cases {mkEdge v12 v22, mkEdge v11 v31} {mkEdge v13 v23, mkEdge v11 v31}
          (mkEdge v11 v31) (mkEdge v13 v23) (mkEdge v12 v22)
          (by decide) (by decide) (by decide) (by decide) hσ h0 hl0 with
        ⟨r1, ⟨rfl, h1, hl1⟩ | ⟨rfl, h1, hl1⟩⟩
      · obtain ⟨r2, rfl, h2, hl2⟩ := up_three_live_dead {mkEdge v12 v22, mkEdge v21 v23}
          (mkEdge v21 v23) (mkEdge v11 v31) (mkEdge v12 v22) (by decide) (by decide) (by decide)
          (isDeadTail_of_up_downs (mkEdge v12 v13) (mkEdge v11 v31) (mkEdge v21 v23)
            (by decide) (by decide) (by decide) (by decide))
          hσ h1 hl1
        obtain ⟨rfl, rfl⟩ := up_three_to_crit (mkEdge v11 v13) (mkEdge v12 v22) (mkEdge v21 v23)
          (by decide) (by decide) (by decide) isCritical_sigma4.up_eq_none
          (isDeadTail_of_down (by decide)) hσ h2 hl2
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨r2, rfl, h2, hl2⟩ := up_three_live_dead {mkEdge v13 v23, mkEdge v21 v22}
          (mkEdge v21 v22) (mkEdge v11 v31) (mkEdge v13 v23) (by decide) (by decide) (by decide)
          (isDeadTail_of_up_downs (mkEdge v12 v13) (mkEdge v11 v31) (mkEdge v21 v22)
            (by decide) (by decide) (by decide) (by decide))
          hσ h1 hl1
        obtain ⟨rfl, rfl⟩ := up_three_to_crit (mkEdge v11 v12) (mkEdge v13 v23) (mkEdge v21 v22)
          (by decide) (by decide) (by decide) isCritical_sigma1.up_eq_none
          (isDeadTail_of_down (by decide)) hσ h2 hl2
        exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact pathEta1Sigma4_isFaceToCritPath
    · exact pathEta1Sigma1_isFaceToCritPath

/-- Exhaustive classification of all `mStar` face-to-critical paths starting from `eta2`. -/
theorem isFaceToCritPath_eta2_iff {σ : Finset K7.edgeSet} {γ : List (Finset K7.edgeSet)}
    (hσ : mStar.IsCritical σ) :
    mStar.IsFaceToCritPath eta2 σ γ ↔
      (σ = sigma2 ∧ γ = pathEta2Sigma2) ∨ (σ = sigma3 ∧ γ = pathEta2Sigma3) := by
  constructor
  · intro h
    rcases faceToCritPath_split_three {mkEdge v12 v21, mkEdge v23 v31}
        {mkEdge v11 v22, mkEdge v23 v31} {mkEdge v11 v22, mkEdge v12 v21}
        (rfl : eta2 = _) (by decide) (by decide) (by decide) h with
      ⟨r0, ⟨rfl, h0, hl0⟩ | ⟨rfl, h0, hl0⟩ | ⟨rfl, h0, hl0⟩⟩
    · obtain ⟨r1, rfl, h1, hl1⟩ := up_three_live_dead {mkEdge v11 v13, mkEdge v23 v31}
        (mkEdge v11 v13) (mkEdge v12 v21) (mkEdge v23 v31) (by decide) (by decide) (by decide)
        (isDeadTail_of_down (by decide)) hσ h0 hl0
      obtain ⟨rfl, rfl⟩ := up_three_to_crit (mkEdge v21 v22) (mkEdge v23 v31) (mkEdge v11 v13)
        (by decide) (by decide) (by decide) isCritical_sigma3.up_eq_none
        (isDeadTail_of_up_downs (mkEdge v12 v13) (mkEdge v23 v31) (mkEdge v21 v22)
          (by decide) (by decide) (by decide) (by decide))
        hσ h1 hl1
      exact Or.inr ⟨rfl, rfl⟩
    · exact (isDeadTail_of_up_downs (mkEdge v12 v13) (mkEdge v11 v22) (mkEdge v23 v31)
        (by decide) (by decide) (by decide) (by decide) hσ h0 hl0).elim
    · obtain ⟨r1, rfl, h1, hl1⟩ := up_three_live_dead {mkEdge v11 v22, mkEdge v13 v31}
        (mkEdge v13 v31) (mkEdge v12 v21) (mkEdge v11 v22) (by decide) (by decide) (by decide)
        (isDeadTail_of_up (mkEdge v22 v23) (mkEdge v12 v21) (mkEdge v13 v31)
          (by decide) (by decide)
          (isDeadTail_of_up_downs (mkEdge v11 v12) (mkEdge v13 v31) (mkEdge v22 v23)
            (by decide) (by decide) (by decide) (by decide))
          (isDeadTail_of_up_downs (mkEdge v11 v13) (mkEdge v12 v21) (mkEdge v22 v23)
            (by decide) (by decide) (by decide) (by decide)))
        hσ h0 hl0
      obtain ⟨rfl, rfl⟩ := u3A2_crit_cases hσ h1 hl1
      exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact pathEta2Sigma2_isFaceToCritPath
    · exact pathEta2Sigma3_isFaceToCritPath

end

/-! ### 6. Section 1 refutation and Section 2 path and permutation uniqueness -/

public section

/-- There is no `mStar`-gradient path from any face of `eta3` to `sigma4`. -/
theorem not_exists_faceToCritPath_eta3_sigma4 :
    ¬ ∃ γ, mStar.IsFaceToCritPath eta3 sigma4 γ := by
  rintro ⟨γ, hγ⟩
  rcases (isFaceToCritPath_eta3_iff isCritical_sigma4).mp hγ with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- There exists an `mStar`-gradient path from a face of `eta3` to `sigma1`. -/
theorem exists_faceToCritPath_eta3_sigma1 :
    ∃ γ, mStar.IsFaceToCritPath eta3 sigma1 γ :=
  ⟨pathEta3Sigma1, pathEta3Sigma1_isFaceToCritPath⟩

/-- Refutation of the motivating premise behind Conjecture 5.1 of `[mms]`: `eta3` is a critical
`2`-simplex of `mStar` admitting a path to `sigma1` but none to `sigma4`. -/
theorem not_mms_conjecture51_premise :
    ¬ ∀ η : Finset K7.edgeSet, mStar.IsCritical η → η.card = 3 →
      ((∃ γ, mStar.IsFaceToCritPath η sigma1 γ) ↔
        (∃ γ, mStar.IsFaceToCritPath η sigma4 γ)) := by
  intro h
  have hiff := h eta3 isCritical_eta3 (by decide)
  exact not_exists_faceToCritPath_eta3_sigma4 (hiff.mp exists_faceToCritPath_eta3_sigma1)

/-- Section 2 `(i)`: `pathEta1Sigma4` is the unique `mStar`-path from a face of `eta1` to
`sigma4`. -/
theorem unique_faceToCritPath_eta1_sigma4 :
    ∀ γ, mStar.IsFaceToCritPath eta1 sigma4 γ → γ = pathEta1Sigma4 := by
  intro γ hγ
  rcases (isFaceToCritPath_eta1_iff isCritical_sigma4).mp hγ with ⟨_, rfl⟩ | ⟨h, _⟩
  · rfl
  · exact absurd h (by decide)

/-- Section 2 `(ii)`: `pathEta2Sigma3` is the unique `mStar`-path from a face of `eta2` to
`sigma3`. -/
theorem unique_faceToCritPath_eta2_sigma3 :
    ∀ γ, mStar.IsFaceToCritPath eta2 sigma3 γ → γ = pathEta2Sigma3 := by
  intro γ hγ
  rcases (isFaceToCritPath_eta2_iff isCritical_sigma3).mp hγ with ⟨h, _⟩ | ⟨_, rfl⟩
  · exact absurd h (by decide)
  · rfl

/-- Section 2 `(iii)`: `pathEta3Sigma1` is the unique `mStar`-path from a face of `eta3` to
`sigma1`. -/
theorem unique_faceToCritPath_eta3_sigma1 :
    ∀ γ, mStar.IsFaceToCritPath eta3 sigma1 γ → γ = pathEta3Sigma1 := by
  intro γ hγ
  rcases (isFaceToCritPath_eta3_iff isCritical_sigma1).mp hγ with
    ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end

@[expose] public section

/-- Three critical `2`-simplices `(eta1, eta2, eta3)` cancelled simultaneously in `mOdot`. -/
def cancelEta3 : Fin 3 → Finset K7.edgeSet := ![eta1, eta2, eta3]

/-- Three critical `1`-simplices `(sigma4, sigma3, sigma1)` cancelled simultaneously in `mOdot`. -/
def cancelSigma3 : Fin 3 → Finset K7.edgeSet := ![sigma4, sigma3, sigma1]

/-- Three unique gradient paths cancelled simultaneously in `mOdot`. -/
def cancelGamma3 : Fin 3 → List (Finset K7.edgeSet) :=
  ![pathEta1Sigma4, pathEta2Sigma3, pathEta3Sigma1]

/-- Two critical `2`-simplices `(eta1, eta2)` cancelled simultaneously in `mDoubleStar`. -/
def cancelEta2 : Fin 2 → Finset K7.edgeSet := ![eta1, eta2]

/-- Two critical `1`-simplices `(sigma4, sigma3)` cancelled simultaneously in `mDoubleStar`. -/
def cancelSigma2 : Fin 2 → Finset K7.edgeSet := ![sigma4, sigma3]

/-- Two unique gradient paths cancelled simultaneously in `mDoubleStar`. -/
def cancelGamma2 : Fin 2 → List (Finset K7.edgeSet) := ![pathEta1Sigma4, pathEta2Sigma3]

end

public section

/-- Definitional equation for `cancelEta3`. -/
theorem cancelEta3_def : cancelEta3 = ![eta1, eta2, eta3] := rfl

/-- Applied evaluation equation for `cancelEta3`. -/
@[simp] theorem cancelEta3_apply (i : Fin 3) : cancelEta3 i = ![eta1, eta2, eta3] i := rfl

/-- Definitional equation for `cancelSigma3`. -/
theorem cancelSigma3_def : cancelSigma3 = ![sigma4, sigma3, sigma1] := rfl

/-- Applied evaluation equation for `cancelSigma3`. -/
@[simp] theorem cancelSigma3_apply (i : Fin 3) : cancelSigma3 i = ![sigma4, sigma3, sigma1] i := rfl

/-- Definitional equation for `cancelGamma3`. -/
theorem cancelGamma3_def :
    cancelGamma3 = ![pathEta1Sigma4, pathEta2Sigma3, pathEta3Sigma1] := rfl

/-- Applied evaluation equation for `cancelGamma3`. -/
@[simp] theorem cancelGamma3_apply (i : Fin 3) :
    cancelGamma3 i = ![pathEta1Sigma4, pathEta2Sigma3, pathEta3Sigma1] i := rfl

/-- Definitional equation for `cancelEta2`. -/
theorem cancelEta2_def : cancelEta2 = ![eta1, eta2] := rfl

/-- Applied evaluation equation for `cancelEta2`. -/
@[simp] theorem cancelEta2_apply (i : Fin 2) : cancelEta2 i = ![eta1, eta2] i := rfl

/-- Definitional equation for `cancelSigma2`. -/
theorem cancelSigma2_def : cancelSigma2 = ![sigma4, sigma3] := rfl

/-- Applied evaluation equation for `cancelSigma2`. -/
@[simp] theorem cancelSigma2_apply (i : Fin 2) : cancelSigma2 i = ![sigma4, sigma3] i := rfl

/-- Definitional equation for `cancelGamma2`. -/
theorem cancelGamma2_def : cancelGamma2 = ![pathEta1Sigma4, pathEta2Sigma3] := rfl

/-- Applied evaluation equation for `cancelGamma2`. -/
@[simp] theorem cancelGamma2_apply (i : Fin 2) :
    cancelGamma2 i = ![pathEta1Sigma4, pathEta2Sigma3] i := rfl

private lemma cancelSigma3_isCritical (j : Fin 3) : mStar.IsCritical (cancelSigma3 j) := by
  fin_cases j
  · exact isCritical_sigma4
  · exact isCritical_sigma3
  · exact isCritical_sigma1

private lemma cancelSigma2_isCritical (j : Fin 2) : mStar.IsCritical (cancelSigma2 j) := by
  fin_cases j
  · exact isCritical_sigma4
  · exact isCritical_sigma3

/-- Hersh's unique-bijection criterion for simultaneous three-pair cancellation `(k = 3)`. -/
theorem hersh_unique_perm_three (π : Equiv.Perm (Fin 3))
    (h : ∀ i, ∃ δ, mStar.IsFaceToCritPath (cancelEta3 i) (cancelSigma3 (π i)) δ) : π = 1 := by
  have h1 : π 1 = 1 := by
    obtain ⟨δ, hδ⟩ := h 1
    have hcls := (isFaceToCritPath_eta2_iff (cancelSigma3_isCritical (π 1))).mp hδ
    generalize hpi : π 1 = x at hcls ⊢
    fin_cases x
    · simp only [cancelSigma3] at hcls
      rcases hcls with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact absurd heq (by decide)
    · rfl
    · simp only [cancelSigma3] at hcls
      rcases hcls with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact absurd heq (by decide)
  have h2 : π 2 = 2 := by
    obtain ⟨δ, hδ⟩ := h 2
    have hcls := (isFaceToCritPath_eta3_iff (cancelSigma3_isCritical (π 2))).mp hδ
    generalize hpi : π 2 = x at hcls ⊢
    fin_cases x
    · simp only [cancelSigma3] at hcls
      rcases hcls with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact absurd heq (by decide)
    · exact absurd (π.injective (hpi.trans h1.symm)) (by decide)
    · rfl
  have h0 : π 0 = 0 := by
    generalize hpi : π 0 = x
    fin_cases x
    · rfl
    · exact absurd (π.injective (hpi.trans h1.symm)) (by decide)
    · exact absurd (π.injective (hpi.trans h2.symm)) (by decide)
  ext i; fin_cases i
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val h2

/-- Hersh's unique-bijection criterion for simultaneous two-pair cancellation `(k = 2)`. -/
theorem hersh_unique_perm_two (π : Equiv.Perm (Fin 2))
    (h : ∀ i, ∃ δ, mStar.IsFaceToCritPath (cancelEta2 i) (cancelSigma2 (π i)) δ) : π = 1 := by
  have h1 : π 1 = 1 := by
    obtain ⟨δ, hδ⟩ := h 1
    have hcls := (isFaceToCritPath_eta2_iff (cancelSigma2_isCritical (π 1))).mp hδ
    generalize hpi : π 1 = x at hcls ⊢
    fin_cases x
    · simp only [cancelSigma2] at hcls
      rcases hcls with ⟨heq, _⟩ | ⟨heq, _⟩ <;> exact absurd heq (by decide)
    · rfl
  have h0 : π 0 = 0 := by
    generalize hpi : π 0 = x
    fin_cases x
    · rfl
    · exact absurd (π.injective (hpi.trans h1.symm)) (by decide)
  ext i; fin_cases i
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1

end

end Papers.arxiv_2505_01477
