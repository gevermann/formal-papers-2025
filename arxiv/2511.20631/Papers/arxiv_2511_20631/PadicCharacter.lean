module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.LapidRallisDoublingGamma.LocalTateFactor
public import TauCeti.NumberTheory.LocalField.Padic

/-!
# Canonical $p$-Adic Additive Character for `arXiv:2511.20631`

Recalls Tate's canonical additive character $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$ from
`UnitaryDoubling.padicStdAddChar` and establishes its exact conductor $0$.

## Main declarations

* `Papers.arxiv_2511_20631.padicCanonicalAddChar`: canonical additive character on `ℚ_[p]`.
* `Papers.arxiv_2511_20631.padicCanonicalAddChar_conductor_zero`: conductor `0` property.
-/

public section

namespace Papers.arxiv_2511_20631

/-- Tate's canonical $p$-adic additive character $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$,
recalled from `UnitaryDoubling.padicStdAddChar`. -/
noncomputable abbrev padicCanonicalAddChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂ :=
  UnitaryDoubling.padicStdAddChar p

/-- `padicCanonicalAddChar p` has exact conductor `0`: it is trivial on
`UnitaryDoubling.valBall ℚ_[p] 0` and nontrivial on `UnitaryDoubling.valBall ℚ_[p] (-1)`. -/
theorem padicCanonicalAddChar_conductor_zero (p : ℕ) [Fact p.Prime] :
    (∀ z ∈ UnitaryDoubling.valBall ℚ_[p] 0, padicCanonicalAddChar p z = 1) ∧
      ∃ x₀ ∈ UnitaryDoubling.valBall ℚ_[p] (-1), padicCanonicalAddChar p x₀ ≠ 1 := by
  have h := UnitaryDoubling.addCharCond_spec (UnitaryDoubling.isSmoothAddChar_padicStdAddChar p)
  rw [UnitaryDoubling.addCharCond_padicStdAddChar p, zero_sub] at h
  exact h

end Papers.arxiv_2511_20631
