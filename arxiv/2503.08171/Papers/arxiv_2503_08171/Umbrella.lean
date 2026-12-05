module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08171.AsymptoticAnsatz
public import Papers.arxiv_2503_08171.CharEq
public import Papers.arxiv_2503_08171.DelayRecurrence
public import Papers.arxiv_2503_08171.ErrataAndWitnesses
public import Papers.arxiv_2503_08171.FlooredTrapAsymptotics
public import Papers.arxiv_2503_08171.FlooredTrapBounds
public import Papers.arxiv_2503_08171.Model
public import Papers.arxiv_2503_08171.MovingTrapBounds
public import Papers.arxiv_2503_08171.Recurrence
public import Papers.arxiv_2503_08171.SubcriticalRegime
public import Papers.arxiv_2503_08171.SupercriticalRegime

/-!
# Sisyphus Random Walks in the Presence of Moving Traps (`arXiv:2503.08171v1`)

Complete Lean 4 formalization of Shahar Hod, *"Sisyphus random walks in the presence of moving
traps"* (`arXiv:2503.08171v1`, *Annals of Physics* 434, 168613 (2021)), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

* `Papers.arxiv_2503_08171.Model`: Markov chain path law, absorbed Ionescu–Tulcea process on
  `Option ℕ`, population distribution `popAt`, and survival probability `survivalProb`.
* `Papers.arxiv_2503_08171.Recurrence`: exact moving-trap absorption recurrence across all four
  regimes and static-trap Perron–Frobenius exponential decay.
* `Papers.arxiv_2503_08171.CharEq`: characteristic equation analysis, critical logarithmic trap
  trajectory `x_T(t) = (1 / log (1 / q)) * log t + b`, and sharp root asymptotics.
* `Papers.arxiv_2503_08171.DelayRecurrence`: piecewise-linear interpolation and existence of
  positive, antitone solutions to the unfloored continuous-delay survival recurrence.
* `Papers.arxiv_2503_08171.AsymptoticAnsatz`: sharp power-law decay `t ^ (-β)` and subleading
  logarithmic correction `1 + (β ^ 2 / log (1 / q)) * log t / t + O(t⁻¹)` for the unfloored
  continuous-delay recurrence.
* `Papers.arxiv_2503_08171.MovingTrapBounds`: Markov-restart survival lower bound and canonical
  unit-step floored logarithmic trap `logFloorTrap a b`.
* `Papers.arxiv_2503_08171.SupercriticalRegime`: strictly positive limiting survival `S_inf > 0`
  in the supercritical regime `a > 1 / log (1 / q)`.
* `Papers.arxiv_2503_08171.SubcriticalRegime`: stretched-exponential decay in the subcritical
  regime `0 < a < 1 / log (1 / q)`.
* `Papers.arxiv_2503_08171.FlooredTrapBounds` and
  `Papers.arxiv_2503_08171.FlooredTrapAsymptotics`: sharp two-sided power-law bounds
  `Θ(t ^ (-hodFlooredBeta q b))`, exact decay exponent, and log-periodic oscillations for the
  discrete walk with the floored critical logarithmic trap.
* `Papers.arxiv_2503_08171.ErrataAndWitnesses`: explicit counterexamples to unconditioned
  formulas in the source and concrete parameter witnesses at `q = 1 / 2`.
-/

public section

namespace Papers.arxiv_2503_08171

end Papers.arxiv_2503_08171
