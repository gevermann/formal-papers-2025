module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad Benomar, Vianney Perchet, "On
   Tradeoffs in Learning-Augmented Algorithms", arXiv:2501.12770,
   https://arxiv.org/abs/2501.12770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Shared Definitions for Tradeoffs in Learning-Augmented Algorithms

Core definitions from Section 1 of Ziyad Benomar and Vianney Perchet,
*On Tradeoffs in Learning-Augmented Algorithms* (`arXiv:2501.12770`).

## Main definitions

* `Papers.arxiv_2501_12770.minConsistency`: consistency of a learning-augmented minimization
  algorithm (`main.tex:127`).
* `Papers.arxiv_2501_12770.minRobustness`: robustness of a learning-augmented minimization
  algorithm (`main.tex:129`).
* `Papers.arxiv_2501_12770.IsBrittle`: brittleness of a minimization algorithm
  (Definition 1.1, `main.tex:133-138`).
* `Papers.arxiv_2501_12770.maxConsistency`: consistency of a learning-augmented maximization
  algorithm (`main.tex:373`).
* `Papers.arxiv_2501_12770.maxRobustness`: robustness of a learning-augmented maximization
  algorithm (`main.tex:375`).
* `Papers.arxiv_2501_12770.IsBrittleMax`: maximization analogue of brittleness used in Section 3
  (`main.tex:524-530`).
-/

public section

namespace Papers.arxiv_2501_12770

/-- Consistency of a learning-augmented minimization algorithm `alg` with respect to offline
optimum `opt` over admissible instances `P : ℝ → Prop`:
`c = sup_{x : P x} alg x x / opt x` (`main.tex:127`). -/
noncomputable def minConsistency (P : ℝ → Prop) (alg : ℝ → ℝ → ℝ) (opt : ℝ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x, P x ∧ v = alg x x / opt x}

/-- Robustness of a learning-augmented minimization algorithm `alg` with respect to offline
optimum `opt` over admissible instances `P : ℝ → Prop` and predictions `Q : ℝ → Prop`:
`r = sup_{x, y} alg x y / opt x` (`main.tex:129`). -/
noncomputable def minRobustness (P Q : ℝ → Prop) (alg : ℝ → ℝ → ℝ) (opt : ℝ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x y, P x ∧ Q y ∧ v = alg x y / opt x}

/-- Definition 1.1 (`\label{def:brittle}`, `main.tex:133-138`): a learning-augmented minimization
algorithm `alg` with robustness `r` is *brittle* if for every `ε > 0`,
`sup_{x, y : |x - y| ≤ ε * x} alg x y / opt x = r`. -/
def IsBrittle (P Q : ℝ → Prop) (alg : ℝ → ℝ → ℝ) (opt : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    sSup {v : ℝ | ∃ x y, P x ∧ Q y ∧ |x - y| ≤ ε * x ∧ v = alg x y / opt x} = r

/-- Characterization of `IsBrittle`. -/
theorem isBrittle_iff {P Q : ℝ → Prop} {alg : ℝ → ℝ → ℝ} {opt : ℝ → ℝ} {r : ℝ} :
    IsBrittle P Q alg opt r ↔
      ∀ ε : ℝ, 0 < ε →
        sSup {v : ℝ | ∃ x y, P x ∧ Q y ∧ |x - y| ≤ ε * x ∧ v = alg x y / opt x} = r :=
  Iff.rfl

/-- Consistency of a learning-augmented maximization algorithm `alg` over instances `ι` with
optimal offline value `opt : ι → ℝ`:
`c = inf_p alg p (opt p) / opt p` (`main.tex:373`). -/
noncomputable def maxConsistency {ι : Type*} (P : ι → Prop) (alg : ι → ℝ → ℝ)
    (opt : ι → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p, P p ∧ v = alg p (opt p) / opt p}

/-- Robustness of a learning-augmented maximization algorithm `alg` over instances `ι` and
admissible predictions `Q : ℝ → Prop`:
`r = inf_{p, y} alg p y / opt p` (`main.tex:375`). -/
noncomputable def maxRobustness {ι : Type*} (P : ι → Prop) (Q : ℝ → Prop) (alg : ι → ℝ → ℝ)
    (opt : ι → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p y, P p ∧ Q y ∧ v = alg p y / opt p}

/-- Maximization counterpart of Definition 1.1 used for One-Max Search
in Proposition 3.3 (`\label{prop:OM-brittle}`, `main.tex:524-530`): `alg` with robustness `r`
is brittle if for every `ε > 0`,
`inf_{p, y : |opt p - y| / opt p ≤ ε} alg p y / opt p = r`. -/
def IsBrittleMax {ι : Type*} (P : ι → Prop) (Q : ℝ → Prop) (alg : ι → ℝ → ℝ)
    (opt : ι → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    sInf {v : ℝ | ∃ p y, P p ∧ Q y ∧ |opt p - y| / opt p ≤ ε ∧ v = alg p y / opt p} = r

/-- Characterization of `IsBrittleMax`. -/
theorem isBrittleMax_iff {ι : Type*} {P : ι → Prop} {Q : ℝ → Prop} {alg : ι → ℝ → ℝ}
    {opt : ι → ℝ} {r : ℝ} :
    IsBrittleMax P Q alg opt r ↔
      ∀ ε : ℝ, 0 < ε →
        sInf {v : ℝ | ∃ p y, P p ∧ Q y ∧ |opt p - y| / opt p ≤ ε ∧ v = alg p y / opt p} = r :=
  Iff.rfl

end Papers.arxiv_2501_12770
