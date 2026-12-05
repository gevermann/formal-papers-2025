/-
Copyright (c) 2025 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bratus, Tatiana Yakushkina,
   Vladimir Posvyanski, "Flow-Based Modelling of Population Dynamics with Consecutive Continuous
   Mutations", arXiv:2512.08660 (v1), https://arxiv.org/abs/2512.08660. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08660.ClosedFormRational
public import Papers.arxiv_2512_08660.ClosedFormExponential

/-!
# Closed-Form Characteristic Integrals for Rational and Exponential Cases

Umbrella module re-exporting explicit closed-form characteristic solutions `Z(x, t)` and `μ(x, t)`
and PDE verifications for the first-order transport equation `∂ₜ u + v(t) ∂ₓ u = r(x) q` from
Bratus, Yakushkina, and Posvyanski (`arXiv:2512.08660v1`, Section 3):

- `Papers.arxiv_2512_08660.ClosedFormRational`: monotone (`r(x) = δ x / (1 + x)`) and
  non-monotone (`r(x) = δ₁ x / (1 + δ₂ x²)`) rational growth under constant mutation velocity
  `v(t) = v₀` (Subsection 3.1).
- `Papers.arxiv_2512_08660.ClosedFormExponential`: monotone rational growth under exponentially
  decaying (`v(t) = v₀ exp(-α t)`) and growing (`v(t) = v₀ exp(α t)`) mutation rates, including
  removable-singularity limits along `1 + x = (v₀ / α) exp(α t)` (Subsection 3.2).
-/
