module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Jaramillo Quiceno, "A New
   $q$-Heisenberg Algebra", arXiv:2506.04248 (v1), https://arxiv.org/abs/2506.04248. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04248.DeformedAlgebras
public import Papers.arxiv_2506_04248.EnvelopingAndGeneralized
public import Papers.arxiv_2506_04248.GaddisOre
public import Papers.arxiv_2506_04248.NewQHeisenberg
public import Papers.arxiv_2506_04248.OreExtensions
public import Papers.arxiv_2506_04248.SchmudgenAlgebra
public import Papers.arxiv_2506_04248.Specializations

/-!
# Formalization of "A New $q$-Heisenberg Algebra" (`arXiv:2506.04248v1`)

This module exports the complete Lean 4 formalization of Julio Cesar Jaramillo Quiceno,
*A New $q$-Heisenberg Algebra* (`arXiv:2506.04248v1`), proved under standard Lean axioms.

## Main modules

* `Papers.arxiv_2506_04248.DeformedAlgebras`: canonical Heisenberg algebra (with isomorphism
  to `WeylAlgebra ℂ (Fin 3)`), Hilbert-space representation predicate, Wess's $q$-deformed
  Heisenberg algebra and $*$-algebra (`TauCeti.StarPolynomial`), and Wess–Schwenk's algebra
  $\mathcal{H}^{WS}$ with `TauCeti.QuantumPlane` embedding.
* `Papers.arxiv_2506_04248.SchmudgenAlgebra`: Schmüdgen's $q$-Heisenberg algebra
  $\mathcal{H}^{SCH}$, quadratic equivalence (Proposition 1.6), explicit `Module.Basis` over
  `ℤ × ℤ` (Remark 1.7), and counterexamples.
* `Papers.arxiv_2506_04248.EnvelopingAndGeneralized`: Gaddis's $(p,q)$-quantum Heisenberg
  enveloping algebra $\mathcal{H}_{p,q}$ (with $(p,q)$-integer identities and isomorphism to
  `UniversalEnvelopingAlgebra ℂ (TauCeti.heisenberg ℂ)`), generalized and $q$-generalized
  Heisenberg algebras, quantum phase space, and Aref'eva–Volovich $q$-$\hbar$ algebras.
* `Papers.arxiv_2506_04248.OreExtensions`: iterated Ore extension realizations for Wess and
  Wess–Schwenk algebras via `TauCeti.OreExtension`, with nontriviality proofs.
* `Papers.arxiv_2506_04248.GaddisOre`: iterated Ore extension realization `GaddisOreExtension`
  for Gaddis's one-parameter algebra $\mathcal{H}_{q,q}$ and non-existence obstruction for
  $p \neq q$ (Proposition 1.18).
* `Papers.arxiv_2506_04248.NewQHeisenberg`: the unified $(n, l, m, q, \Psi, \Pi, \Phi)$-deformed
  $q$-$\hbar$ Heisenberg algebra $\boldsymbol{\mathcal{H}}_q$ (with real-exponent variant),
  universal property, and extensionality.
* `Papers.arxiv_2506_04248.Specializations`: parameter specializations recovering the canonical,
  Wess, Schmüdgen, Wess–Schwenk, and Aref'eva–Volovich algebras, nontriviality witnesses (incl.
  on `lp (fun _ : ℕ => ℂ) 2`), and counterexamples for compiled-source statement discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2506_04248

open Complex

/-- Unified summary theorem: for any `q, qHalf, ℏ : ℂ` with `qHalf ^ 2 = q`, `qHalf ≠ 0`,
`q ≠ 0`, and `ℏ ≠ 0`, the new $q$-$\hbar$ Heisenberg algebra `NewQHeisenbergAlgebra` recovers
(1) the canonical Heisenberg commutation relation at $q = 1, n = l = m = 1$,
(2) Wess's $q$-deformed commutation relation at $n = -1, m = -1, l = 0$, and
(3) Wess–Schwenk's $q$-Heisenberg algebra over the quantum plane at $n = l = m = -1$
as a nontrivial quotient algebra. -/
theorem newQHeisenberg_unifies_specializations {q qHalf ℏ : ℂ}
    (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hq_ne : q ≠ 0) (hℏ : ℏ ≠ 0) :
    (NewQHeisenbergAlgebra.hx (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
        (Ψ := canonicalPsi) (piFn := 0) (Φ := 0) 0 *
      NewQHeisenbergAlgebra.hp 0 -
      NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hx 0 =
        algebraMap ℂ _ (I * ℏ)) ∧
    (qHalf • (NewQHeisenbergAlgebra.hx (q := q) (ℏ := ℏ) (n := -1) (l := 0) (m := -1)
          (Ψ := wessPsi q qHalf ℏ) (piFn := 0) (Φ := 0) 0 *
        NewQHeisenbergAlgebra.hp 0) -
      qHalf⁻¹ • (NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hx 0) =
        (I * ℏ) • NewQHeisenbergAlgebra.hy 0) ∧
    Nontrivial
      (NewQHeisenbergAlgebra q ℏ (-1) (-1) (-1) (wessSchwenkPsi q ℏ) 0 (wessSchwenkPhi q ℏ)) := by
  refine ⟨?_, wess_spec_xp hq hq0 hℏ 0 (-1) 0 0, nontrivial_newQHeisenberg_wessSchwenk hq_ne hℏ⟩
  simpa using classic_heisenberg_spec_xp ℏ 0 0 0

end Papers.arxiv_2506_04248
