module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19036.NetworkBackprop.Architecture
public import Papers.arxiv_2503_19036.NetworkBackprop.BackpropOptimization

/-!
# Five-Layer Recurrent PDE Network, Backpropagation, and Quasi-Newton Optimization

Umbrella module re-exporting the recurrent neural network PDE representation, stabilization,
exact backpropagation, and quasi-Newton BFGS optimization formalization from Sections 6, 7, 8, and
9 of *Observations on Recurrent Loss in the Neural Network Model of a Partial Differential
Equation: the Advection-Diffusion Equation* (`arXiv:2503.19036`) under standard Lean axioms
across two submodules:

- `Papers.arxiv_2503_19036.NetworkBackprop.Architecture`: five-layer recurrent network
  representation (`zetaInput`, `zetaAssign`, `zetaReshape`, `zetaConv`, `zetaAdd`), exact
  equivalence with semidiscrete multistep rollouts, and AB-2 stabilization separation at pure
  advection (`\nu = 0`, `s = 2`).
- `Papers.arxiv_2503_19036.NetworkBackprop.BackpropOptimization`: recurrent loss `J(\omega)`,
  backpropagation intermediates (Tables 1 and 2), exact chain-rule Fréchet gradient theorem,
  transpose-omission analysis, and quasi-Newton BFGS optimization with `(3/4)`-backtracking line
  search.

## Source correspondence

- Sections 6, 8, and 9: `Architecture`.
- Section 7: `BackpropOptimization`.

## Formalization Notes

- **Section 6 (`arXiv:2503.19036`, line 286)**: `paperLiteralAssignMatrix_counterexample`
  (`Architecture`).
- **Section 7 (`arXiv:2503.19036`, line 345)**: missing transpose on $Z_\tau^R$ in the
  displayed gradient formula (`BackpropOptimization`).
-/

@[expose] public section
