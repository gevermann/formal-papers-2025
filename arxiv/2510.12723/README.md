# Transition Matrices between Plethystic Bases of Polysymmetric Functions via Bijective Methods

Lean 4 formalization of `arXiv:2510.12723` by Aditya Khanna inside
`namespace Papers.arxiv_2510_12723`.

## Formalization Notes

This file documents statement discrepancies and minor typographical slips observed in the source
manuscript `psymTM_draft7.tex` during Lean 4 formalization, together
with the compiled Lean witness theorems and repaired statements inside
`namespace Papers.arxiv_2510_12723` under standard Lean axioms.

---

### 1. Degree `d = 0` Boundary Index in Proposition 3.4 (`prop:P-H,P-E`)

- **Source location**: `psymTM_draft7.tex:585`–`591` (Section 3.3, Proposition `prop:P-H,P-E`).
- **Printed statement**: Quantifies over `d ≥ 0` for both expansions
  1. `P_d = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ) - 1} L(δ) H_δ`,
  2. `P_d = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} L(δ) E_δ`.
- **Statement discrepancy**: By convention (`psymTM_draft7.tex:360`), `P_0 = 1` (formalized as
  `PGen_zero`). However, at `d = 0` the unique square-free polycomposition is the empty
  polycomposition `∅ ∈ PCom_sqf(0)`, which has last-block size `L(∅) = 0` (`psymTM_draft7.tex:244`,
  `PolyComp.lastSize_empty`). Consequently, both right-hand sums evaluate to `0` at `d = 0`,
  contradicting `P_0 = 1` over any nontrivial commutative ring. The bijective proof in Section 3.3
  uses marked rectangular bar tableaux `rbt*[d]`, which require at least one cell (`0 < d`).
- **Compiled counterexample witnesses** (`Papers/arxiv-2510.12723/HEPMarked.lean`):
  - `sum_squarefree_lastSize_HGen_zero` and `PGen_zero_ne_sum_squarefree_HGen`
  - `sum_squarefree_lastSize_EGen_zero` and `PGen_zero_ne_sum_squarefree_EGen`
- **Repaired positive-degree theorems** (`0 < d`):
  - Part (1): `PGen_eq_sum_squarefree_lastSize_HGen` and block version
    `evalBlock_PGen_eq_sum_squarefree_lastSize_HGen` (`Papers/arxiv-2510.12723/HEPMarkedH.lean`)
  - Part (2): `PGen_eq_sum_squarefree_lastSize_EGen` and block version
    `evalBlock_PGen_eq_sum_squarefree_lastSize_EGen` (`Papers/arxiv-2510.12723/HEPMarked.lean`)

---

### 2. Degree `d = 0` Boundary Index in Proposition 5.4 (`prop:PinE+`)

- **Source location**: `psymTM_draft7.tex:1529`–`1531` (Section 5.3, Proposition `prop:PinE+`).
- **Printed statement**: Quantifies over `d ≥ 0` for
  `P_d = ∑_{δ ∈ PCom*_dya(d)} (-1)^{ℓ(δ) - 1} L(δ) E^+_δ`.
- **Statement discrepancy**: Singular dyadic polycompositions `PCom*_dya(d)` are defined as dyadic
  polycompositions with *exactly one* multiplicity (`psymTM_draft7.tex:1528`), so `PCom*_dya(0)` is
  empty (and even if `∅` were adjoined, `L(∅) = 0`). Hence the right-hand side at `d = 0` is `0`,
  whereas `P_0 = 1`. As in Proposition `prop:P-H,P-E`, the proof starts from `rbt*[d]` and requires
  `0 < d`.
- **Compiled counterexample witnesses** (`Papers/arxiv-2510.12723/PinEPlus.lean`):
  - `sum_dyadicStar_lastSize_EPlusGen_zero`
  - `PGen_zero_ne_sum_dyadicStar_EPlusGen`
- **Repaired positive-degree theorems** (`0 < d`, `Papers/arxiv-2510.12723/PinEPlus.lean`):
  - `PGen_eq_sum_dyadicStar_lastSize_EPlusGen`
  - `evalBlock_PGen_eq_sum_dyadicStar_lastSize_EPlusGen`

---

### 3. Case-Analysis Discrepancies in the Section 4.5 Map `Ψ`

- **Source location**: `psymTM_draft7.tex:1085`–`1352` (Section 4.5, bijective discussion of
  Proposition `prop:E+-HEP` (3)).
- **Status of Proposition `prop:E+-HEP` (3)**: The algebraic identity
  `E^+_d = ∑_{δ ∈ PCom_P(d)} (-1)^{ℓ(δ|^2)} P_δ / z_δ` holds unconditionally for all `d ≥ 0` and is
  proved in `EPlusGen_eq_sum_typeP_PGen` (and `evalBlock_EPlusGen_eq_sum_typeP_PGen`) in
  `Papers/arxiv-2510.12723/EPlusRecursions.lean` by combining the bijective Cauchy-type split
  `EPlusGen_eq_sum_HGen_mul_adams_EGen` (Proposition `prop:E+HE` (2), proved via `wbtPairSplit`)
  with the bijectively proved `P`-expansions of `H` (`HInP.lean`) and `E` (`EInP.lean`).
- **Discrepancies in the printed piecewise map `Ψ`**: Formalizing the literal case tree of `Ψ` on
  the state space `𝒮[d]` (`Sec45Config` and `psiSec45Step` in
  `Papers/arxiv-2510.12723/EPlusBijectionsErratum.lean`) exhibits two concrete obstacles:
  1. **Non-exhaustive case partition (`psymTM_draft7.tex:1105`, `1194`, `1304`)**: When layer 2 has
     pairwise distinct bars (`¬(1)`), case `(2)(a)` assumes no bar in layer 1 has a match anywhere
     in `(T, U)`, case `(2)(b)` assumes layer 1 has a bar repeated in layer 1 *and* absent from
     layer 2, and case `(2)(c)` assumes *every* bar in layer 1 also appears in layer 2. Whenever
     layer 1 has a repeated bar that *also* appears in layer 2 while another bar in layer 1 does
     not appear in layer 2 (e.g., `d = 13`, `α = (2, 2, 5)`, `β = (2)`, `T = (2*, 2*, 5*)`,
     `U = (2*)`), none of `(1)`, `(2)(a)`, `(2)(b)`, or `(2)(c)` applies.
  2. **Non-involutivity / non-injectivity between `(2)(b)(i)(B)` and `(2)(c)`
     (`psymTM_draft7.tex:1259`–`1260` vs `psymTM_draft7.tex:1307`–`1352`)**: In `(2)(b)(i)(A)`
     (`psymTM_draft7.tex:1218`), `s_{B'}` is cyclically shifted to `ŝ` before prepending to `σ` so
     its minimum entry sits in the marked column of `B'`, whereas in `(2)(b)(i)(B)`
     (`psymTM_draft7.tex:1260`), `σ' = s_{B'} σ` is prepended *without* that cyclic shift when
     `T_i ≠ T_j`, losing the marked column of `T_j` (when `T_j` is a single bar) and causing two
     distinct `(2)(b)(i)(B)` configurations at `d = 4` to map to the same `(2)(c)(i)` image.
- **Compiled counterexample witnesses** (`Papers/arxiv-2510.12723/EPlusBijectionsErratum.lean`):
  - `psiSec45_incomplete_at_13`: explicit configuration `sec45Ex13 : Sec45Config 13` with
    `psiSec45Step sec45Ex13 = none`.
  - `psiSec45_not_involutive_at_4` and `psiSec45_not_injective_at_4`: explicit configurations
    `sec45Ex4X ≠ sec45Ex4Y` and `sec45Ex4Z` in `Sec45Config 4` with
    `psiSec45Step sec45Ex4X = some sec45Ex4Z`, `psiSec45Step sec45Ex4Z = some sec45Ex4Y`, and
    `psiSec45Step sec45Ex4Y = some sec45Ex4Z`.

---

### 4. Minor Typographical Notes in Section 7 Displays

The general enumeration formulas and OEIS identities in Section 7 hold as stated and are proved in
`Papers/arxiv-2510.12723/OEISEnumeration.lean` and `Papers/arxiv-2510.12723/OEISSeries.lean`; the
following minor prose/example slips in `psymTM_draft7.tex` do not affect any theorem statements:

- `psymTM_draft7.tex:3150`: The worked `n = 4` example writes `+ 2^1 = 14` for the partition `(4)`
  (which has `ℓ((4)) = 1` and `dis((4)) = 1`, so `2^{1-1} = 1`; the displayed total `8 + 2 + 2 + 1 + 1 = 14`
  uses the intended term `2^{1-1} = 1`, matching `card_polyComp_eq_sum_partition`).
- `psymTM_draft7.tex:3162`: The inline sample list `1, 3, 4, 8, ...` for `T_E(d)` omits the `d = 1`
  value `1` (`T_E(0) = 1, T_E(1) = 1, T_E(2) = 3, ...`; the general identity `T_E(d) = a(d + 2)` is
  proved for all `d ≥ 0` in `card_polyType_isTypeE_eq_copiesOfTwo`).
- `psymTM_draft7.tex:3174`: Writes `T_P(d)` as a typographical slip for `T^H(d)` when listing the
  initial binary-partition values `1, 1, 2, 2, 4, 4, ...` (`card_polyType_isDyadicPrime_eq_binaryPartition`).
- `psymTM_draft7.tex:3181`: Writes `m_k(λ)` in the subscript of the display for `m_{2^k}(λ)` as
  defined in the immediately preceding sentence `psymTM_draft7.tex:3179` (`card_polyType_isDyadic_eq_sum_binary`).

## Source & Attribution

- **Title**: *Transition Matrices between Plethystic Bases of Polysymmetric Functions via Bijective Methods*
- **Author(s)**: Aditya Khanna
- **Copyright**: Copyright © 2025 Aditya Khanna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12723 (`arXiv:2510.12723`); arXiv math.CO (2025). Local source snapshot: `psymTM_draft7.tex` and `SOURCE_LICENSE.txt`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` (`## Formalization Notes`) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Polysymmetric functions `PSym R` (introduced by Asvin G and Andrew Snowden as the graded dual of the
algebra of polynomial functors) live inside the formal power series ring
`MvPowerSeries (ℕ+ × ℕ+) R` in doubly-indexed variables `x_{i,j}`, where `x_{i,j}` has weighted
degree `i` (`rowWeight`) and elements of `PSym R` are bounded-degree series invariant under
independent permutations of column indices within each row `i`.

Over a `ℚ`-algebra `R`, each graded piece `PSymDeg R n` is free with bases indexed by *types*
`PolyType n` (sorted *polycompositions* `PolyComp n` of blocks `d^m`): the plethystic bases `H_τ`
(`basisH`), `E_τ` (`basisE`), `E^+_τ` (`basisEPlus`), and `P_τ` (`basisP`), built multiplicatively
from the generating series `H_d` (`HGen`), `E_d` (`EGen`), `E^+_d` (`EPlusGen`), and `P_d` (`PGen`)
via the plethystic scaling endomorphisms `(-)^{⊗ m}` (`adamsHom`).

This formalization establishes:

1. **Graded algebra and plethystic bases (Section 2)**: `PSym R`, `PSymDeg R n`, row embeddings from
   `SymmetricFunctions`, the algebraic generators `H_d`, `E_d`, `E^+_d`, `P_d`, the polynomial-ring
   isomorphism `PSym ℚ ≃ₐ[ℚ] MvPolynomial ℕ+ ℚ` (`algEquivMvPolynomialP`), the involution `ω`
   (`omegaPSym`), and the `R`-module bases `basisP`, `basisH`, `basisE`, and `basisEPlus`, together
   with bar tableaux (`WBT`, `SBT`, `RBT`, `MarkedWBT`, `MarkedSBT`, `MarkedRBT`) and canonical
   permutation cycle decompositions (`K_α`).
2. **Degree-`d` generator expansions via bijective and sign-reversing involutions (Sections 3–5)**:
   all twelve pairwise expansions of `H_d`, `E_d`, `P_d`, and `E^+_d` in terms of square-free,
   `P`/`E`/`H`-type, and dyadic/dyadic-prime/singular-dyadic polycompositions, alongside the
   Newton-type recursions (`HEPRecursions`, `EPlusRecursions`).
3. **Full `Typ(n) × Typ(n)` transition matrices via polybrick tabloids (Section 6)**: simple
   (`SimplePolybrick`), ordered simple (`OrderedSimplePolybrick`), double (`DoublePolybrick`,
   `IsEDouble`, `IsHDouble`), ordered double (`OrderedDoublePolybrick`), and dyadic
   (`DyadicPolybrick`, `IsDistinct`, `IsSingular`) polybrick tabloids, and all twelve transition
   matrix formulas (`basisG.repr (basisF R n σ) τ`) between `{H, E, P, E^+}`.
4. **OEIS enumerations and generating series (Section 7)**: enumerative bijections and formal power
   series identities for `A006951`, `A024786`, `A025065`, `A002513`, `A018819`, `A092119`, and
   `A350825`.

Boundary-index (`d = 0`) and Section 4.5 case-partition discrepancies in `psymTM_draft7.tex` are
documented with compiled counterexample witnesses and repaired theorems in `README.md` (`## Formalization Notes`).

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv-2510.12723.lean` | All | Umbrella module re-exporting all 26 submodules |
| `Combinatorics.lean` | §2.1 | `PolyBlock`, `PolyComp`, `PolyType`, `psort`, `adams`, `IsSquarefree`, `IsTypeP`, `IsTypeE`, `IsTypeH`, `IsDyadic`, `IsDyadicPrime`, `IsDyadicStar`, `polyCompProdZ`, `zTensor` |
| `PSymAlgebra.lean` | §2.1 | `PSym`, `PSymDeg`, `HGen`, `EPlusGen`, `EGen`, `PGen`, `adamsHom`, `evalBlock`, `evalComp`, `evalType`, `rowEmbed`, `evalBlock_PGen_eq_sum_divisors` |
| `PSymBasis.lean` | §2.1 | `basisP`, `algEquivMvPolynomialP`, `omegaPSym`, `omegaPSym_PGen`, `omegaPSym_evalType_P` |
| `BarTableaux.lean` | §2.2–2.3 | `Bar`, `WBT`, `SBT`, `RBT`, `MarkedWBT`, `MarkedSBT`, `MarkedRBT`, `SigmaMarkedPSBT`, Lemmas 2.5 (`lem:btinterps`) and 2.8 (`lem:markedinterps`) |
| `BarListOps.lean` | §2.2, §4 | Sorted bar insertion/deletion primitives (`insertSortedWeak`, `firstAdjPair`, `erasePairOnce`) for bar-tableau involutions |
| `PermCycles.lean` | §2.4 | Choice sequences (`choiceActEquiv`), canonical cycle lists (`CanonCycleList`, `KAlpha`), `card_KAlpha_mul_compProdZ`, cyclic shifts and splitting |
| `HEPStackSlash.lean` | §3.1–3.2 | Polytableaux (`CompWBT`, `CompSBT`), stack-or-slash involutions `weakStackOrSlash` and `strictStackOrSlash`, Proposition 3.2 (`prop:H-E,E-H`) |
| `HEPMarked.lean` | §3.3, §3.6 | Marked SBT involution `markedCompSbtInv`, Proposition 3.4(2) (`PGen_eq_sum_squarefree_lastSize_EGen`), `d = 0` witnesses, Proposition 3.7 (`prop:omegaHE`) |
| `HEPMarkedH.lean` | §3.3 | Marked WBT involution `markedPwbtInv`, Proposition 3.4(1) (`PGen_eq_sum_squarefree_lastSize_HGen`) |
| `HInP.lean` | §3.4 | Cycle-grouped RBT bijection `phiEquiv`, Proposition 3.5 (`prop:H-P`: `HGen_eq_sum_PGen`, `HGen_eq_sum_partition_PGen`) |
| `EInPState.lean` | §3.5 | Canonical cycle-tableau state space `EpState`, `epStateEquiv`, cycle split/merge primitives |
| `EInP.lean` | §3.5 | Sign-reversing involution `epInv`, fixed-point equivalence `epInvFixedEquiv`, Proposition 3.6 (`prop:E-P`: `EGen_eq_sum_squarefree_PGen`, `EGen_eq_sum_partition_PGen`) |
| `HEPRecursions.lean` | §3.6 | Proposition 3.8 (`prop:HEPrec`: `sum_HGen_mul_EGen`, `nsmul_HGen_eq_sum_HGen_mul_PGen`, `nsmul_EGen_eq_neg_sum_EGen_mul_PGen`) |
| `EPlusRecursions.lean` | §4.1–4.2 | Pair-splitting bijection `wbtPairSplit`, Proposition 4.1 (`prop:E+HE`), Proposition 4.2 (`prop:E+-HEP`: `EPlusGen_eq_sum_typeE_EGen`, `EPlusGen_eq_sum_typeH_HGen`, `EPlusGen_eq_sum_typeP_PGen`) |
| `EPlusBijections.lean` | §4.3–4.4 | Sign-reversing involutions `typeEPSBTInv` (`EPlusGen_eq_sum_typeE_EGen_involution`) and `typeHPWBTInv` (`EPlusGen_eq_sum_typeH_HGen_involution`) |
| `EPlusBijectionsErratum.lean` | §4.5 | Literal formalization `psiSec45Step` on `Sec45Config` and compiled counterexample witnesses `psiSec45_incomplete_at_13`, `psiSec45_not_involutive_at_4`, `psiSec45_not_injective_at_4` |
| `HEInEPlusLayers.lean` | §5.1–5.2 | Dyadic layer decomposition `DyadicCompSBTs`, binary-carry bijection `wbtToDyadicPrimeEquiv`, Proposition 5.3 (`prop:HinE+`: `HGen_eq_sum_dyadicPrime_EPlusGen`) |
| `HEInEPlus.lean` | §5.1 | Dyadic sign-reversing involution `dyadicPsbtInv`, Proposition 5.2 (`prop:EinE+`: `EGen_eq_sum_dyadic_EPlusGen`) |
| `PinEPlus.lean` | §5.3 | Singular dyadic expansion Proposition 5.4 (`prop:PinE+`: `PGen_eq_sum_dyadicStar_lastSize_EPlusGen`) and `d = 0` boundary witness `PGen_zero_ne_sum_dyadicStar_EPlusGen` |
| `PlethysticBases.lean` | §2.1, §6 | Plethystic bases `basisH`, `basisE`, `basisEPlus` of `PSymDeg R n` over `[Algebra ℚ R]` and row-product expansion combinators (`evalType_prod_sum_adams`, `evalType_prod_sum_evalType`) |
| `BrickTabloids.lean` | §6.1–6.4 | Polybrick tabloid structures and `Fintype` equivalences: `SimplePolybrick`, `OrderedSimplePolybrick`, `DoublePolybrick`, `OrderedDoublePolybrick`, `DyadicPolybrick` |
| `PolybrickSimple.lean` | §6.2 | Theorems 6.2 (`thm:HE`), 6.3 (`thm:P-HE`), and 6.4 (`thm:H-P,E-P`): transition matrices among `H`, `E`, and `P` |
| `PolybrickDouble.lean` | §6.3 | Theorems 6.6 (`thm:E+inE`), 6.7 (`E^+` in `H`), and 6.8 (`thm:E+inP`): expansions of `E^+_σ` in `E`, `H`, and `P` |
| `PolybrickDyadic.lean` | §6.4 | Theorems 6.9 (`thm:EinE+`), 6.10 (`H` in `E^+`), and 6.11 (`P` in `E^+`): expansions of `E_σ`, `H_σ`, and `P_σ` in `E^+` |
| `OEISEnumeration.lean` | §7.1–7.5 | Enumerations `card_polyComp_eq_sum_partition` (`A006951`), `card_polyType_isTypeE_eq_copiesOfTwo` (`A024786`), `card_polyType_isTypeH_eq_palindromic` (`A025065`), `card_polyType_isTypeP_eq_cubicPartition` (`A002513`), `card_polyType_isDyadicPrime_eq_binaryPartition` (`A018819`) |
| `OEISSeries.lean` | §7.6–7.7 | Generating series `dyadicTypeSeries_eq_tprod` (`A092119`), `dyadicStarCount` recurrences (`dyadicStarCount_odd`, `dyadicStarCount_two_mul`), Euler product `tprod_oneAddXPow_dyadicStarCount_eq_inv`, and divisor recurrence (`A350825`) |

## Paper-to-Lean Theorem Correspondence

### Sections 2–5: Algebraic Setup and Generator Expansions

- **Lemma 2.5 (`lem:btinterps`)**: `HGen_eq_sum_wbt`, `EGen_eq_sum_sbt`, `EPlusGen_eq_sum_wbt_sgn` (`BarTableaux.lean`)
- **Lemma 2.8 (`lem:markedinterps`)**: `PGen_eq_sum_markedRBT`, `nsmul_HGen_eq_sum_markedWBT`, `nsmul_EGen_eq_sum_markedSBT` (`BarTableaux.lean`)
- **Proposition 3.2 (`prop:H-E,E-H`)**: `HGen_eq_sum_squarefree_EGen`, `EGen_eq_sum_squarefree_HGen` (`HEPStackSlash.lean`)
- **Proposition 3.4 (`prop:P-H,P-E`, `0 < d`; see `README.md` (`## Formalization Notes`))**: `PGen_eq_sum_squarefree_lastSize_HGen` (`HEPMarkedH.lean`), `PGen_eq_sum_squarefree_lastSize_EGen` (`HEPMarked.lean`)
- **Proposition 3.5 (`prop:H-P`)**: `factorial_smul_HGen_eq_sum_PGen`, `HGen_eq_sum_PGen`, `HGen_eq_sum_partition_PGen` (`HInP.lean`)
- **Proposition 3.6 (`prop:E-P`)**: `EGen_factorial_eq_sum_squarefree_PGen`, `EGen_eq_sum_squarefree_PGen`, `EGen_eq_sum_partition_PGen` (`EInP.lean`)
- **Proposition 3.7 (`prop:omegaHE`)**: `omegaPSym_HGen`, `omegaPSym_EGen`, `omegaPSym_evalType_HGen`, `omegaPSym_evalType_EGen` (`HEPMarked.lean`)
- **Proposition 3.8 (`prop:HEPrec`)**: `sum_HGen_mul_EGen`, `nsmul_HGen_eq_sum_HGen_mul_PGen`, `nsmul_EGen_eq_neg_sum_EGen_mul_PGen` (`HEPRecursions.lean`)
- **Proposition 4.1 (`prop:E+HE`)**: `HGen_eq_sum_EPlusGen_mul_adams_HGen`, `EPlusGen_eq_sum_HGen_mul_adams_EGen` (`EPlusRecursions.lean`)
- **Proposition 4.2 (`prop:E+-HEP`)**:
  - Part (1): `EPlusGen_eq_sum_typeE_EGen` (`EPlusRecursions.lean`) and direct involution proof `EPlusGen_eq_sum_typeE_EGen_involution` (`EPlusBijections.lean`)
  - Part (2): `EPlusGen_eq_sum_typeH_HGen` (`EPlusRecursions.lean`) and direct involution proof `EPlusGen_eq_sum_typeH_HGen_involution` (`EPlusBijections.lean`)
  - Part (3): `EPlusGen_eq_sum_typeP_PGen` (`EPlusRecursions.lean`; see `README.md` (`## Formalization Notes`) and `EPlusBijectionsErratum.lean` for Section 4.5 notes)
- **Proposition 5.2 (`prop:EinE+`)**: `EGen_eq_sum_dyadic_EPlusGen` (`HEInEPlus.lean`)
- **Proposition 5.3 (`prop:HinE+`)**: `HGen_eq_sum_dyadicPrime_EPlusGen` (`HEInEPlusLayers.lean`)
- **Proposition 5.4 (`prop:PinE+`, `0 < d`; see `README.md` (`## Formalization Notes`))**: `PGen_eq_sum_dyadicStar_lastSize_EPlusGen` (`PinEPlus.lean`)

### Section 6: Transition Matrices Between Plethystic Bases (`Typ(n) × Typ(n)`)

- **Theorem (`thm:HE`, §6.2)**: `evalType_HGen_eq_sum_simplePolybrick_EGen`, `basisE_repr_H`, `evalType_EGen_eq_sum_simplePolybrick_HGen`, `basisH_repr_E` (`PolybrickSimple.lean`)
- **Theorem (`thm:P-HE`, §6.2)**: `evalType_PGen_eq_sum_simplePolybrick_HGen`, `basisH_repr_P`, `evalType_PGen_eq_sum_simplePolybrick_EGen`, `basisE_repr_P` (`PolybrickSimple.lean`)
- **Theorem (`thm:H-P,E-P`, §6.2)**: `evalType_HGen_eq_sum_orderedSimplePolybrick_PGen`, `basisP_repr_H`, `evalType_EGen_eq_sum_orderedSimplePolybrick_PGen`, `basisP_repr_E` (`PolybrickSimple.lean`)
- **Theorem (`thm:E+inE`, §6.3)**: `evalType_EPlusGen_eq_sum_eDouble_EGen`, `basisE_repr_EPlus` (`PolybrickDouble.lean`)
- **Theorem (`E^+` in `H`, §6.3)**: `evalType_EPlusGen_eq_sum_hDouble_HGen`, `basisH_repr_EPlus` (`PolybrickDouble.lean`)
- **Theorem (`thm:E+inP`, §6.3)**: `evalType_EPlusGen_eq_sum_orderedDoublePolybrick_PGen`, `basisP_repr_EPlus` (`PolybrickDouble.lean`)
- **Theorem (`thm:EinE+`, §6.4)**: `evalType_EGen_eq_sum_dyadicPolybrick_EPlusGen`, `basisEPlus_repr_E` (`PolybrickDyadic.lean`)
- **Theorem (`H` in `E^+`, §6.4)**: `evalType_HGen_eq_sum_distinctDyadic_EPlusGen`, `basisEPlus_repr_H` (`PolybrickDyadic.lean`)
- **Theorem (`P` in `E^+`, §6.4)**: `evalType_PGen_eq_sum_singularDyadic_EPlusGen`, `basisEPlus_repr_P` (`PolybrickDyadic.lean`)

### Section 7: Connections to the OEIS

- **§7.1 (`A006951`)**: `card_polyComp_eq_sum_partition` (`OEISEnumeration.lean`)
- **§7.2 (`A024786`)**: `card_polyType_isTypeE_eq`, `card_polyType_isTypeE_eq_copiesOfTwo` (`OEISEnumeration.lean`)
- **§7.3 (`A025065`)**: `card_polyType_isTypeH_eq_palindromic` (`OEISEnumeration.lean`)
- **§7.4 (`A002513`)**: `card_polyType_isTypeP_eq_cubicPartition` (`OEISEnumeration.lean`)
- **§7.5 (`A018819`)**: `card_polyType_isDyadicPrime_eq_binaryPartition` (`OEISEnumeration.lean`)
- **§7.6 (`A092119`)**: `card_polyType_isDyadic_eq_sum_binary`, `dyadicTypeSeries_eq_tprod` (`OEISSeries.lean`)
- **§7.7 (`A350825`)**: `dyadicStarCount_eq_sum`, `dyadicStarCount_odd`, `dyadicStarCount_two_mul`, `tprod_oneAddXPow_dyadicStarCount_eq_inv`, `sum_divisors_card_partition_add_negOnePow_mul_dyadicStarCount` (`OEISSeries.lean`)
