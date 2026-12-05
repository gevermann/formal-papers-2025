# Formal Verification of the Safegcd Implementation

Lean 4 (`v4.36.0`) formalization of the mathematical theory, termination analysis, bit-level
subroutines, and separation-logic specifications presented in *Formal Verification of the Safegcd
Implementation* (`arXiv:2507.17956`).

## Source & Attribution

- **Title**: *Formal Verification of the Safegcd Implementation*
- **Author(s)**: Russell O'Connor, Andrew Poelstra
- **Copyright**: Copyright © 2025 Russell O'Connor, Andrew Poelstra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17956 (`arXiv:2507.17956v1`, July 22, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2507_17956` and are re-exported by
`Papers/arxiv_2507_17956.lean`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2507_17956/Defs.lean` | `DivstepState`, `divstep`, `divstepN`, `Trans2x2`, `stepTrans`, `transN`, `modInv`, `ctz64`, `Signed62`, and `Modinfo` |
| `Papers/arxiv_2507_17956/Safegcd.lean` | Core `divstep` invariants, Bézout identity, Fermat's little theorem inverse, low-bit locality, Section 7.1 matrix bounds, and the "close call" asymmetric two's-complement range theorem |
| `Papers/arxiv_2507_17956/Termination.lean` | Abstract convex-hull termination soundness (Section 3), unconditional termination of `divstep`, and the 744-step (`12 * 62`) bound for 256-bit inputs |
| `Papers/arxiv_2507_17956/Umul128.lean` | Bit-exact `BitVec 64` model and proof of `secp256k1_umul128` (Figures 4–6, Appendix A Figure 12) and its separation-logic heap triple |
| `Papers/arxiv_2507_17956/Divsteps62.lean` | Bit-exact `BitVec 64` model and proof of `secp256k1_modinv64_divsteps_62_var` (Section 6.1, Figure 9, Appendix B Figure 13), including all `VERIFY_CHECK`s and `det = 2^62` |
| `Papers/arxiv_2507_17956/Signed62.lean` | Canonical `Signed62` API, Figure 11 length-shrinking optimization (Section 7.1), `isZeroSigned62`, `updateDe62`, `updateFg62Var`, and `normalize62` |
| `Papers/arxiv_2507_17956/Modinv64.lean` | Top-level model and verification of `secp256k1_modinv64_var` (Section 7 Figure 10, Footnote 4, Appendix B Figure 14), framed separation-logic specs, and intended-domain witnesses |

## Upstream Libraries Reused

- **`Mathlib`**: `ZMod`, `Int.gcd_eq_gcd_ab`, `ZMod.pow_card`, `Convex`, `convexHull`,
  `convexHull_min`, `Prime`, `Int.prime_iff_natAbs_prime`, and `Finset` sums.
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.FieldTheory.Finite.Basic` (`ZMod.pow_card_sub_two_eq_inv`),
    directly reused in `fermat_modular_inverse` (Section 2, Figure 3).
  - `CslibFrontier.Computability.WordRAM.Heap` (`Cslib.WordRAM.HeapAssertion`, `pointsto`, `array`,
    `sep`, `frame`, `Modifies`, `Block`), reused for the framed separation-logic Hoare triples in
    `Umul128.lean` and `Modinv64.lean` (Sections 5 and 7, Figures 5 and 10).

## Correspondence with `arXiv:2507.17956`

| Paper Section / Figure | Formalized Lean Declaration(s) |
| --- | --- |
| Sec. 1, Figs. 1–2 (`divstep`, Bézout identity, GCD invariance) | `divstep`, `divstepN`, `divstepN_odd_f`, `divstepN_gcd`, `divstepN_natAbs_f_eq_gcd`, `bezout_identity`, `bezout_modInv` |
| Sec. 2, Fig. 3 (Fermat's little theorem modular inverse) | `fermat_little_theorem`, `fermat_modular_inverse` |
| Sec. 3 (Convex-hull termination & 256-bit iteration bound) | `convexHull_image_subset_of_vertices`, `convex_hull_termination_sound`, `divstep_terminates`, `divstep_terminates_744` |
| Sec. 4 (Transition matrix `t`, locality, `2^62` batching, `Signed62`) | `Trans2x2`, `transN`, `transN_det`, `transN_apply`, `transN_congr_mod_pow`, `transN_62_fits_int64`, `Signed62`, `evalSigned62_ofInt`, `signed62_eq_ofInt_of_canonical` |
| Sec. 5–6, Figs. 4–6 & App. A Fig. 12 (`secp256k1_umul128`) | `umul128`, `umul128Mem`, `umul128_spec_nat`, `umul128_lo_toNat`, `umul128_hi_toNat`, `umul128_full_toNat`, `umul128_spec_int`, `umul128_sep_spec`, `umul128_sep_spec_witness` |
| Sec. 6.1, Fig. 9 & App. B Fig. 13 (`secp256k1_modinv64_divsteps_62_var`) | `divsteps62Var`, `Divsteps62LoopInv`, `odd_cancel_neg_mod64`, `odd_cancel_nonneg_mod16`, `divsteps62_verify_checks`, `divsteps62Var_spec`, `divsteps62Var_spec_witness` |
| Sec. 7.1, Fig. 11 ("A close call" & length-shrinking optimization) | `transN_l1_bounds`, `transN_sum_gt_neg_pow`, `divstepN_preserves_twos_complement_range`, `shrinkCond`, `shrinkSigned62Step`, `shrinkCond_eq_zero_iff`, `shrinkSigned62Step_spec` |
| Sec. 7, Fig. 10, Footnote 4–5, Sec. 8 & App. B Fig. 14 (`secp256k1_modinv64_var`) | `isZeroSigned62`, `updateDe62`, `updateFg62Var`, `normalize62`, `modinv64Var`, `modinv64VarMem`, `modinv64Var_correct_coprime`, `modinv64Var_correct_prime`, `modinv64Var_sep_spec_coprime`, `modinv64Var_sep_spec_prime`, `secp256k1Prime_in_domain`, `modinv64Var_sep_spec_prime_witness` |

## Formalization Notes

- **Executable and memory model**: The original proof in `arXiv:2507.17956` verifies CompCert
  Clight ASTs inside Coq's Verifiable C / VST. This Lean 4 formalization translates the bit-level C
  functions (`secp256k1_umul128`, `secp256k1_modinv64_divsteps_62_var`, the Figure 11
  length-shrinking step, and `secp256k1_modinv64_var` together with its `Signed62` subroutines)
  into `BitVec 64` word-level functions and proves framed separation-logic Hoare triples over a
  total word-RAM heap via `Cslib.WordRAM.HeapAssertion`.
- **Termination bound (`744` vs. `724`)**: Section 1 and Section 3 cite prior convex-hull
  calculations `[9][10]` showing that at most `724` divsteps are needed for 256-bit inputs, and
  Section 8 notes that `secp256k1_modinv64_var` asserts `VERIFY_CHECK(++i < 12)` (`12 * 62 = 744`
  divsteps). `Termination.lean` formalizes the abstract convex-hull soundness theorem of Section 3
  and proves unconditionally via a certified 9-state, 56-facet rational polytope Lyapunov function
  (contraction factor `11/14`) that `divstep` always terminates (`divstep_terminates`) and reaches
  `g = 0` within `744` steps for all odd `f` and `|f|, |g| < 2^256` (`divstep_terminates_744`),
  directly discharging `VERIFY_CHECK(++i < 12)` without relying on external certificates.
- **Coprime modulus lower bound**: The coprime-or-zero specification (`modinv64Var_correct_coprime`,
  `modinv64Var_sep_spec_coprime`, Footnote 4) assumes `1 < m` (so `m ≥ 3` for odd `m`), ensuring
  the initial Bézout state `e = 1` satisfies the loop invariant `-2m < e < m`. In the prime-modulus
  specification (`modinv64Var_correct_prime`, `modinv64Var_sep_spec_prime`, Figure 10), `1 < m` is
  derived automatically from `Prime m` and `0 < m`.
- **Source indexing and OCR notes**: In Section 7.1 (`paper.md`), the asymmetric two's-complement
  range of a `Signed62` array is written `[-2^(63 + 62L), 2^(63 + 62L) - 1]`, matching 0-indexed
  top limb `L = len - 1` (`[-2^(63 + 62*(len - 1)), 2^(63 + 62*(len - 1)))`). Our theorem
  `divstepN_preserves_twos_complement_range` holds for every positive integer `M > 0`, covering all
  limb lengths uniformly. In addition, the staged Markdown rendering of Figure 14 contains an OCR
  artifact (`fn - (fn >> 63)` instead of bitwise XOR `fn ^ (fn >> 63)` shown in Figure 11); our
  `shrinkCond` formalizes the genuine bitwise XOR formula from Figure 11 and `libsecp256k1`.
