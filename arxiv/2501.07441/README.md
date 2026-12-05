# Formalization of `arXiv:2501.07441v1`

## Formalization Notes

Source paper: Yury Zabegaev, Inga Berre, Eirik Keilegavlen, and Kundan Kumar,
*An efficient preconditioner for mixed-dimensional contact poromechanics based on the fixed stress
splitting scheme* (`arXiv:2501.07441v1`).

Each discrepancy note below records the exact compiled source location, a mathematical
explanation of why the literal statement fails under the paper's standing assumptions, a compiling
Lean counterexample satisfying all remaining original hypotheses, and the sharp amended theorem
alongside valid special cases.

---

### Note A — Swapped Augmentation Parameter in Tangential Complementarity Branch Threshold

1. **Source location**:
   - Section 5.1, Eq. (38b) (tangential complementarity piecewise reformulation);
   - carried over to Section 5.1, Eq. (42b), and Section 5.2, Assumption 4.
2. **Note**: Equation (9b) in Section 2.3 defines the Augmented Lagrangian tangential complementarity function using the augmented trial traction `lam_tau + c * dot_u_tau` (whose norm is compared against the friction bound `b` to separate sticking from sliding). In Eqs. (38b) and (42b) and Assumption 4, the paper swaps the parameter `c` onto `lam_tau`, writing `b > |dot_u_tau + c * lam_tau|` and `0 < b ≤ |dot_u_tau + c * lam_tau|`, even though Eq. (41) and the proof of Lemma 2 define `y = lam_tau,0 + c * dot_u_tau,0` and split on `b > |y|` vs `0 < b ≤ |y|`. For any `c ≠ 1`, the swapped threshold is mathematically inequivalent to Coulomb friction: a genuine sticking state with `u_tau = 0` and `b / c ≤ ‖lam_tau‖ < b` is misclassified as sliding (yielding a nonzero residual), and spurious non-Coulomb states satisfy the swapped equation.
3. **Compiling Lean counterexample**:
   `Poromechanics.erratumA_tangential_branch_swap_false` in `Papers/arxiv_2501_07441/MixedDimModel.lean`.
   On `EuclideanSpace ℝ (Fin 2)` with `c = 2`, `b = 2`:
   - The sticking state `lamT₁ = (3/2, 0)`, `uT₁ = (0, 0)` satisfies `Elasticity.IsCoulombFriction 2 lamT₁ uT₁` and `Elasticity.tangentialComplementarity 2 2 lamT₁ uT₁ = 0`, yet `2 ≤ ‖uT₁ + 2 • lamT₁‖` and `Poromechanics.swappedTangentialComplementarity 2 2 lamT₁ uT₁ ≠ 0`.
   - Conversely, `lamT₂ = (2, 0)`, `uT₂ = (-1/2, 0)` satisfies `Poromechanics.swappedTangentialComplementarity 2 2 lamT₂ uT₂ = 0`, yet `¬ Elasticity.IsCoulombFriction 2 lamT₂ uT₂`.
4. **Sharp amended theorem & valid special case**:
   - Valid special case `c = 1`: `Poromechanics.swappedTangentialComplementarity_one` proves the two expressions coincide when `c = 1`.
   - Sharp repaired piecewise formula and equivalence for all `c > 0`, `b ≥ 0`:
     `Poromechanics.tangentialComplementarity_eq_piecewise`, `Poromechanics.contact_complementarity_iff`, and `Elasticity.tangentialComplementarity_eq_zero_iff`.

---

### Note B — Exact-Arithmetic GMRES Iteration Count for the Nested Preconditioner `P`

1. **Source location**: Section 4.5 (Preconditioner algorithm summary):
   *"In exact arithmetic, the GMRES method with this preconditioner should converge in two iterations."*
2. **Note**: A single `2 × 2` block `LDU` right preconditioner `(DU)⁻¹` yields `J (DU)⁻¹ = L` with `(L - I)² = 0`, giving 2-iteration exact GMRES (`Poromechanics.blockLDUL_sub_one_sq`). However, the proposed 5-block preconditioner `P` performs *three* nested block-triangular eliminations (contact mechanics `Jtilde_11` inside the mechanics block, fixed-stress momentum decoupling, and interface flow `J_44` inside the flow block). In exact arithmetic, `P_hat Q_r = diag(L_A, L_S) P` (`Poromechanics.sequentialPrecond_mul_Q_eq_diag_L_mul_nestedPrecond`), so the right-preconditioned matrix is
   `M = J Q_r P⁻¹ = L_outer * diag(L_A, L_S)`.
   Although all eigenvalues of `M` equal `1`, the product of two nontrivial lower-unitriangular factors has nilpotency index `3` rather than `2`: `(M - I)²` has a nonzero `(5, 1)` block coming from `J_{5*} * S¹⁻¹ * E_{21} * Jtilde_11⁻¹`, whereas `(M - I)³ = 0` unconditionally (because block row 4 has zero coupling to mechanics, annihilating `(L_S - I) * L_outer_21`). Thus exact GMRES converges in at most **3** iterations, not 2.
3. **Compiling Lean counterexample**:
   `Poromechanics.exists_exact_nestedPrecond_sub_one_sq_ne_zero` in `Papers/arxiv_2501_07441/PreconditionerTransfer.lean`.
   On `Fin 1` blocks (`5 × 5` matrix over `ℝ`) with singular sticking contact block `J₁₁ = 0`, `J₁₂ = J₂₁ = J₂₃ = J₃₂ = J₃₃ = J₅₃ = J₄₄ = J₅₅ = D₂₂ = 1`, `J₂₂ = 2`, all remaining blocks `0`, every exact-arithmetic invertibility and exact Schur-complement hypothesis holds (`A`, `W`, `Jtilde₁₁`, `S¹`, `J₄₄`, `S³₅₅` invertible; exact `S²₅₅` and exact `D₄₄Inv = J₄₄⁻¹`), yet `(M - 1) ^ 2 ≠ 0` while `(M - 1) ^ 3 = 0`.
4. **Sharp amended theorem & valid general case**:
   - Single `2 × 2` block `LDU` (2 iterations): `Poromechanics.blockLDUL_sub_one_sq` and `Poromechanics.charpoly_blockLDUL`.
   - Sharp 5-block exact-arithmetic theorem (3 iterations and all eigenvalues equal `1`):
     `Poromechanics.charpoly_transformed_mul_nestedPrecond_inv_exact` and `Poromechanics.transformed_mul_nestedPrecond_inv_sub_one_cube`.

---

### Note C — Fixed-Point Inconsistency in Step A Matrix Mass Balance (Eq. (39a))

1. **Source location**: Section 5.1, Step A, Eq. (39a) (together with the volumetric stress rate identity `∂_t σ_v = α ∂_t p - λ ∇·∂_t u` following Eq. (37)).
2. **Note**: Equation (39a) writes
   `(∂_t ((1/M + c_f φ₀ + α²/λ) p^{k+1} + α ∇·u^k), θ) + (∇·z^{k+1}, θ) = (-(α/λ) ∂_t σ_v^k, θ) + (rhs, θ)`.
   Substituting `∂_t σ_v^k = α ∂_t p^k - λ ∇·∂_t u^k` from Section 5.1 into a fixed point `p^{k+1} = p^k` yields
   `(1/M + c_f φ₀ + 2 α²/λ) ∂_t p + ∇·z = rhs` (losing the `α ∇·∂_t u` term and adding `2 α²/λ ∂_t p`), instead of the coupled Biot mass balance `(1/M + c_f φ₀) ∂_t p + α ∇·∂_t u + ∇·z = rhs`. Even under the opposite sign convention `∂_t σ_v = λ ∇·∂_t u - α ∂_t p`, the `α ∇·∂_t u` term is double-counted as `2 α ∇·∂_t u`. In the Girault–Kumar–Wheeler fixed-stress splitting, `+ α ∇·u^k` is already absorbed inside `(α/λ) ∂_t σ_v^k` on the right-hand side (with `+ (α/λ) ∂_t σ_v^k` and no `+ α ∇·u^k` on the left-hand side).
3. **Compiling Lean counterexample**:
   `Poromechanics.erratumC_massBalance_fixedPoint_inconsistent` in `Papers/arxiv_2501_07441/FixedStressFlow.lean`.
   With positive parameters `lam = α = invM = c_f = φ₀ = 1` and a fixed point `p' = 1`, `divU' = -2`, `divZ = 0`, `rhs = 0` of the coupled mass balance `(invM + c_f * φ₀) * p' + α * divU' + divZ = rhs`, the literal Eq. (39a) fails under both sign conventions for `∂_t σ_v` (`LHS = 1 ≠ -3 = RHS` and `LHS = 1 ≠ 3 = RHS`).
4. **Sharp amended theorem**:
   `Poromechanics.repaired_massBalance_fixedPoint_iff` proves that the repaired Girault–Kumar–Wheeler Step A equation `α² β p' + divZ = (α / λ) (α p'_prev - λ divU'_prev) + rhs` is equivalent at a fixed point `p' = p'_prev` to the exact coupled Biot mass balance, and yields the exact difference energy estimate `Poromechanics.flow_energy_estimate_pointwise` and `Poromechanics.lemma1_girault_contact_estimate`.

---

### Note D1 — Sign Discrepancy on the Coulomb Mismatch Term in Lemma 2 (Eq. (49))

1. **Source location**: Section 5.2, Lemma 2 (Eq. (49)) and its proof (Eq. (55)).
2. **Note**: On the linearized sliding subset `0 < b_0 ≤ |y|`, Eq. (42b) is
   `c ε ∂_t δ₂ ⟦u_τ⟧ + (|y| + ε) ∂_t δ₂ λ_τ - F y ∂_t δ₂ λ_n = 0`.
   Rearranging and pairing with `∂_t δ₂ ⟦u_τ⟧` gives
   `(|y| + ε) (∂_t δ₂ λ_τ, ∂_t δ₂ ⟦u_τ⟧) = -c ε ‖∂_t δ₂ ⟦u_τ⟧‖² + F (∂_t δ₂ λ_n) (y · ∂_t δ₂ ⟦u_τ⟧)`.
   In Eq. (55), the minus sign on `-c ε` is dropped and `-c ε` is bounded above by `c ε^max`. However, `ε = |λ_{τ,0}| - F |λ_{n,0}|` can be strictly negative during Newton iterations: whenever `ε < 0`, `-c ε = c |ε| > 0` while `c ε^max` can be strictly negative, making the literal RHS smaller than the LHS (in fact negative while the LHS is positive). Additionally, dividing by `(|y| + ε)^min` in the final step of the proof of Lemma 2 requires `(|y| + ε)^min > 0` on the sliding set. (That step also contains a minor typographical slip writing `β_min` instead of `(|y| + ε)^min`.)
3. **Compiling Lean counterexample**:
   `Poromechanics.erratumD_lemma2_negative_mismatch_counterexample` in `Papers/arxiv_2501_07441/ContactContraction.lean`.
   On `EuclideanSpace ℝ (Fin 2)` with `F = 1`, `c = 10`, `lamN0 = -2`, `lamT0 = (1, 0)`, `uT0 = (1/10, 0)`, `duMax = 100`, `kn = 1/10`, `duN = 0`, `dlamN = 0`, `duT = (1, 0)`, `dlamT = (10, 0)`, all remaining hypotheses hold (`0 < c`, `0 < F`, `0 < b0 ≤ ‖y‖`, `0 < ‖y‖ + ε`, `0 < β_B`, `linearizedNormalComp = 0`, `linearizedTangentialComp = 0`), while `ε = -1 < 0`, the LHS inner product equals `+10`, and the literal Lemma 2 RHS with `ε^max = ε = -1` is strictly negative (`< 0 < 10`).
4. **Sharp amended theorem**:
   `Poromechanics.tangential_linearized_bound`, `Poromechanics.lemma2_contact_pointwise`, `Poromechanics.lemma2_contact_integral`, `Poromechanics.lemma2_contact_vector_integral`, and `Poromechanics.lemma2_contact_L2` prove the sharp bound with `epsBound ≥ 0` bounding `-ε` (in particular, `|ε| ≤ epsBound`, or `epsBound = 0` whenever `ε ≥ 0` on the sliding region) together with `0 < yPlusEpsMin ≤ ‖y‖ + ε` on the sliding region.

---

### Note D2 — Dimensional `λ` Factor Errors in Assumption 5 (Eq. (44)) and Corollary 1

1. **Source location**: Section 5.2:
   - Assumption 5 (Eq. (44));
   - Corollary 1.
2. **Note**: In the proof of Theorem 1, nonnegativity of the displacement-jump energy coefficient requires
   `4 G D λ - 1/χ² - 2 λ C_contact ≥ 0`,
   where `1/χ² = (λ² / (c_fc α²)) (1/M + c_f φ₀)` (`Poromechanics.inv_fsChi_sq_eq`). Since `λ > 0`, dividing by `λ` (respectively `2 λ`) gives the exact necessary and sufficient coercivity condition:
   `4 G D ≥ (λ / (c_fc α²)) (1/M + c_f φ₀) + 2 C_contact`
   equivalently
   `2 G D ≥ (λ / (2 c_fc α²)) (1/M + c_f φ₀) + C_contact`.
   Both displayed inequalities in the paper have a mismatched factor of `λ`:
   - Assumption 5 (Eq. (44)) keeps an extraneous factor of `λ` on the contact term (`+ 2 λ C_contact` instead of `+ 2 C_contact`), which is strictly weaker than needed whenever `0 < λ < 1`.
   - Corollary 1 drops the factor `λ` from the storage term (`1 / (2 c_fc α²)` instead of `λ / (2 c_fc α²)`), which is strictly weaker than needed whenever `λ > 1`.
3. **Compiling Lean counterexamples**:
   - `Poromechanics.erratumD_assumption5_extra_lam_counterexample` (`Papers/arxiv_2501_07441/FixedStressConvergence.lean`): with positive parameters (`λ = 1/2`, `c_fc = α = 1`, `1/M + c_f φ₀ = 1/4`, `C_contact = 2`, `4 G D = 17/8`), the literal inequality of Assumption 5 holds, yet `4 G D λ - 1/χ² - 2 λ C_contact = -1 < 0`.
   - `Poromechanics.erratumD_corollary1_missing_lam_counterexample` (`Papers/arxiv_2501_07441/FixedStressConvergence.lean`): with positive parameters (`λ = 4`, `c_fc = α = 1`, `1/M + c_f φ₀ = 1`, `C_contact = 1`, `2 G D = 3/2`) and `ε = 0`, the literal inequality of Corollary 1 holds, yet `4 G D λ - 1/χ² - 2 λ C_contact = -12 < 0`.
4. **Sharp amended theorems**:
   - `Poromechanics.CoercivityCondition` and `Poromechanics.coercivityCondition_iff_jump_nonneg` establish the exact biconditional with `0 ≤ 4 G D λ - 1/χ² - 2 λ C_contact`.
   - `Poromechanics.PhysicalCoercivityCondition`, `Poromechanics.corollary1_physical_coercivity_iff`, `Poromechanics.theorem1_fixedStress_contraction`, and `Poromechanics.corollary1_fixedStress_contraction` establish the sharp amended Theorem 1 and Corollary 1.

---

### Minor Typographical Notes (Non-Blocking)

- Section 5.2, Eq. (46) (proof of Lemma 1): missing exponent `^2` on the fracture Darcy flux norm `‖μ_f^{1/2} K_c^{-1/2} δ₂ ζ‖` (restored in Lemma 1, Eq. (45), and in `Poromechanics.flow_energy_estimate_pointwise`).
- Section 5.2, Lemma 1 (Eq. (45)) and proof of Theorem 1: subscript `Ω^t` instead of `Ω_l^t` on `‖∂_t δ₁ σ_f‖²` (formalized on the fracture Hilbert space `HC` in `FixedStressFlow.lean` and `ContactContraction.lean`).
- Section 5.3 (definition of the sequential preconditioner `P̂`): the `(2, 1)` block of `P̂` is printed as `J_{12}` instead of `J_{21}` (formalized with `J₂₁` in `Preconditioner.lean`).
- Section 5.2, Eq. (47) / Section 5.1, Eq. (40a): contact traction pairing uses `⟦v⟧` on the fracture surface, consistent with Lemma 1 (Eq. (45)).

## Source & Attribution

- **Title**: *An Efficient Preconditioner for Mixed-Dimensional Contact Poromechanics Based on the Fixed Stress Splitting Scheme*
- **Author(s)**: Yury Zabegaev, Inga Berre, Eirik Keilegavlen, Kundan Kumar
- **Copyright**: Copyright © 2025–2026 Yury Zabegaev, Inga Berre, Eirik Keilegavlen, Kundan Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.07441v1 (`arXiv:2501.07441v1`); DOI: https://doi.org/10.1137/25M1731253; *SIAM Journal on Scientific Computing* 48(3), A1785–A1810 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint `arXiv:2501.07441v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

- **Source**: `arXiv:2501.07441v1`
- **Top-level module**: `Papers.arxiv_2501_07441` (`Papers/arxiv_2501_07441.lean`)

| Scope | Module | LOC | Mathematical Contents & Source Correspondence |
|:--- |:--- | ---: |:--- |
| Reusable library (`PaperLib`) | `PaperLib/Analysis/Elasticity/FrictionalContact.lean` | 782 | Normal–tangential orthogonal decomposition, Signorini & Coulomb Augmented Lagrangian complementarity equivalences, three-state classification, and hyperbolic Barton–Bandis fracture closure/compliance. |
| Paper formalization | `Papers/arxiv_2501_07441/MixedDimModel.lean` | 1,182 | Section 2.1 mixed-dimensional geometry, interface force balance & contact complementarity (Eqs. (5)–(9)), Note A counterexample & repaired Eq. (38b), constitutive laws (Eqs. (10)–(18)), and 3D physical witness. |
| Paper formalization | `Papers/arxiv_2501_07441/Preconditioner.lean` | 708 | Section 4: $2 \times 2$ block $\mathcal{LDU}$ factorization (Eq. (21)), preprocessing right transform $Q_r$ (Eqs. (23)–(24)), nested Schur complements $S^1, S^2, S^3$ (Eqs. (25)–(29)), and Algorithm 2 exact backward substitution. |
| Paper formalization | `Papers/arxiv_2501_07441/PreconditionerTransfer.lean` | 824 | Sections 4.3, 4.5 & 5.3: Schur invariance & spectral equivalence (Section 5.3), sharp 3-iteration exact-arithmetic convergence, Note B $5 \times 5$ counterexample, and $\gamma_c = l_{\mathrm{frac}}$ (Eq. (27)). |
| Paper formalization | `Papers/arxiv_2501_07441/FixedStressFlow.lean` | 992 | Sections 5.1–5.2: auxiliary fixed-stress coefficients (Eqs. (35)–(36)), Note C counterexample & repaired Eq. (39a), Step A flow estimate (Eq. (46)), Step B elasticity estimate (Eq. (47)), and Lemma 1 (Eq. (45)). |
| Paper formalization | `Papers/arxiv_2501_07441/ContactContraction.lean` | 720 | Sections 5.1–5.2: linearized contact residuals (Eqs. (41)–(42)), Lemma 2 (Eq. (49)) pointwise/integral/$L^2$ bounds, and Note D1 negative-mismatch counterexample. |
| Paper formalization | `Papers/arxiv_2501_07441/FixedStressConvergence.lean` | 804 | Section 5.2: Note D2 dimensional $\lambda$ counterexamples (Assumption 5, Eq. (44), and Corollary 1), Theorem 1 contraction & Cauchy convergence, Corollary 1, and joint `[Nontrivial]` witness. |
| Umbrella export | `Papers/arxiv_2501_07441.lean` | 141 | Top-level module re-exporting all paper formalization files. |

## Verification Summary

- **Scope & Axioms**: Formalizes all analytical definitions, preconditioner derivations, algorithms, lemmas, theorems, and corollaries of Sections 2, 4, and 5 of `arXiv:2501.07441v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms (Section 6 reports numerical benchmark experiments).
- **Statement Discrepancies & Repairs**: Five source discrepancies (Notes A, B, C, D1, D2) are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.
- **Non-Vacuity**: Concrete `[Nontrivial]` witnesses across `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` verify joint satisfiability of all main hypotheses, including `Poromechanics.exists_mixedDimPoromechanics_witness_fin3`, `Poromechanics.exists_exact_nestedPrecond_sub_one_sq_ne_zero`, `Poromechanics.exists_fixedStressFlow_witness`, and `Poromechanics.exists_joint_theorem1_contraction_witness`.
