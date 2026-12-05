# Verified Parameterized Choreographies Technical Report (`arXiv:2502.15382`)

Lean 4 formalization of the syntax, auxiliary definitions, choreographic projection (`Cp*`),
endpoint projection (`Ep*`), stratified-permissions semantics, and distributed simulation soundness
for *Verified Parameterized Choreographies Technical Report* (`arXiv:2502.15382`).

## Source & Attribution

- **Title**: *Verified Parameterized Choreographies Technical Report*
- **Author(s)**: Robert Rubbens, Petra van den Bos, Marieke Huisman
- **Copyright**: Copyright © 2025 Robert Rubbens, Petra van den Bos, Marieke Huisman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15382 (`arXiv:2502.15382`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization directly reuses upstream `Cslib` and `Mathlib` carriers:

- `Cslib.Mech.LocalStore` (`Cslib.Languages.Mech.LocalComputation`): local variable store `Store`.
- `Cslib.LTS` & `Cslib.LTS.MTr` (`Cslib.Foundations.Semantics.LTS.Basic`): distributed endpoint
  network LTS (`endpointNetLTS`), global choreographic LTS (`chorLTS`), atomic choreography LTS
  (`atomicChorLTS`), and macro-step network LTS (`netMacroLTS`).
- `Cslib.LTS.IsSimulation` (`Cslib.Foundations.Semantics.LTS.Simulation`): end-to-end simulation
  theorem `chor_to_net_isSimulation` relating global choreographic transitions to finite,
  deadlock-free distributed network traces.

## Module Overview

All declarations live in `namespace Papers.arxiv_2502_15382` and are re-exported by
`Papers/arxiv_2502_15382.lean`.

| Module | Contents |
| --- | --- |
| `Syntax.lean` | Section 1 Figure 1 PVL & Choreographic PVL AST, Section 2 Figure 2 `sort`, `ContractEnv` (`pre`/`post` with `this`-substitution), `freeVars`/`substVar`, and pattern-matching index inverter `invertIndexExpr` (`main.tex:960`). |
| `ChorProjection.lean` | Section 3 Figure 3 choreographic projection (`cpChorHeap`, `cpChorHeapConfined`, `cpChorRes`, `cpStmt`), concrete `unanimousExpr` / `unanimousResExpr`, `injectivityAssertion`, and 1-to-1 structural equation theorems for all 11 Figure 3 rules. |
| `EndpointProjection.lean` | Section 4 Figure 4 endpoint projection (`epChorHeap`, `epChorHeapLiteral`, `epChorRes`, `epCommSend`, `epCommReceive`, `epStmtWith`, `epStmt`) and 1-to-1 structural equation theorems for all 18 Figure 4 rules. |
| `Semantics.lean` | Stratified fractional-permission heap (`PermMap`, `PermMap.WellFormed`, `PermMap.transfer`, `PermMap.Split`, `PermMap.RangeSplit`, `StratifiedHeap`), `Store`, expression evaluation (`evalPure`, `evalHeap`), confined framing (`evalHeap_confined_frame`), and separation-logic resource semantics (`HoldsRes`). |
| `OperationalLTS.lean` | Asynchronous FIFO channels (`ChannelKey`, `ChannelState`), distributed network LTS (`NetworkConfig`, `NetAct`, `NetStep`, `endpointNetLTS`, `projectNetwork`), parallel communication semantics (`execParCommOrder`, `rangeIntList`), and global choreographic LTS (`ChorConfig`, `ChorAct`, `ChorStep`, `chorLTS`). |
| `ExprSoundness.lean` | Soundness and strict approximation of `sort`, pointwise equivalence `cpChorHeapConfined_eq_epChorHeap`, global equivalence `cpExpr_global_iff_forall_epExpr`, branch unanimity (`unanimous_implies_singular_ep_agrees`, `semUnanimous_iff_ep_agrees_with_cp`), and exact two-sided soundness of `invertIndexExpr`. |
| `CommSoundness.lean` | Separation-logic race freedom (`cpCommRange_context_implies_injective_and_disjoint`), `injectivityAssertion_iff`, `par`-block permutation confluence (`cpCommRange_par_order_independent`), singular/self and parameterized range simulation & send-before-receive deadlock freedom (`epComm_singular_simulates_chor`, `epRangeComm_simulates_chor`, `epAssign_singular_simulates_chor`), and `chor_to_net_isSimulation : Cslib.LTS.IsSimulation`. |
| `FormalizationNotes.lean` | Compiling counterexamples and sharp repairs on standard Lean axioms for four compiled-TeX discrepancies (`CpWhile`, `EpRange`, `EpCommSkip`, `EpRangeReceive`). |
| `Examples.lean` | Unconditional non-degenerate joint-hypothesis witnesses for a 3-element parameterized pipeline, a 2-endpoint communication + unanimity + framing + permission transfer scenario, and self-family shift / singular self-communication deadlock freedom. |

## Paper-to-Lean Fidelity Map

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2502_15382.*`) |
| --- | --- |
| Sec. 1 Fig. 1 (`app:fig:syntax`, lines 772–845) | `PvlType`, `PureExpr`, `SingularRef`, `EndpointTarget`, `HeapExpr`, `ResExpr`, `Stmt`, `ChorHeapExpr`, `ChorResExpr`, `ChanHeapExpr`, `ChanResExpr`, `EpStmt`, `ChorStmt`, `ChorDecl`, `Choreography`, `Decl`, `Program` |
| Sec. 2 Fig. 2 `sort` (lines 848–868) | `SingularRef.sort`, `EndpointTarget.sort`, `sort_ne_imp_runtime_ne`, `sort_ne_imp_not_mem_target`, `sort_eq_not_imp_runtime_eq` |
| Sec. 2 `pre(m, E)` / `post(m, E)` (line 869) | `ContractEnv.preMethod`, `ContractEnv.postMethod`, `ContractEnv.preClass`, `ContractEnv.postClass`, `ContractEnv.preMethod_perm_this`, `ContractEnv.postMethod_perm_this` |
| Sec. 3 Fig. 3 `CpExpr`, `CpExprSkip`, `CpExprRange`, `CpExprIndex` (lines 414–427, 508–528) | `cpExpr_eq`, `cpExprSkip_eq`, `cpExprRange_eq`, `cpExprIndex_eq`, `cpExprSkip_sound`, `cpExprIndex_sound`, `cpExprRange_sound`, `cpExpr_global_iff_forall_epExpr` |
| Sec. 3 Fig. 3 `CpAssign`, `CpIf`, `CpWhile`, `CpMethodCall`, `CpComm`, `CpMethodCallRange`, `CpCommRange` (lines 429–568) | `cpAssign_eq`, `cpIf_eq`, `cpWhile_eq`, `cpWhileLiteral_eq`, `cpMethodCall_eq`, `cpComm_eq`, `cpMethodCallRange_eq`, `cpCommRange_eq` |
| Sec. 3 memory confinement & permission transfer (lines 897, 905, 907) | `evalHeap_confined_frame`, `PermMap.WellFormed.write_exclusive`, `PermMap.WellFormed.no_read_write_conflict`, `PermMap.transfer_preserves_wellFormed`, `PermMap.transfer_conserves_sum` |
| Sec. 3 branch unanimity (lines 842, 903, 911) | `unanimousExpr`, `SemUnanimous`, `unanimous_implies_singular_ep_agrees`, `semUnanimous_iff_ep_agrees_with_cp` |
| Sec. 3 `CpCommRange` injectivity & `par` race freedom (lines 556–558, 915) | `cpCommRange_context_implies_injective_and_disjoint`, `injectivityAssertion_iff`, `execParCommOrder_field_spec`, `cpCommRange_par_order_independent` |
| Sec. 4 Fig. 4 expression rules `EpExpr`, `EpExprSkip`, `EpExprIndex`, `EpRange`, `EpAnd`, `EpChor` (lines 632–686) | `epExpr_eq`, `epExprSkip_eq`, `epExprIndex_eq`, `epRange_eq`, `epRangeLiteral_eq`, `epAnd_eq`, `epChor_eq`, `cpChorHeapConfined_eq_epChorHeap` |
| Sec. 4 Fig. 4 statement rules `EpAssign`, `EpAssignSkip`, `EpSend`, `EpReceive`, `EpComm`, `EpCommSkip`, `EpIf`, `EpWhile`, `EpIndexSend`, `EpIndexReceive`, `EpRangeSend`, `EpRangeReceive` (lines 570–751) | `epAssign_eq`, `epAssignSkip_eq`, `epSend_eq`, `epReceive_eq`, `epComm_eq`, `epCommSkip_eq`, `epCommSkip_of_ne`, `epIf_eq`, `epWhile_eq`, `epIndexSend_eq`, `epIndexReceive_eq`, `epRangeSend_eq`, `epRangeReceive_eq` |
| Sec. 4 send-before-receive deadlock freedom & distributed simulation (lines 948, 958–960) | `epAssign_singular_simulates_chor`, `epComm_singular_simulates_chor`, `epRangeComm_simulates_chor`, `chor_to_net_isSimulation` |
| Sec. 4 pattern-matching index inversion `i + 1 ↔ i - 1` (line 960) | `invertIndexExpr`, `invertIndexExpr_add_const`, `invertIndexExpr_sub_const`, `invertIndexExpr_const_sub`, `invertIndexExpr_id`, `invertIndexExpr_sound`, `invertIndexExpr_injective` |
| Non-vacuity witnesses | `witness_parameterized_pipeline_3`, `witness_two_endpoint_comm_unanimous_and_frame`, `witness_self_family_shift_and_self_comm` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2502.15382`), four
minor discrepancies in the compiled inference rules were identified, verified with compiling
counterexamples on standard Lean axioms, and paired with sharp repairs in
`Papers/arxiv_2502_15382/FormalizationNotes.lean`:

1. **`CpWhile` unanimity target (`main.tex:450-452`, Fig. 3 `main.tex:881`)**:
   The printed `CpWhile` rule emits `loop_invariant unanimous(R_inv) && ⦃R_inv⦄; while (⦃H_cond⦄) ⦃S⦄`,
   applying `unanimous` to the loop invariant `R_inv` instead of the loop guard `H_cond` (in
   contrast to `CpIf`, which applies `unanimous(H_cond)`).
   - **Counterexample**: `Papers.arxiv_2502_15382.cpWhile_unanimous_inv_insufficient` exhibits a
     concrete well-formed heap with endpoints `"a"` and `"b"` where `unanimousResExpr R_inv`
     evaluates to `true`, yet endpoint `"a"` evaluates its projected guard to `true` and endpoint
     `"b"` evaluates its projected guard to `false`, causing divergent loop entry/exit.
   - **Sharp repair**: `Papers.arxiv_2502_15382.cpWhile_eq` uses `unanimous(H_cond)`, and
     `Papers.arxiv_2502_15382.cpWhile_unanimous_cond_lockstep` proves lockstep agreement across
     participating endpoints. (The literal printed form is preserved as `cpWhileLiteral` /
     `cpWhileLiteral_eq`.)

2. **`EpRange` bound-variable substitution (`main.tex:662-670`, Fig. 4 `main.tex:932`; prose `[E_h,)` at `main.tex:954`)**:
   The printed `EpRange` rule gives `⟦(\endpoint F[j := E_l .. E_h]; E)⟧_{F[i]} = E_l <= i && i < E_h ==> E`,
   omitting the substitution `E[j := i]` that appears in the corresponding choreographic rule
   `CpExprIndex` (`main.tex:523-524`). (The prose at `main.tex:954` also prints `[E_h,)` for the
   half-open interval `[E_l, E_h)`.)
   - **Counterexample**: `Papers.arxiv_2502_15382.epRange_unsubstituted_mismatch` evaluates
     `(\endpoint F[j := 0 .. 2]; j == 0)` at `F[1]` with ambient store `j = 0`: the literal rule
     (`epChorHeapLiteral`) evaluates to `true`, whereas `CpExprIndex` (`cpChorHeapConfined`) and
     the substituted endpoint projection (`epChorHeap`) both evaluate to `false`.
   - **Sharp repair**: `Papers.arxiv_2502_15382.epRange_eq` applies `E.substVar j i`, and
     `Papers.arxiv_2502_15382.epRange_substituted_agrees` / `cpChorHeapConfined_eq_epChorHeap`
     establish exact equivalence between `CpExprIndex` and `EpRange`.

3. **`EpCommSkip` side condition (`main.tex:621-630`, Fig. 4 `main.tex:928` vs. prose `main.tex:948`)**:
   The printed side condition of `EpCommSkip` requires `sort(α), sort(β), sort(r)` to be pairwise
   distinct (`α.sort ≠ β.sort ∧ α.sort ≠ r.sort ∧ β.sort ≠ r.sort`), whereas the prose at
   `main.tex:948` specifies only that `r` is neither sender nor receiver
   (`α.sort ≠ r.sort ∧ β.sort ≠ r.sort`), and self-family communications (`sort(α) = sort(β)`) are
   explicitly supported.
   - **Witness**: `Papers.arxiv_2502_15382.epCommSkip_pairwise_excludes_self_family` shows that
     for a self-family shift `F[j := 0 .. 2] -> F[j + 1]` and unrelated singular endpoint `"b"`,
     pairwise distinctness fails because `sort(α) = sort(β) = F`, while the prose condition holds
     and `"b"` cleanly projects to `.skip`.
   - **Sharp repair**: `Papers.arxiv_2502_15382.epCommSkip_relaxed_sound` / `epCommSkip_of_ne`
     uses `α.sort ≠ r.sort ∧ β.sort ≠ r.sort` (and `epCommSkip_eq` retains the printed pairwise
     corollary).

4. **`EpRangeReceive` guard vs. `CpCommRange` injectivity (`main.tex:556, 741-750, 960`)**:
   `CpCommRange` asserts only injectivity of `d` on `[E_l, E_h)` (`injectivityAssertion`), while
   `EpRangeReceive` guards each receiver `G[i]` solely by `E_l <= d⁻¹(i) && d⁻¹(i) < E_h` without
   checking `d(d⁻¹(i)) = i`. When `d` is injective on `[E_l, E_h)` but not surjective onto `ℤ`, a
   one-sided left inverse `d⁻¹` can satisfy the range guard at a non-image endpoint `G[i]`.
   - **Counterexample**: `Papers.arxiv_2502_15382.epRangeReceive_nonbijective_spurious_receive`
     uses `d(i) = i + i` on `[0, 2)` with integer-division left inverse `halfLeftInv` (`m ↦ m / 2`):
     `injectivityAssertion` evaluates to `true`, `halfLeftInv` is a left inverse on `[0, 2)`, no
     sender targets `G[1]`, yet `EpRangeReceive` at `G[1]` evaluates `0 <= 1 / 2 && 1 / 2 < 2` to
     `true` and attempts a spurious unmatched receive on channel `("L", some 0)`.
   - **Sharp repair**: Requiring two-sided invertibility (`invertIndexExpr`, matching the
     pattern-matching inverter described at `main.tex:960` for `i`, `i + c`, `c + i`, `i - c`,
     `c - i`) yields exact 1-to-1 sender/receiver channel matching
     (`Papers.arxiv_2502_15382.epRangeReceive_bijective_inverter_sound`, `invertIndexExpr_sound`,
     and `epRangeComm_simulates_chor`).
