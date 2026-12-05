module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Rubbens, Petra van den Bos, Marieke
   Huisman, "Verified Parameterized Choreographies Technical Report", arXiv:2502.15382,
   https://arxiv.org/abs/2502.15382. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15382.CommSoundness

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

This module proves compiling counterexamples (on standard Lean axioms) and sharp repairs for the
four discrepancies identified in the compiled LaTeX source `main.tex`
of *Verified Parameterized Choreographies Technical Report* (`arXiv:2502.15382`):

1. **`CpWhile` (`main.tex:450-452`, Fig. 3 `main.tex:881`)**: The printed rule checks
   `unanimous(R_inv)` rather than `unanimous(H_cond)`. We prove `cpWhile_unanimous_inv_insufficient`
   (showing `unanimous(R_inv)` holds while participating endpoints diverge on `H_cond`) and the
   repaired lockstep theorem `cpWhile_unanimous_cond_lockstep`.
2. **`EpRange` (`main.tex:662-670`, Fig. 4 `main.tex:932`; prose `[E_h,)` at `main.tex:954`)**:
   The printed rule omits the bound-variable substitution `E[j := i]` present in `CpExprIndex`
   (`main.tex:523-524`). We prove `epRange_unsubstituted_mismatch` and the repaired equivalence
   `epRange_substituted_agrees`.
3. **`EpCommSkip` (`main.tex:621-630`, Fig. 4 `main.tex:928` vs. prose `main.tex:948`)**:
   The printed side condition requires `sort(α), sort(β), sort(r)` pairwise distinct, excluding
   self-family communications `sort(α) = sort(β) ≠ sort(r)` permitted by the prose. We prove
   `epCommSkip_pairwise_excludes_self_family` and the repaired projection
   `epCommSkip_relaxed_sound`.
4. **`EpRangeReceive` vs. `CpCommRange` (`main.tex:556, 741-750, 960`)**: Checking only
   injectivity of `d` on `[lo, hi)` while guarding `EpRangeReceive` solely by
   `E_l <= d⁻¹(i) && d⁻¹(i) < E_h` allows a left inverse of a non-surjective injection (such as
   `d(i) = i + i` with `d⁻¹(m) = m / 2`) to trigger a spurious unmatched receive at a non-image
   endpoint `G[1]`. We prove `epRangeReceive_nonbijective_spurious_receive` and the repaired
   exact-matching theorem `epRangeReceive_bijective_inverter_sound`.

## Main results

- `cpWhile_unanimous_inv_insufficient`, `cpWhile_unanimous_cond_lockstep`.
- `epRange_unsubstituted_mismatch`, `epRange_substituted_agrees`.
- `epCommSkip_pairwise_excludes_self_family`, `epCommSkip_relaxed_sound`.
- `epRangeReceive_nonbijective_spurious_receive`, `epRangeReceive_bijective_inverter_sound`.
-/

public section

namespace Papers.arxiv_2502_15382

/-! ## Canonical Diagonal Ownership Permission Map -/

/-- Diagonal ownership permission map: every runtime endpoint holds full write permission `1` to
all of its own fields and `0` to all other endpoints' fields. -/
def diagPerm : PermMap :=
  fun o obj _ => if o = obj then 1 else 0

/-- Evaluation of `diagPerm` on own fields. -/
@[simp]
theorem diagPerm_self (o : RuntimeEndpoint) (fld : FieldName) :
    diagPerm o o fld = 1 := by
  simp [diagPerm]

/-- Evaluation of `diagPerm` on distinct endpoints. -/
theorem diagPerm_ne {o obj : RuntimeEndpoint} (hne : o ≠ obj) (fld : FieldName) :
    diagPerm o obj fld = 0 := by
  simp [diagPerm, hne]

/-- The diagonal ownership map `diagPerm` is always well-formed. -/
theorem diagPerm_wellFormed : diagPerm.WellFormed := by
  rw [PermMap.wellFormed_iff]
  refine ⟨?_, ?_⟩
  · intro o obj fld
    simp only [diagPerm]
    split_ifs <;> norm_num
  · intro S obj fld
    simp only [diagPerm, Finset.sum_ite_eq']
    split_ifs <;> norm_num

/-! ## Note 1: `CpWhile` `unanimous(R_inv)` vs. `unanimous(H_cond)` (`main.tex:450-452`) -/

/-- Counterexample showing that the literal printed `CpWhile` check `unanimous(R_inv)`
(`main.tex:450-452`, Fig. 3 `main.tex:881`) does not prevent branch divergence on `H_cond`:
on a concrete well-formed heap with endpoints `"a"` and `"b"`, `unanimousResExpr R_inv` evaluates
to `true` while endpoint `"a"` evaluates its projected loop guard to `true` and endpoint `"b"`
evaluates its projected loop guard to `false`. Meanwhile, the repaired guard
`unanimousExpr H_cond` rejects this state (`false`). -/
theorem cpWhile_unanimous_inv_insufficient :
    let σ : Store := fun _ => .int 0
    let h : StratifiedHeap :=
      { fields := fun ep f => if ep = .singular "a" ∧ f = "x" then .int 1 else .int 0
        perms := diagPerm }
    let R_inv : ChorResExpr :=
      .and (.endpoint (.single (.singular "a")) (.heap HeapExpr.trueExpr))
        (.endpoint (.single (.singular "b")) (.heap HeapExpr.trueExpr))
    let H_cond : ChorHeapExpr :=
      .and
        (.endpoint (.single (.singular "a"))
          (.eq (.field (HeapExpr.ofSingularRef (.singular "a")) "x") (.pure (.intLit 1))))
        (.endpoint (.single (.singular "b"))
          (.eq (.field (HeapExpr.ofSingularRef (.singular "b")) "x") (.pure (.intLit 1))))
    h.WellFormed ∧
    evalHeap σ h none none (unanimousResExpr R_inv) = some (.bool true) ∧
    evalHeap σ h none (some (.singular "a")) (epChorHeap (.singular "a") H_cond) =
      some (.bool true) ∧
    evalHeap σ h none (some (.singular "b")) (epChorHeap (.singular "b") H_cond) =
      some (.bool false) ∧
    evalHeap σ h none none (unanimousExpr H_cond) = some (.bool false) := by
  intro σ h R_inv H_cond
  have hwf : h.WellFormed := by
    rw [StratifiedHeap.wellFormed_iff]
    exact diagPerm_wellFormed
  have hinv_eval : evalHeap σ h none none (unanimousResExpr R_inv) = some (.bool true) := by
    have hto : R_inv.toChorHeap = some (.and
        (.endpoint (.single (.singular "a")) HeapExpr.trueExpr)
        (.endpoint (.single (.singular "b")) HeapExpr.trueExpr)) := by
      simp [R_inv]
    rw [unanimousResExpr_eq_of_some hto, unanimousExpr_eq_conjAll]
    simp only [ChorHeapExpr.targets_and, ChorHeapExpr.targets_endpoint, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, HeapExpr.conjAll_cons_cons,
      HeapExpr.conjAll_singleton, unanimousAtTarget_single]
    have hca : cpChorHeapConfined (.singular "a") (.and
        (.endpoint (.single (.singular "a")) HeapExpr.trueExpr)
        (.endpoint (.single (.singular "b")) HeapExpr.trueExpr)) =
        .and (.confined (.singular "a") HeapExpr.trueExpr) HeapExpr.trueExpr := by
      rw [cpChorHeapConfined_and, cpChorHeapConfined_singular_self,
        cpExprSkip_eq _ _ _ (by simp)]
    have hcb : cpChorHeapConfined (.singular "b") (.and
        (.endpoint (.single (.singular "a")) HeapExpr.trueExpr)
        (.endpoint (.single (.singular "b")) HeapExpr.trueExpr)) =
        .and HeapExpr.trueExpr (.confined (.singular "b") HeapExpr.trueExpr) := by
      rw [cpChorHeapConfined_and, cpExprSkip_eq _ _ _ (by simp), cpChorHeapConfined_singular_self]
    have hcg : cpChorHeap (.and
        (.endpoint (.single (.singular "a")) HeapExpr.trueExpr)
        (.endpoint (.single (.singular "b")) HeapExpr.trueExpr)) =
        .and (.confined (.singular "a") HeapExpr.trueExpr)
          (.confined (.singular "b") HeapExpr.trueExpr) := by
      rw [cpChorHeap_and, cpExpr_eq, cpExpr_eq]
    rw [hca, hcb, hcg]
    simp [evalHeap_and_eq, evalHeap_eq_eq, evalHeap_confined_eq, evalSingular_singular]
  have ha_ep : evalHeap σ h none (some (.singular "a")) (epChorHeap (.singular "a") H_cond) =
      some (.bool true) := by
    rw [epAnd_eq, epExpr_eq, epExprSkip_eq _ _ _ (by simp)]
    simp [evalHeap_and_eq, evalHeap_eq_eq, evalHeap_field_eq, HeapExpr.ofSingularRef_eq,
      evalHeap_pure, SingularRef.toPureExpr_singular, h]
  have hb_ep : evalHeap σ h none (some (.singular "b")) (epChorHeap (.singular "b") H_cond) =
      some (.bool false) := by
    rw [epAnd_eq, epExprSkip_eq _ _ _ (by simp), epExpr_eq]
    simp [evalHeap_and_eq, evalHeap_eq_eq, evalHeap_field_eq, HeapExpr.ofSingularRef_eq,
      evalHeap_pure, SingularRef.toPureExpr_singular, h]
  have hglob : evalHeap σ h none none (cpChorHeap H_cond) = some (.bool false) := by
    rw [cpChorHeap_and, cpExpr_eq, cpExpr_eq, evalHeap_and_eq,
      evalHeap_confined_eq σ h none none (.singular "a") _ (evalSingular_singular σ "a"),
      evalHeap_confined_eq σ h none none (.singular "b") _ (evalSingular_singular σ "b")]
    simp [evalHeap_eq_eq, evalHeap_field_eq, HeapExpr.ofSingularRef_eq,
      evalHeap_pure, SingularRef.toPureExpr_singular, h]
  have hun_false : evalHeap σ h none none (unanimousExpr H_cond) = some (.bool false) := by
    have htargets : H_cond.targets =
        [.single (.singular "a"), .single (.singular "b")] := by
      simp [H_cond]
    rw [unanimousExpr_eq_conjAll, htargets]
    simp only [List.map_cons, List.map_nil, HeapExpr.conjAll_cons_cons,
      HeapExpr.conjAll_singleton, unanimousAtTarget_single]
    rw [evalHeap_and_eq, evalHeap_eq_eq, evalHeap_eq_eq]
    have hca := cpChorHeapConfined_eq_epChorHeap σ h (.singular "a") H_cond
    have hcb := cpChorHeapConfined_eq_epChorHeap σ h (.singular "b") H_cond
    simp only [RuntimeEndpoint.toSingularRef_singular] at hca hcb
    rw [hca, hcb, ha_ep, hb_ep, hglob]
    simp
  exact ⟨hwf, hinv_eval, ha_ep, hb_ep, hun_false⟩

/-- Sharp repair for `CpWhile`: replacing `unanimous(R_inv)` by `unanimous(H_cond)` (`cpWhile_eq`)
guarantees that whenever `unanimousExpr H_cond` holds, every participating singular endpoint `a`
agrees with the choreographic loop condition `cpChorHeap H_cond` on entry and exit. -/
theorem cpWhile_unanimous_cond_lockstep (σ : Store) (h : StratifiedHeap)
    (H_cond : ChorHeapExpr) (p : RuntimeEndpoint) (b : Bool)
    (hmem : EndpointTarget.single p.toSingularRef ∈ H_cond.targets)
    (hun : evalHeap σ h none none (unanimousExpr H_cond) = some (.bool true))
    (hglob : evalHeap σ h none none (cpChorHeap H_cond) = some (.bool b)) :
    evalHeap σ h none (some p) (epChorHeap p.toSingularRef H_cond) = some (.bool b) :=
  unanimous_implies_singular_ep_agrees σ h H_cond p b hmem hun hglob

/-! ## Note 2: `EpRange` Missing Bound-Variable Substitution `E[j := i]` (`main.tex:666-667`) -/

/-- Counterexample showing that the literal printed `EpRange` rule (`epChorHeapLiteral`,
`main.tex:666-667`, Fig. 4 `main.tex:932`) disagrees with `CpExprIndex` (`cpChorHeapConfined`,
`main.tex:523-524`) whenever the range body mentions the bound index `j`: for
`(\endpoint F[j := 0 .. 2]; j == 0)` at endpoint `F[1]` with ambient store `σ("j") = 0`,
`epChorHeapLiteral` evaluates to `true` whereas `cpChorHeapConfined` and the repaired `epChorHeap`
both evaluate to `false`. -/
theorem epRange_unsubstituted_mismatch :
    let σ : Store := fun _ => .int 0
    let h : StratifiedHeap := { fields := fun _ _ => .int 0, perms := diagPerm }
    let H : ChorHeapExpr :=
      .endpoint (.range "F" "j" (.intLit 0) (.intLit 2)) (.pure (.eq (.var "j") (.intLit 0)))
    let p : RuntimeEndpoint := .familyMember "F" 1
    h.WellFormed ∧
    evalHeap σ h none (some p) (epChorHeapLiteral (.famIdx "F" (.intLit 1)) H) =
      some (.bool true) ∧
    evalHeap σ h none (some p) (cpChorHeapConfined (.famIdx "F" (.intLit 1)) H) =
      some (.bool false) ∧
    evalHeap σ h none (some p) (epChorHeap (.famIdx "F" (.intLit 1)) H) =
      some (.bool false) ∧
    evalHeap σ h none (some p) (epChorHeapLiteral (.famIdx "F" (.intLit 1)) H) ≠
      evalHeap σ h none (some p) (cpChorHeapConfined (.famIdx "F" (.intLit 1)) H) := by
  intro σ h H p
  have hwf : h.WellFormed := by
    rw [StratifiedHeap.wellFormed_iff]
    exact diagPerm_wellFormed
  have hguard : evalHeap σ h none (some p)
      (HeapExpr.rangeGuard (.intLit 0) (.intLit 2) (.intLit 1)) =
      some (.bool true) := by
    rw [evalHeap_rangeGuard_intLit σ h none (some p) (.intLit 0) (.intLit 2) 1
      (evalPureInt_intLit σ 0) (evalPureInt_intLit σ 2)]
    simp
  have hlit : evalHeap σ h none (some p) (epChorHeapLiteral (.famIdx "F" (.intLit 1)) H) =
      some (.bool true) := by
    rw [epRangeLiteral_eq, evalHeap_imp_eq, hguard]
    simp [evalHeap_pure, evalPure_eq_eq, σ]
  have hrep : evalHeap σ h none (some p) (epChorHeap (.famIdx "F" (.intLit 1)) H) =
      some (.bool false) := by
    rw [epRange_eq, evalHeap_imp_eq, hguard]
    simp [evalHeap_pure, evalPure_eq_eq]
  have hcp : evalHeap σ h none (some p) (cpChorHeapConfined (.famIdx "F" (.intLit 1)) H) =
      some (.bool false) := by
    have heq := cpChorHeapConfined_eq_epChorHeap σ h p H
    simp only [RuntimeEndpoint.toSingularRef_familyMember, p] at heq
    have hraw : evalHeap σ h none (some p) (cpChorHeapConfined (.famIdx "F" (.intLit 1)) H) =
        evalHeap σ h none (some p) (epChorHeap (.famIdx "F" (.intLit 1)) H) := by
      rw [cpExprIndex_eq, epRange_eq, evalHeap_imp_eq, evalHeap_imp_eq, hguard]
      rw [evalHeap_confined_eq σ h none (some p) (.famIdx "F" (.intLit 1)) _
        (by rw [evalSingular_famIdx_eq_some_iff]; exact ⟨1, evalPureInt_intLit σ 1, rfl⟩)]
    rw [hraw, hrep]
  refine ⟨hwf, hlit, hcp, hrep, ?_⟩
  rw [hlit, hcp]
  simp

/-- Sharp repair for `EpRange`: adding the bound-variable substitution `E[j := i]` (`epRange_eq`)
restores exact semantic equivalence between `epChorHeap` and `cpChorHeapConfined` (`CpExprIndex`)
for all stores, heaps, and runtime endpoints. -/
theorem epRange_substituted_agrees (σ : Store) (h : StratifiedHeap) (F : FamilyName)
    (j : VarName) (lo hi : PureExpr) (E : HeapExpr) (k : ℤ) :
    evalHeap σ h none none
        (cpChorHeapConfined (.famIdx F (.intLit k)) (.endpoint (.range F j lo hi) E)) =
      evalHeap σ h none (some (.familyMember F k))
        (epChorHeap (.famIdx F (.intLit k)) (.endpoint (.range F j lo hi) E)) := by
  simpa only [RuntimeEndpoint.toSingularRef_familyMember] using
    cpChorHeapConfined_eq_epChorHeap σ h (.familyMember F k) (.endpoint (.range F j lo hi) E)

/-! ## Note 3: `EpCommSkip` Pairwise Distinctness vs. Prose (`main.tex:627, 948`) -/

/-- Witness showing that the printed `EpCommSkip` side condition requiring
`sort(α), sort(β), sort(r)` pairwise distinct (`main.tex:627`, Fig. 4 `main.tex:928`) is strictly
stronger than the prose (`main.tex:948`) and excludes unrelated endpoints `"b"` during a valid
self-family shift `F[j := 0 .. 2] -> F[j + 1]`. -/
theorem epCommSkip_pairwise_excludes_self_family :
    let α : EndpointTarget := .range "F" "j" (.intLit 0) (.intLit 2)
    let β : EndpointTarget := .single (.famIdx "F" (.add (.var "j") (.intLit 1)))
    let r : SingularRef := .singular "b"
    let msg : HeapExpr := .field (HeapExpr.ofSingularRef (.famIdx "F" (.var "j"))) "out"
    let dst : HeapExpr :=
      .field (HeapExpr.ofSingularRef (.famIdx "F" (.add (.var "j") (.intLit 1)))) "in"
    ¬ (α.sort ≠ β.sort ∧ α.sort ≠ r.sort ∧ β.sort ≠ r.sort) ∧
    (α.sort ≠ r.sort ∧ β.sort ≠ r.sort) ∧
    epStmt r (.communicate "L" .int (.heap (.base HeapExpr.trueExpr)) α msg β dst) = .skip := by
  intro α β r msg dst
  refine ⟨?_, ?_, ?_⟩
  · intro hpair
    exact hpair.1 (by simp [α, β])
  · exact ⟨by simp [α, r], by simp [β, r]⟩
  · exact epCommSkip_of_ne r "L" .int (.heap (.base HeapExpr.trueExpr)) α msg β dst
      (by simp [α, r]) (by simp [β, r])

/-- Sharp repair for `EpCommSkip`: requiring only `sort(α) ≠ sort(r) ∧ sort(β) ≠ sort(r)`
(matching the prose at `main.tex:948`) projects any communication cleanly to `.skip` at `r`,
including self-communications `sort(α) = sort(β) ≠ sort(r)`. -/
theorem epCommSkip_relaxed_sound (r : SingularRef) (label : CommLabel) (ty : PvlType)
    (inv : ChanResExpr) (α : EndpointTarget) (msg : HeapExpr) (β : EndpointTarget)
    (dst : HeapExpr) (hα : α.sort ≠ r.sort) (hβ : β.sort ≠ r.sort) :
    epStmt r (.communicate label ty inv α msg β dst) = .skip :=
  epCommSkip_of_ne r label ty inv α msg β dst hα hβ

/-! ## Note 4: `EpRangeReceive` Non-Bijective Injection Spurious Receive (`main.tex:556, 746`) -/

/-- Left-inverse helper `m ↦ m / 2` for the non-surjective injection `d(i) = i + i` on `[0, 2)`. -/
def halfLeftInv (_v : VarName) (_d : PureExpr) : PureExpr → Option PureExpr
  | .intLit m => some (.intLit (m / 2))
  | _ => none

/-- Counterexample showing that injectivity of `d` on `[lo, hi)` (`CpCommRange`, `main.tex:556`)
combined with a left inverse `d⁻¹` in `EpRangeReceive` (`main.tex:741-750`, guarded only by
`E_l <= d⁻¹(i) && d⁻¹(i) < E_h`) is insufficient to prevent spurious unmatched receives at
non-image endpoints:
for `d(i) = i + i` on `[0, 2)`, `d` is injective (and `injectivityAssertion` evaluates to `true`),
`halfLeftInv` is a left inverse on `[0, 2)` (`(k + k) / 2 = k`), no sender `k ∈ [0, 2)` sends to
`G[1]`, yet `EpRangeReceive` at `G[1]` evaluates its guard `0 <= 1 / 2 && 1 / 2 < 2` to `true`
and enters a `readChannel` on channel `("L", some 0)` (colliding with `G[0]`). -/
theorem epRangeReceive_nonbijective_spurious_receive :
    let σ : Store := fun _ => .int 0
    let h : StratifiedHeap := { fields := fun _ _ => .int 0, perms := diagPerm }
    let d : PureExpr := .add (.var "i") (.var "i")
    let dst : HeapExpr := .field (HeapExpr.ofSingularRef (.famIdx "G" d)) "g"
    h.WellFormed ∧
    evalHeap σ h none none (injectivityAssertion "i" "j" (.intLit 0) (.intLit 2) d) =
      some (.bool true) ∧
    (∀ k : ℤ, 0 ≤ k → k < 2 →
      ∃ dk dInv, evalPureInt (Function.update σ "i" (.int k)) d = some dk ∧
        halfLeftInv "i" d (.intLit dk) = some dInv ∧
        evalPureInt σ dInv = some k) ∧
    (∀ k : ℤ, 0 ≤ k → k < 2 →
      evalPureInt (Function.update σ "i" (.int k)) d ≠ some 1) ∧
    epCommReceive halfLeftInv (.famIdx "G" (.intLit 1)) "L"
        (.range "F" "i" (.intLit 0) (.intLit 2)) (.single (.famIdx "G" d)) dst =
      .ifStmt (HeapExpr.rangeGuard (.intLit 0) (.intLit 2) (.intLit 0))
        (.readChannel (.field (HeapExpr.ofSingularRef (.famIdx "G" (.intLit 1))) "g")
          "L" (some (.intLit 0)) (.famIdx "F" (.intLit 0)) (.famIdx "G" (.intLit 1)))
        .skip ∧
    evalHeap σ h none (some (.familyMember "G" 1))
        (HeapExpr.rangeGuard (.intLit 0) (.intLit 2) (.intLit 0)) = some (.bool true) ∧
    invertIndexExpr "i" d (.intLit 1) = none := by
  intro σ h d dst
  have hwf : h.WellFormed := by
    rw [StratifiedHeap.wellFormed_iff]
    exact diagPerm_wellFormed
  have htot : ∀ k : ℤ, 0 ≤ k → k < 2 →
      ∃ dk, evalPureInt (Function.update σ "i" (.int k)) d = some dk := by
    intro k _ _
    refine ⟨k + k, ?_⟩
    simp [d, evalPureInt_eq_some_iff, evalPure_add_eq]
  have hinj_eval : evalHeap σ h none none
      (injectivityAssertion "i" "j" (.intLit 0) (.intLit 2) d) = some (.bool true) := by
    rw [injectivityAssertion_iff σ h "i" "j" (.intLit 0) (.intLit 2) d 0 2
      (by decide) (evalPureInt_intLit σ 0) (evalPureInt_intLit σ 2)
      (by simp) (by simp) (by simp [d]) htot]
    intro k₁ k₂ d₁ d₂ _ _ _ _ hd₁ hd₂ hdeq
    simp only [d, evalPureInt_eq_some_iff, evalPure_add_eq, evalPure_var,
      Function.update_self, Option.some.injEq, Val.int.injEq] at hd₁ hd₂
    omega
  have hleft_inv : ∀ k : ℤ, 0 ≤ k → k < 2 →
      ∃ dk dInv, evalPureInt (Function.update σ "i" (.int k)) d = some dk ∧
        halfLeftInv "i" d (.intLit dk) = some dInv ∧
        evalPureInt σ dInv = some k := by
    intro k _ _
    refine ⟨k + k, .intLit ((k + k) / 2), ?_, rfl, ?_⟩
    · simp [d, evalPureInt_eq_some_iff, evalPure_add_eq]
    · rw [evalPureInt_intLit, Option.some.injEq]
      omega
  have hno_sender : ∀ k : ℤ, 0 ≤ k → k < 2 →
      evalPureInt (Function.update σ "i" (.int k)) d ≠ some 1 := by
    intro k _ _ h1
    simp only [d, evalPureInt_eq_some_iff, evalPure_add_eq, evalPure_var,
      Function.update_self, Option.some.injEq, Val.int.injEq] at h1
    omega
  have hrecv : epCommReceive halfLeftInv (.famIdx "G" (.intLit 1)) "L"
      (.range "F" "i" (.intLit 0) (.intLit 2)) (.single (.famIdx "G" d)) dst =
      .ifStmt (HeapExpr.rangeGuard (.intLit 0) (.intLit 2) (.intLit 0))
        (.readChannel (.field (HeapExpr.ofSingularRef (.famIdx "G" (.intLit 1))) "g")
          "L" (some (.intLit 0)) (.famIdx "F" (.intLit 0)) (.famIdx "G" (.intLit 1)))
        .skip := by
    have hinv1 : halfLeftInv "i" d (.intLit 1) = some (.intLit 0) := by
      simp [halfLeftInv]
    exact epRangeReceive_eq halfLeftInv "L" "F" "G" "i" (.intLit 0) (.intLit 2)
      (.intLit 1) d (.intLit 0) "g" hinv1
  have hguard : evalHeap σ h none (some (.familyMember "G" 1))
      (HeapExpr.rangeGuard (.intLit 0) (.intLit 2) (.intLit 0)) = some (.bool true) := by
    rw [evalHeap_rangeGuard_intLit σ h none (some (.familyMember "G" 1))
      (.intLit 0) (.intLit 2) 0 (evalPureInt_intLit σ 0) (evalPureInt_intLit σ 2)]
    simp
  have hreject : invertIndexExpr "i" d (.intLit 1) = none := by
    cases hinv : invertIndexExpr "i" d (.intLit 1) with
    | none => rfl
    | some dInv =>
        exfalso
        rcases invertIndexExpr_eq_some_cases hinv with
          ⟨hd, _⟩ | ⟨c, hnot, hd, _⟩ | ⟨c, hnot, hd, _⟩ |
          ⟨c, _, hd, _⟩ | ⟨c, _, hd, _⟩
        · simp [d] at hd
        · simp only [d, PureExpr.add.injEq] at hd
          rcases hd with ⟨_, rfl⟩
          exact hnot (by simp)
        · simp only [d, PureExpr.add.injEq] at hd
          rcases hd with ⟨rfl, _⟩
          exact hnot (by simp)
        · simp [d] at hd
        · simp [d] at hd
  exact ⟨hwf, hinj_eval, hleft_inv, hno_sender, hrecv, hguard, hreject⟩

/-- Sharp repair for `EpRangeReceive`: under VeyMont's pattern-matching two-sided inverter
`invertIndexExpr` (`main.tex:960`), receiver `G[m]` activates its channel receive for index `k`
if and only if `d(k) = m` and `k ∈ [l, u)`, ruling out all spurious receives at non-image
endpoints. -/
theorem epRangeReceive_bijective_inverter_sound (σ : Store) (i : VarName) (d dInv : PureExpr)
    (l u k m : ℤ) (hinv : invertIndexExpr i d (.intLit m) = some dInv) :
    (evalPureInt σ dInv = some k ∧ l ≤ k ∧ k < u) ↔
      (evalPureInt (Function.update σ i (.int k)) d = some m ∧ l ≤ k ∧ k < u) := by
  rw [invertIndexExpr_sound σ i d dInv k m hinv]

end Papers.arxiv_2502_15382
