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

public import Papers.arxiv_2502_15382.Syntax

/-!
# Choreographic Projection Rules

Formalizes Section 3 (`app:cp`, Figure 3, `main.tex:414-568, 871-916`) of
*Verified Parameterized Choreographies Technical Report* (`arXiv:2502.15382`) by Robert Rubbens,
Petra van den Bos, and Marieke Huisman.

## Main definitions

- `cpChorHeap`, `cpChorHeapConfined`: choreographic expression projection (`CpExpr`, `CpExprSkip`,
  `CpExprRange`, `CpExprIndex`).
- `cpChorRes`, `cpChorResConfined`: choreographic resource projection.
- `unanimousExpr`, `unanimousResExpr`: concrete branch-unanimity encoding using confined memory
  mode (`CpExprIndex`, `main.tex:903, 911`).
- `injectivityAssertion`: injectivity assertion emitted by `CpCommRange` (`main.tex:556`).
- `cpStmt`: full choreographic statement projection implementing all 11 rules of Figure 3
  (`CpExpr`, `CpExprSkip`, `CpAssign`, `CpIf`, `CpWhile`, `CpMethodCall`, `CpComm`,
  `CpExprRange`, `CpExprIndex`, `CpMethodCallRange`, `CpCommRange`), plus `cpWhileLiteral`
  matching the literal printed `CpWhile` rule (`main.tex:451`).

## Main results

- 1-to-1 structural equation theorems for all 11 rules of Figure 3: `cpExpr_eq`, `cpExprSkip_eq`,
  `cpAssign_eq`, `cpIf_eq`, `cpWhile_eq`, `cpWhileLiteral_eq`, `cpMethodCall_eq`, `cpComm_eq`,
  `cpExprRange_eq`, `cpExprIndex_eq`, `cpMethodCallRange_eq`, `cpCommRange_eq`.
-/

public section

namespace Papers.arxiv_2502_15382

/-! ## Choreographic Expression and Resource Projection -/

/-- Unconfined choreographic projection `⦃H_chor⦄` for choreographic heap expressions
(rules `CpExpr` `main.tex:415` and `CpExprRange` `main.tex:509`). -/
def cpChorHeap : ChorHeapExpr → HeapExpr
  | .endpoint (.single r) expr => .confined r expr
  | .endpoint (.range F i lo hi) expr =>
      .forallRange i lo hi (.confined (.famIdx F (.var i)) expr)
  | .and h₁ h₂ => .and (cpChorHeap h₁) (cpChorHeap h₂)

/-- Rule `CpExpr`: `⦃(\endpoint r; E)⦄ = ⦃E⦄_r` (`main.tex:415-418`). -/
@[simp]
theorem cpExpr_eq (r : SingularRef) (E : HeapExpr) :
    cpChorHeap (.endpoint (.single r) E) = .confined r E := by
  rw [cpChorHeap]

/-- Rule `CpExprRange`:
`⦃(\endpoint F[i := E_l .. E_h]; E)⦄ = (\forall int i = E_l .. E_h; ⦃E⦄_{F[i]})`
(`main.tex:508-517`). -/
@[simp]
theorem cpExprRange_eq (F : FamilyName) (i : VarName) (lo hi : PureExpr) (E : HeapExpr) :
    cpChorHeap (.endpoint (.range F i lo hi) E) =
      .forallRange i lo hi (.confined (.famIdx F (.var i)) E) := by
  rw [cpChorHeap]

/-- Conjunction homomorphism for unconfined choreographic expression projection. -/
@[simp]
theorem cpChorHeap_and (h₁ h₂ : ChorHeapExpr) :
    cpChorHeap (.and h₁ h₂) = .and (cpChorHeap h₁) (cpChorHeap h₂) := by
  rw [cpChorHeap]

/-- Confined choreographic projection `⦃H_chor⦄_r` under confinement target `r`
(rules `CpExprSkip` `main.tex:421` and `CpExprIndex` `main.tex:520`). -/
def cpChorHeapConfined (r : SingularRef) : ChorHeapExpr → HeapExpr
  | .endpoint α expr =>
      if α.sort ≠ r.sort then
        HeapExpr.trueExpr
      else
        match α, r with
        | .single (.singular _), .singular e => .confined (.singular e) expr
        | .single (.famIdx _ idx), .famIdx F i =>
            .imp (.pure (.eq i idx)) (.confined (.famIdx F i) expr)
        | .range _ j lo hi, .famIdx F i =>
            .imp (HeapExpr.rangeGuard lo hi i)
              (.confined (.famIdx F i) (expr.substVar j i))
        | _, _ => HeapExpr.trueExpr
  | .and h₁ h₂ => .and (cpChorHeapConfined r h₁) (cpChorHeapConfined r h₂)

/-- Rule `CpExprSkip`: `⦃(\endpoint α; E)⦄_r = true` when `sort(α) ≠ sort(r)`
(`main.tex:420-427`). -/
theorem cpExprSkip_eq (α : EndpointTarget) (r : SingularRef) (E : HeapExpr)
    (hne : α.sort ≠ r.sort) :
    cpChorHeapConfined r (.endpoint α E) = HeapExpr.trueExpr := by
  simp [cpChorHeapConfined, hne]

/-- Confined projection of a singular endpoint expression at the matching singular endpoint `e`. -/
@[simp]
theorem cpChorHeapConfined_singular_self (e : EndpointName) (E : HeapExpr) :
    cpChorHeapConfined (.singular e) (.endpoint (.single (.singular e)) E) =
      .confined (.singular e) E := by
  simp [cpChorHeapConfined]

/-- Confined projection of an indexed endpoint expression `(\endpoint F[E_k]; E)` at `F[i]`. -/
@[simp]
theorem cpChorHeapConfined_famIdx_same (F : FamilyName) (i idx : PureExpr) (E : HeapExpr) :
    cpChorHeapConfined (.famIdx F i) (.endpoint (.single (.famIdx F idx)) E) =
      .imp (.pure (.eq i idx)) (.confined (.famIdx F i) E) := by
  simp [cpChorHeapConfined]

/-- Rule `CpExprIndex`:
`⦃(\endpoint F[j := E_l .. E_h]; E(j))⦄_{F[i]} = E_l <= i && i < E_h ==> ⦃E(i)⦄_{F[i]}`
(`main.tex:519-528`). -/
@[simp]
theorem cpExprIndex_eq (F : FamilyName) (j : VarName) (lo hi i : PureExpr) (E : HeapExpr) :
    cpChorHeapConfined (.famIdx F i) (.endpoint (.range F j lo hi) E) =
      .imp (HeapExpr.rangeGuard lo hi i) (.confined (.famIdx F i) (E.substVar j i)) := by
  simp [cpChorHeapConfined]

/-- Conjunction homomorphism for confined choreographic expression projection. -/
@[simp]
theorem cpChorHeapConfined_and (r : SingularRef) (h₁ h₂ : ChorHeapExpr) :
    cpChorHeapConfined r (.and h₁ h₂) =
      .and (cpChorHeapConfined r h₁) (cpChorHeapConfined r h₂) := by
  rw [cpChorHeapConfined]

/-- Unconfined choreographic projection `⦃R_chor⦄` for choreographic resource expressions
(including `\chor` expressions retained in choreographic projection, `main.tex:844`). -/
def cpChorRes : ChorResExpr → ResExpr
  | .endpoint (.single r) res => .confined r res
  | .endpoint (.range F i lo hi) res =>
      .qp i lo hi (.confined (.famIdx F (.var i)) res)
  | .and r₁ r₂ => .star (cpChorRes r₁) (cpChorRes r₂)
  | .chor res => res

/-- Confined choreographic projection `⦃R_chor⦄_r` for choreographic resource expressions. -/
def cpChorResConfined (r : SingularRef) : ChorResExpr → ResExpr
  | .endpoint α res =>
      if α.sort ≠ r.sort then
        ResExpr.trueRes
      else
        match α, r with
        | .single (.singular _), .singular e => .confined (.singular e) res
        | .single (.famIdx _ idx), .famIdx F i =>
            .imp (.pure (.eq i idx)) (.confined (.famIdx F i) res)
        | .range _ j lo hi, .famIdx F i =>
            .imp (HeapExpr.rangeGuard lo hi i)
              (.confined (.famIdx F i) (res.substVar j i))
        | _, _ => ResExpr.trueRes
  | .and r₁ r₂ => .star (cpChorResConfined r r₁) (cpChorResConfined r r₂)
  | .chor _ => ResExpr.trueRes

/-- Unconfined choreographic resource projection preserves `\chor` expressions (`main.tex:844`). -/
@[simp]
theorem cpChorRes_chor (res : ResExpr) : cpChorRes (.chor res) = res := by
  rw [cpChorRes]

/-! ## Branch Unanimity (`unanimous`, `main.tex:439, 451, 903, 911`) -/

/-- Collect all endpoint targets occurring in a choreographic heap expression. -/
def ChorHeapExpr.targets : ChorHeapExpr → List EndpointTarget
  | .endpoint α _ => [α]
  | .and h₁ h₂ => h₁.targets ++ h₂.targets

/-- Targets of a single endpoint expression `(\endpoint α; E)` form `[α]`. -/
@[simp]
theorem ChorHeapExpr.targets_endpoint (α : EndpointTarget) (E : HeapExpr) :
    (ChorHeapExpr.endpoint α E).targets = [α] := by
  rw [ChorHeapExpr.targets]

/-- Targets of a conjunction `h₁ && h₂` concatenate the targets of `h₁` and `h₂`. -/
@[simp]
theorem ChorHeapExpr.targets_and (h₁ h₂ : ChorHeapExpr) :
    (ChorHeapExpr.and h₁ h₂).targets = h₁.targets ++ h₂.targets := by
  rw [ChorHeapExpr.targets]

/-- Collect all endpoint targets occurring in a choreographic resource expression. -/
def ChorResExpr.targets : ChorResExpr → List EndpointTarget
  | .endpoint α _ => [α]
  | .and r₁ r₂ => r₁.targets ++ r₂.targets
  | .chor _ => []

/-- Unanimity check for a single endpoint target `α` against the global projection `⦃H⦄`,
using confined projection `cpChorHeapConfined` (`CpExprIndex`, `main.tex:911`). -/
def unanimousAtTarget (H : ChorHeapExpr) : EndpointTarget → HeapExpr
  | .single r => .eq (cpChorHeapConfined r H) (cpChorHeap H)
  | .range F i lo hi =>
      .forallRange i lo hi
        (.eq (cpChorHeapConfined (.famIdx F (.var i)) H) (cpChorHeap H))

/-- Unanimity check at a singular target `r` compares `⦃H⦄_r` with `⦃H⦄`. -/
@[simp]
theorem unanimousAtTarget_single (H : ChorHeapExpr) (r : SingularRef) :
    unanimousAtTarget H (.single r) = .eq (cpChorHeapConfined r H) (cpChorHeap H) := by
  rw [unanimousAtTarget]

/-- Unanimity check at a range target `F[i := lo .. hi]` quantifies `⦃H⦄_{F[i]} == ⦃H⦄`. -/
@[simp]
theorem unanimousAtTarget_range (H : ChorHeapExpr) (F : FamilyName) (i : VarName)
    (lo hi : PureExpr) :
    unanimousAtTarget H (.range F i lo hi) =
      .forallRange i lo hi (.eq (cpChorHeapConfined (.famIdx F (.var i)) H) (cpChorHeap H)) := by
  rw [unanimousAtTarget]

/-- Conjunction of a list of heap expressions (`true` on empty list). -/
def HeapExpr.conjAll : List HeapExpr → HeapExpr
  | [] => HeapExpr.trueExpr
  | [h] => h
  | h :: tl => .and h (HeapExpr.conjAll tl)

/-- `conjAll []` is `true`. -/
@[simp]
theorem HeapExpr.conjAll_nil : HeapExpr.conjAll [] = HeapExpr.trueExpr := by
  rw [HeapExpr.conjAll]

/-- `conjAll [h]` is `h`. -/
@[simp]
theorem HeapExpr.conjAll_singleton (h : HeapExpr) : HeapExpr.conjAll [h] = h := by
  rw [HeapExpr.conjAll]

/-- `conjAll (h₁ :: h₂ :: tl)` is `h₁ && conjAll (h₂ :: tl)`. -/
@[simp]
theorem HeapExpr.conjAll_cons_cons (h₁ h₂ : HeapExpr) (tl : List HeapExpr) :
    HeapExpr.conjAll (h₁ :: h₂ :: tl) = .and h₁ (HeapExpr.conjAll (h₂ :: tl)) := by
  simp [HeapExpr.conjAll]

/-- Concrete PVL encoding of `unanimous(H)` asserting that every participating endpoint in `H`
evaluates its confined projection `⦃H⦄_r` identically to `⦃H⦄` (`main.tex:439, 903, 911`). -/
def unanimousExpr (H : ChorHeapExpr) : HeapExpr :=
  HeapExpr.conjAll (H.targets.map (unanimousAtTarget H))

/-- Characterization of `unanimousExpr H` as `conjAll` over target checks. -/
theorem unanimousExpr_eq_conjAll (H : ChorHeapExpr) :
    unanimousExpr H = HeapExpr.conjAll (H.targets.map (unanimousAtTarget H)) := by
  rw [unanimousExpr]

/-- Extract the underlying boolean heap component of a `ChorResExpr` (dropping `Perm` / predicates)
for expressing the literal printed `unanimous(R_inv)` in `CpWhile` (`main.tex:451`). -/
def ResExpr.toBoolHeap : ResExpr → HeapExpr
  | .heap h => h
  | .perm _ _ _ => HeapExpr.trueExpr
  | .star r₁ r₂ => .and r₁.toBoolHeap r₂.toBoolHeap
  | .pred _ _ => HeapExpr.trueExpr
  | .imp cond body => .imp cond body.toBoolHeap
  | .qp v lo hi body => .forallRange v lo hi body.toBoolHeap
  | .confined owner res => .confined owner res.toBoolHeap

/-- Extract the underlying choreographic heap expression from a `ChorResExpr`. -/
def ChorResExpr.toChorHeap : ChorResExpr → Option ChorHeapExpr
  | .endpoint α res => some (.endpoint α res.toBoolHeap)
  | .and r₁ r₂ =>
      match r₁.toChorHeap, r₂.toChorHeap with
      | some h₁, some h₂ => some (.and h₁ h₂)
      | some h₁, none => some h₁
      | none, some h₂ => some h₂
      | none, none => none
  | .chor _ => none

/-- `toBoolHeap` on a heap assertion returns the heap expression unchanged. -/
@[simp]
theorem ResExpr.toBoolHeap_heap (h : HeapExpr) : (ResExpr.heap h).toBoolHeap = h := by
  rw [ResExpr.toBoolHeap]

/-- `toChorHeap` on an endpoint resource extracts its boolean heap component. -/
@[simp]
theorem ChorResExpr.toChorHeap_endpoint (α : EndpointTarget) (res : ResExpr) :
    (ChorResExpr.endpoint α res).toChorHeap = some (.endpoint α res.toBoolHeap) := by
  rw [ChorResExpr.toChorHeap]

/-- `toChorHeap` on a conjunction of two endpoint resources combines them. -/
@[simp]
theorem ChorResExpr.toChorHeap_and_some (r₁ r₂ : ChorResExpr) {h₁ h₂ : ChorHeapExpr}
    (hr₁ : r₁.toChorHeap = some h₁) (hr₂ : r₂.toChorHeap = some h₂) :
    (ChorResExpr.and r₁ r₂).toChorHeap = some (.and h₁ h₂) := by
  rw [ChorResExpr.toChorHeap, hr₁, hr₂]

/-- Concrete PVL encoding of `unanimous(R_inv)` as printed in `CpWhile` (`main.tex:451`). -/
def unanimousResExpr (R : ChorResExpr) : HeapExpr :=
  match R.toChorHeap with
  | some H => unanimousExpr H
  | none => HeapExpr.trueExpr

/-- When `R.toChorHeap = some H`, `unanimousResExpr R = unanimousExpr H`. -/
theorem unanimousResExpr_eq_of_some {R : ChorResExpr} {H : ChorHeapExpr}
    (hR : R.toChorHeap = some H) :
    unanimousResExpr R = unanimousExpr H := by
  rw [unanimousResExpr, hR]

/-! ## Injectivity Assertion and Statement Choreographic Projection -/

/-- Default temporary variable name `v` used in `CpComm` and `CpCommRange`
(`main.tex:483, 561`). -/
def cpMsgVar : VarName := "__msg"

/-- Injectivity assertion emitted by `CpCommRange` (`main.tex:556`):
`(\forall int i = E_l .. E_h; \forall int j = E_l .. E_h; d(i) == d(j) ==> i == j)`. -/
def injectivityAssertion (i j : VarName) (lo hi d : PureExpr) : HeapExpr :=
  .forallRange i lo hi
    (.forallRange j lo hi
      (.pure (.imp (.eq d (d.substVar i (.var j))) (.eq (.var i) (.var j)))))

/-- Unfolding characterization of `injectivityAssertion`. -/
theorem injectivityAssertion_eq (i j : VarName) (lo hi d : PureExpr) :
    injectivityAssertion i j lo hi d =
      .forallRange i lo hi
        (.forallRange j lo hi
          (.pure (.imp (.eq d (d.substVar i (.var j))) (.eq (.var i) (.var j))))) := by
  rw [injectivityAssertion]

/-- Helper recognizing a family-indexed field expression `F[idx].fld` in either `HeapExpr.famIdx`
or `HeapExpr.pure (PureExpr.famIdx ...)` form. -/
def matchFamField (h : HeapExpr) : Option (FamilyName × PureExpr × FieldName) :=
  match h with
  | .field (.famIdx F (.pure idx)) fld => some (F, idx, fld)
  | .field (.pure (.famIdx F idx)) fld => some (F, idx, fld)
  | _ => none

/-- `matchFamField` extracts `(F, idx, fld)` from `F[idx].fld` in pure-indexed form. -/
@[simp]
theorem matchFamField_pure_famIdx (F : FamilyName) (idx : PureExpr) (fld : FieldName) :
    matchFamField (.field (.pure (.famIdx F idx)) fld) = some (F, idx, fld) := by
  rw [matchFamField]

/-- `matchFamField` extracts `(F, idx, fld)` from `F[idx].fld` in heap-indexed form. -/
@[simp]
theorem matchFamField_heap_famIdx (F : FamilyName) (idx : PureExpr) (fld : FieldName) :
    matchFamField (.field (.famIdx F (.pure idx)) fld) = some (F, idx, fld) := by
  rw [matchFamField]

/-- Helper recognizing a family-indexed receiver `F[idx]` in either `HeapExpr.famIdx` or
`HeapExpr.pure (PureExpr.famIdx ...)` form. -/
def matchFamRef (h : HeapExpr) : Option (FamilyName × PureExpr) :=
  match h with
  | .famIdx F (.pure idx) => some (F, idx)
  | .pure (.famIdx F idx) => some (F, idx)
  | _ => none

/-- Choreographic projection of a single communication (`CpComm`, `main.tex:473-490`):
`{ T v = ⦃H_msg⦄_r; exhale ⦃R_I(v, r, p)⦄_r; inhale ⦃R_I(v, r, p)⦄_p; ⦃H_dst⦄_p = v; }`. -/
def cpCommBody (msgType : PvlType) (inv : ChanResExpr)
    (r : SingularRef) (msg : HeapExpr) (p : SingularRef) (dst : HeapExpr) : Stmt :=
  let vExpr := HeapExpr.pure (.var cpMsgVar)
  let instInv := inv.instantiate vExpr r p
  .seq (.varDecl msgType cpMsgVar (.confined r msg))
    (.seq (.exhale (.confined r instInv))
      (.seq (.inhale (.confined p instInv))
        (.assign (.confined p dst) vExpr)))

/-- Choreographic projection of a parameterized range communication (`CpCommRange`,
`main.tex:546-568`), parameterized by the positive read permission fraction `eps`. -/
def cpCommRangeStmt (eps : ℚ) (msgType : PvlType) (inv : ChanResExpr)
    (F : FamilyName) (i : VarName) (lo hi : PureExpr) (f : FieldName)
    (G : FamilyName) (d : PureExpr) (g : FieldName) : Stmt :=
  let j := i ++ "'"
  let fi := SingularRef.famIdx F (.var i)
  let gdi := SingularRef.famIdx G d
  let fiHeap := HeapExpr.ofSingularRef fi
  let gdiHeap := HeapExpr.ofSingularRef gdi
  let srcExpr := HeapExpr.field fiHeap f
  let dstExpr := HeapExpr.field gdiHeap g
  let ctx := ResExpr.star
    (.confined fi (.perm fiHeap f (.pure (.fracLit eps))))
    (.confined gdi (.perm gdiHeap g (.pure (.fracLit 1))))
  let req := ResExpr.confined fi (inv.instantiate srcExpr fi gdi)
  let ens := ResExpr.confined gdi (inv.instantiate dstExpr fi gdi)
  .seq (.assertStmt (injectivityAssertion i j lo hi d))
    (.parBlock (ResContract.withContext ctx req ens) i (.pure lo) (.pure hi)
      (cpCommBody msgType inv fi srcExpr gdi dstExpr))

/-- Choreographic statement projection `⦃S_chor⦄` implementing all statement rules of Figure 3
(`CpAssign`, `CpIf`, `CpWhile`, `CpMethodCall`, `CpComm`, `CpMethodCallRange`, `CpCommRange`;
`main.tex:871-916`).

For `whileStmt`, this uses the sound deadlock-freedom check `unanimous(H_cond)` in the loop
invariant; see `cpWhileLiteral` for the literal printed `unanimous(R_inv)` form (`main.tex:451`).
-/
def cpStmt (env : ContractEnv) (eps : ℚ) : ChorStmt → Stmt
  | .skip => .skip
  | .seq s₁ s₂ => .seq (cpStmt env eps s₁) (cpStmt env eps s₂)
  | .assertStmt res => .assertStmt (cpChorRes res).toBoolHeap
  | .ifStmt cond sTrue sFalse =>
      .seq (.assertStmt (unanimousExpr cond))
        (.ifStmt (cpChorHeap cond) (cpStmt env eps sTrue) (cpStmt env eps sFalse))
  | .whileStmt inv cond body =>
      .whileStmt (.star (.heap (unanimousExpr cond)) (cpChorRes inv))
        (cpChorHeap cond) (cpStmt env eps body)
  | .endpointStmt (.single r) (.assign loc rhs) =>
      .assign (.confined r loc) (.confined r rhs)
  | .endpointStmt (.single r) (.methodCall obj m args) =>
      .confinedMethodCall r obj m args
  | .endpointStmt (.range F i lo hi) (.methodCall obj m args) =>
      let fi := SingularRef.famIdx F (.var i)
      let fiHeap := HeapExpr.ofSingularRef fi
      match matchFamRef obj with
      | some (F', .var i') =>
          if F' = F ∧ i' = i then
            .parBlock
              ⟨.confined fi (env.preMethod m fiHeap), .confined fi (env.postMethod m fiHeap)⟩
              i (.pure lo) (.pure hi)
              (.confinedMethodCall fi fiHeap m args)
          else
            .skip
      | _ => .skip
  | .endpointStmt (.range _ _ _ _) (.assign _ _) =>
      -- Section 3 (`main.tex:901`): no parameterized assignment rule exists.
      .skip
  | .communicate _ msgType inv (.single r) msg (.single p) dst =>
      cpCommBody msgType inv r msg p dst
  | .communicate _ msgType inv (.range F i lo hi) msg (.single (.famIdx G d)) dst =>
      match matchFamField msg, matchFamField dst with
      | some (F', .var i', f), some (G', d', g) =>
          if F' = F ∧ i' = i ∧ G' = G ∧ d' = d then
            cpCommRangeStmt eps msgType inv F i lo hi f G d g
          else
            .skip
      | _, _ => .skip
  | .communicate _ _ _ _ _ _ _ => .skip

/-- Exact printed form of `CpWhile` from `main.tex:450-452` (placing `unanimous(R_inv)` rather than
`unanimous(H_cond)` in the loop invariant). -/
def cpWhileLiteral (env : ContractEnv) (eps : ℚ)
    (inv : ChorResExpr) (cond : ChorHeapExpr) (body : ChorStmt) : Stmt :=
  .whileStmt (.star (.heap (unanimousResExpr inv)) (cpChorRes inv))
    (cpChorHeap cond) (cpStmt env eps body)

/-! ## Exact 1-to-1 Rule Equations for Figure 3 (`main.tex:873-891`) -/

/-- Rule `CpAssign`: `⦃r: H_loc := H_v;⦄ = ⦃H_loc⦄_r = ⦃H_v⦄_r;` (`main.tex:429-433`). -/
@[simp]
theorem cpAssign_eq (env : ContractEnv) (eps : ℚ) (r : SingularRef) (loc rhs : HeapExpr) :
    cpStmt env eps (.endpointStmt (.single r) (.assign loc rhs)) =
      .assign (.confined r loc) (.confined r rhs) := by
  rw [cpStmt]

/-- Rule `CpIf`:
`⦃if (H) S_true S_false⦄ = { assert unanimous(H); if (⦃H⦄) ⦃S_true⦄ ⦃S_false⦄ }`
(`main.tex:435-444`). -/
@[simp]
theorem cpIf_eq (env : ContractEnv) (eps : ℚ)
    (H : ChorHeapExpr) (sTrue sFalse : ChorStmt) :
    cpStmt env eps (.ifStmt H sTrue sFalse) =
      .seq (.assertStmt (unanimousExpr H))
        (.ifStmt (cpChorHeap H) (cpStmt env eps sTrue) (cpStmt env eps sFalse)) := by
  rw [cpStmt]

/-- Rule `CpWhile` (repaired with `unanimous(H_cond)`):
`⦃loop_invariant R_inv; while (H_cond) S⦄ =`
`loop_invariant unanimous(H_cond) ** ⦃R_inv⦄; while (⦃H_cond⦄) ⦃S⦄` (`main.tex:446-456`). -/
@[simp]
theorem cpWhile_eq (env : ContractEnv) (eps : ℚ)
    (inv : ChorResExpr) (cond : ChorHeapExpr) (body : ChorStmt) :
    cpStmt env eps (.whileStmt inv cond body) =
      .whileStmt (.star (.heap (unanimousExpr cond)) (cpChorRes inv))
        (cpChorHeap cond) (cpStmt env eps body) := by
  rw [cpStmt]

/-- Literal printed rule `CpWhile` (`main.tex:450-452`). -/
theorem cpWhileLiteral_eq (env : ContractEnv) (eps : ℚ)
    (inv : ChorResExpr) (cond : ChorHeapExpr) (body : ChorStmt) :
    cpWhileLiteral env eps inv cond body =
      .whileStmt (.star (.heap (unanimousResExpr inv)) (cpChorRes inv))
        (cpChorHeap cond) (cpStmt env eps body) := by
  rw [cpWhileLiteral]

/-- Rule `CpMethodCall`: `⦃endpoint r: H.m();⦄ = ⦃H⦄_r.⦃m()⦄_r;` (`main.tex:458-471`). -/
@[simp]
theorem cpMethodCall_eq (env : ContractEnv) (eps : ℚ) (r : SingularRef)
    (obj : HeapExpr) (m : MethodName) (args : List HeapExpr) :
    cpStmt env eps (.endpointStmt (.single r) (.methodCall obj m args)) =
      .confinedMethodCall r obj m args := by
  rw [cpStmt]

/-- Rule `CpComm`:
`⦃channel_invariant R_I; communicate r: H_msg -> p: H_dst;⦄ =`
`{ T v = ⦃H_msg⦄_r; exhale ⦃R_I(v, r, p)⦄_r; inhale ⦃R_I(v, r, p)⦄_p; ⦃H_dst⦄_p = v; }`
(`main.tex:473-490`). -/
@[simp]
theorem cpComm_eq (env : ContractEnv) (eps : ℚ) (label : CommLabel) (msgType : PvlType)
    (inv : ChanResExpr) (r : SingularRef) (msg : HeapExpr) (p : SingularRef) (dst : HeapExpr) :
    cpStmt env eps (.communicate label msgType inv (.single r) msg (.single p) dst) =
      cpCommBody msgType inv r msg p dst := by
  rw [cpStmt]

/-- Rule `CpMethodCallRange`:
`⦃endpoint F[i := E_l .. E_h]: F[i].m();⦄ = par (int i = E_l .. E_h)`
`requires ⦃pre(m, F[i])⦄_{F[i]}; ensures ⦃post(m, F[i])⦄_{F[i]}; { ⦃endpoint F[i]: F[i].m();⦄ }`
(`main.tex:530-544`). -/
theorem cpMethodCallRange_eq (env : ContractEnv) (eps : ℚ)
    (F : FamilyName) (i : VarName) (lo hi : PureExpr) (m : MethodName) (args : List HeapExpr) :
    let fi := SingularRef.famIdx F (.var i)
    let fiHeap := HeapExpr.ofSingularRef fi
    cpStmt env eps (.endpointStmt (.range F i lo hi) (.methodCall fiHeap m args)) =
      .parBlock
        ⟨.confined fi (env.preMethod m fiHeap), .confined fi (env.postMethod m fiHeap)⟩
        i (.pure lo) (.pure hi)
        (cpStmt env eps (.endpointStmt (.single fi) (.methodCall fiHeap m args))) := by
  simp only [cpMethodCall_eq]
  simp [cpStmt, matchFamRef, HeapExpr.ofSingularRef_eq]

/-- Rule `CpCommRange`:
`⦃channel_invariant R_I; communicate F[i := E_l .. E_h]: F[i].f -> G[d(i)]: G[d(i)].g;⦄`
emits the injectivity assertion followed by the parallel transfer block (`main.tex:546-568`). -/
theorem cpCommRange_eq (env : ContractEnv) (eps : ℚ) (label : CommLabel) (msgType : PvlType)
    (inv : ChanResExpr) (F : FamilyName) (i : VarName) (lo hi : PureExpr) (f : FieldName)
    (G : FamilyName) (d : PureExpr) (g : FieldName) :
    let src := HeapExpr.field (HeapExpr.ofSingularRef (.famIdx F (.var i))) f
    let dst := HeapExpr.field (HeapExpr.ofSingularRef (.famIdx G d)) g
    cpStmt env eps
      (.communicate label msgType inv (.range F i lo hi) src (.single (.famIdx G d)) dst) =
      cpCommRangeStmt eps msgType inv F i lo hi f G d g := by
  simp [cpStmt, matchFamField, HeapExpr.ofSingularRef_eq]

end Papers.arxiv_2502_15382
