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
public import Papers.arxiv_2502_15382.ChorProjection

/-!
# Endpoint Projection Rules

Formalizes Section 4 (`app:ep`, Figure 4, `main.tex:570-751, 917-961`) of
*Verified Parameterized Choreographies Technical Report* (`arXiv:2502.15382`) by Robert Rubbens,
Petra van den Bos, and Marieke Huisman.

## Main definitions

- `epChorHeap`, `epChorHeapLiteral`, `epChorRes`: endpoint projection `⟦E⟧_r` / `⟦R⟧_r` of
  choreographic expressions and resources (`EpExpr`, `EpExprSkip`, `EpExprIndex`, `EpRange`,
  `EpAnd`, `EpChor`).
- `epCommSend`, `epCommReceive`: send-mode and receive-mode projections of communication
  statements (`EpSend`, `EpReceive`, `EpIndexSend`, `EpIndexReceive`, `EpRangeSend`,
  `EpRangeReceive`).
- `epStmt`: full endpoint statement projection implementing all 18 rules of Figure 4.

## Main results

- 1-to-1 structural equation theorems for all 18 rules of Figure 4: `epAssign_eq`,
  `epAssignSkip_eq`, `epSend_eq`, `epReceive_eq`, `epComm_eq`, `epCommSkip_eq`, `epExpr_eq`,
  `epExprSkip_eq`, `epExprIndex_eq`, `epRange_eq`, `epAnd_eq`, `epChor_eq`, `epIf_eq`,
  `epWhile_eq`, `epIndexSend_eq`, `epIndexReceive_eq`, `epRangeSend_eq`, `epRangeReceive_eq`.
-/

public section

namespace Papers.arxiv_2502_15382

/-! ## Endpoint Projection of Choreographic Expressions and Resources -/

/-- Endpoint projection `⟦H_chor⟧_r` of choreographic heap expressions
(rules `EpExpr`, `EpExprSkip`, `EpExprIndex`, `EpRange`, `EpAnd`; `main.tex:632-678`).
In rule `EpRange`, the bound range variable `j` is substituted by the target index `i` to match
`CpExprIndex` (`main.tex:523-524`); see `epChorHeapLiteral` for the unsubstituted printed form. -/
def epChorHeap (r : SingularRef) : ChorHeapExpr → HeapExpr
  | .endpoint α expr =>
      if α.sort ≠ r.sort then
        HeapExpr.trueExpr
      else
        match α, r with
        | .single (.singular _), .singular _ => expr
        | .single (.famIdx _ idx), .famIdx _ i => .imp (.pure (.eq i idx)) expr
        | .range _ j lo hi, .famIdx _ i =>
            .imp (HeapExpr.rangeGuard lo hi i) (expr.substVar j i)
        | _, _ => HeapExpr.trueExpr
  | .and h₁ h₂ => .and (epChorHeap r h₁) (epChorHeap r h₂)

/-- Literal printed form of `EpRange` (`main.tex:666-667`) omitting the substitution `E[j := i]`. -/
def epChorHeapLiteral (r : SingularRef) : ChorHeapExpr → HeapExpr
  | .endpoint α expr =>
      if α.sort ≠ r.sort then
        HeapExpr.trueExpr
      else
        match α, r with
        | .single (.singular _), .singular _ => expr
        | .single (.famIdx _ idx), .famIdx _ i => .imp (.pure (.eq i idx)) expr
        | .range _ _ lo hi, .famIdx _ i => .imp (HeapExpr.rangeGuard lo hi i) expr
        | _, _ => HeapExpr.trueExpr
  | .and h₁ h₂ => .and (epChorHeapLiteral r h₁) (epChorHeapLiteral r h₂)

/-- Literal `EpRange` rule without bound-variable substitution (`main.tex:666-667`). -/
@[simp]
theorem epRangeLiteral_eq (F : FamilyName) (j : VarName) (lo hi i : PureExpr) (E : HeapExpr) :
    epChorHeapLiteral (.famIdx F i) (.endpoint (.range F j lo hi) E) =
      .imp (HeapExpr.rangeGuard lo hi i) E := by
  simp [epChorHeapLiteral]

/-- Endpoint projection `⟦R_chor⟧_r` of choreographic resource expressions, dropping `\chor`
expressions to `true` (`EpChor`, `main.tex:680-686, 956`). -/
def epChorRes (r : SingularRef) : ChorResExpr → ResExpr
  | .endpoint α res =>
      if α.sort ≠ r.sort then
        ResExpr.trueRes
      else
        match α, r with
        | .single (.singular _), .singular _ => res
        | .single (.famIdx _ idx), .famIdx _ i => .imp (.pure (.eq i idx)) res
        | .range _ j lo hi, .famIdx _ i =>
            .imp (HeapExpr.rangeGuard lo hi i) (res.substVar j i)
        | _, _ => ResExpr.trueRes
  | .and r₁ r₂ => .star (epChorRes r r₁) (epChorRes r r₂)
  | .chor _ => ResExpr.trueRes

/-- Rule `EpExpr`: `⟦(\endpoint e; E)⟧_e = E` (`main.tex:632-636`). -/
@[simp]
theorem epExpr_eq (e : EndpointName) (E : HeapExpr) :
    epChorHeap (.singular e) (.endpoint (.single (.singular e)) E) = E := by
  simp [epChorHeap]

/-- Rule `EpExprSkip`: `⟦(\endpoint α; E)⟧_r = true` if `sort(α) ≠ sort(r)`
(`main.tex:638-647`). -/
theorem epExprSkip_eq (α : EndpointTarget) (r : SingularRef) (E : HeapExpr)
    (hne : α.sort ≠ r.sort) :
    epChorHeap r (.endpoint α E) = HeapExpr.trueExpr := by
  simp [epChorHeap, hne]

/-- Rule `EpExprIndex`: `⟦(\endpoint F[E_i]; E)⟧_{F[i]} = i == E_i ==> E`
(`main.tex:649-660`). -/
@[simp]
theorem epExprIndex_eq (F : FamilyName) (i idx : PureExpr) (E : HeapExpr) :
    epChorHeap (.famIdx F i) (.endpoint (.single (.famIdx F idx)) E) =
      .imp (.pure (.eq i idx)) E := by
  simp [epChorHeap]

/-- Rule `EpRange` (with bound index substitution `E[j := i]`):
`⟦(\endpoint F[j := E_l .. E_h]; E)⟧_{F[i]} = E_l <= i && i < E_h ==> E[j := i]`
(`main.tex:662-670`). -/
@[simp]
theorem epRange_eq (F : FamilyName) (j : VarName) (lo hi i : PureExpr) (E : HeapExpr) :
    epChorHeap (.famIdx F i) (.endpoint (.range F j lo hi) E) =
      .imp (HeapExpr.rangeGuard lo hi i) (E.substVar j i) := by
  simp [epChorHeap]

/-- Rule `EpAnd`: `⟦E₁ && E₂⟧_r = ⟦E₁⟧_r && ⟦E₂⟧_r` (`main.tex:672-678`). -/
@[simp]
theorem epAnd_eq (r : SingularRef) (E₁ E₂ : ChorHeapExpr) :
    epChorHeap r (.and E₁ E₂) = .and (epChorHeap r E₁) (epChorHeap r E₂) := by
  rw [epChorHeap]

/-- Rule `EpChor`: `⟦(\chor E)⟧_r = true` (`main.tex:680-686`). -/
@[simp]
theorem epChor_eq (r : SingularRef) (E : ResExpr) :
    epChorRes r (.chor E) = ResExpr.trueRes := by
  rw [epChorRes]

/-! ## Endpoint Projection of Communications (`send` / `receive` modes) -/

/-- Send-mode endpoint projection `⟦L: communicate α: H_msg -> β: H_dst;⟧_r^{send}`
(rules `EpSend`, `EpIndexSend`, `EpRangeSend`, and `EpCommSkip`;
`main.tex:582-592, 621-630, 705-714, 727-738`). -/
def epCommSend (r : SingularRef) (label : CommLabel)
    (sender : EndpointTarget) (msg : HeapExpr)
    (receiver : EndpointTarget) : Stmt :=
  if sender.sort ≠ r.sort then
    .skip
  else
    match sender, r, receiver with
    | .single (.singular a), .singular _, .single b =>
        .writeChannel label none msg (.singular a) b
    | .single (.famIdx F idx), .famIdx _ i, .single rec =>
        .ifStmt (.pure (.eq i idx))
          (.writeChannel label none msg (.famIdx F i) rec) .skip
    | .range F j lo hi, .famIdx _ i, .single (.famIdx G d) =>
        .ifStmt (HeapExpr.rangeGuard lo hi i)
          (.writeChannel label (some i) (msg.substVar j i)
            (.famIdx F i) (.famIdx G (d.substVar j i))) .skip
    | _, _, _ => .skip

/-- Receive-mode endpoint projection `⟦L: communicate α: H_msg -> β: H_dst;⟧_r^{receive}`
parameterized by an index-expression inverter `invFn` (defaulting to `invertIndexExpr`;
rules `EpReceive`, `EpIndexReceive`, `EpRangeReceive`, and `EpCommSkip`;
`main.tex:594-604, 621-630, 716-725, 740-751`). -/
def epCommReceive (invFn : VarName → PureExpr → PureExpr → Option PureExpr)
    (r : SingularRef) (label : CommLabel)
    (sender : EndpointTarget) (receiver : EndpointTarget) (dst : HeapExpr) : Stmt :=
  if receiver.sort ≠ r.sort then
    .skip
  else
    match sender, receiver, r with
    | .single a, .single (.singular b), .singular _ =>
        .readChannel dst label none a (.singular b)
    | .single s, .single (.famIdx F idx), .famIdx _ i =>
        .ifStmt (.pure (.eq i idx))
          (.readChannel dst label none s (.famIdx F i)) .skip
    | .range F j lo hi, .single (.famIdx G d), .famIdx _ i =>
        match invFn j d i with
        | some dInv =>
            let dstAtI :=
              match matchFamField dst with
              | some (_, _, g) => .field (HeapExpr.ofSingularRef (.famIdx G i)) g
              | none => dst.substVar j dInv
            .ifStmt (HeapExpr.rangeGuard lo hi dInv)
              (.readChannel dstAtI label (some dInv) (.famIdx F dInv) (.famIdx G i)) .skip
        | none => .skip
    | _, _, _ => .skip

/-- Rule `EpSend`:
`⟦L: communicate a: H_msg -> b: H_dst;⟧_a^{send} =`
`⟦L⟧_a.writeValue(H_msg) with { sender = a; receiver = b; };` (`main.tex:582-592`). -/
@[simp]
theorem epSend_eq (label : CommLabel) (a : EndpointName) (msg : HeapExpr) (b : SingularRef) :
    epCommSend (.singular a) label (.single (.singular a)) msg (.single b) =
      .writeChannel label none msg (.singular a) b := by
  simp [epCommSend]

/-- Rule `EpReceive`:
`⟦L: communicate a: H_msg -> b: H_dst;⟧_b^{receive} =`
`H_dst = ⟦L⟧_b.readValue() with { sender = a; receiver = b; };` (`main.tex:594-604`). -/
@[simp]
theorem epReceive_eq (invFn : VarName → PureExpr → PureExpr → Option PureExpr)
    (label : CommLabel) (a : SingularRef) (b : EndpointName) (dst : HeapExpr) :
    epCommReceive invFn (.singular b) label (.single a) (.single (.singular b)) dst =
      .readChannel dst label none a (.singular b) := by
  simp [epCommReceive]

/-- Rule `EpIndexSend`:
`⟦L: communicate F[E_j]: H_msg -> r: H_dst;⟧_{F[i]}^{send} =`
`if (i == E_j) { ⟦L⟧_{F[i]}.writeValue(H_msg) with { sender = F[i]; receiver = r; }; }`
(`main.tex:705-714`). -/
@[simp]
theorem epIndexSend_eq (label : CommLabel) (F : FamilyName) (i idx : PureExpr)
    (msg : HeapExpr) (rec : SingularRef) :
    epCommSend (.famIdx F i) label (.single (.famIdx F idx)) msg (.single rec) =
      .ifStmt (.pure (.eq i idx))
        (.writeChannel label none msg (.famIdx F i) rec) .skip := by
  simp [epCommSend]

/-- Rule `EpIndexReceive`:
`⟦L: communicate r: H_msg -> F[E_j]: H_dst⟧_{F[i]}^{receive} =`
`if (i == E_j) { H_dst = ⟦L⟧_{F[i]}.readValue() with { sender = r; receiver = F[i]; }; }`
(`main.tex:716-725`). -/
@[simp]
theorem epIndexReceive_eq (invFn : VarName → PureExpr → PureExpr → Option PureExpr)
    (label : CommLabel) (s : SingularRef) (F : FamilyName) (i idx : PureExpr) (dst : HeapExpr) :
    epCommReceive invFn (.famIdx F i) label (.single s) (.single (.famIdx F idx)) dst =
      .ifStmt (.pure (.eq i idx))
        (.readChannel dst label none s (.famIdx F i)) .skip := by
  simp [epCommReceive]

/-- Rule `EpRangeSend`:
`⟦L: communicate F[j: E_l .. E_h].f -> G[d(j)].g⟧_{F[i]}^{send} =`
`if (E_l <= i && i < E_h) { ⟦L⟧_{F[i]}[i].writeValue(F[i].f) with`
`{ sender = F[i]; receiver = G[d(i)]; }; }` (`main.tex:727-738`). -/
theorem epRangeSend_eq (label : CommLabel) (F G : FamilyName) (j : VarName)
    (lo hi i d : PureExpr) (f : FieldName) :
    let src := HeapExpr.field (HeapExpr.ofSingularRef (.famIdx F (.var j))) f
    let srcAtI := HeapExpr.field (HeapExpr.ofSingularRef (.famIdx F i)) f
    epCommSend (.famIdx F i) label (.range F j lo hi) src (.single (.famIdx G d)) =
      .ifStmt (HeapExpr.rangeGuard lo hi i)
        (.writeChannel label (some i) srcAtI (.famIdx F i) (.famIdx G (d.substVar j i)))
        .skip := by
  simp [epCommSend, HeapExpr.ofSingularRef_eq]

/-- Rule `EpRangeReceive`:
`⟦L: communicate F[j: E_l .. E_h].f -> G[d(j)].g⟧_{G[i]}^{receive} =`
`if (E_l <= d⁻¹(i) && d⁻¹(i) < E_h) { G[i].g = ⟦L⟧_{G[i]}[d⁻¹(i)].readValue() with`
`{ sender = F[d⁻¹(i)]; receiver = G[i]; }; }` (`main.tex:740-751`). -/
theorem epRangeReceive_eq (invFn : VarName → PureExpr → PureExpr → Option PureExpr)
    (label : CommLabel) (F G : FamilyName) (j : VarName)
    (lo hi i d dInv : PureExpr) (g : FieldName)
    (hinv : invFn j d i = some dInv) :
    let dst := HeapExpr.field (HeapExpr.ofSingularRef (.famIdx G d)) g
    let dstAtI := HeapExpr.field (HeapExpr.ofSingularRef (.famIdx G i)) g
    epCommReceive invFn (.famIdx G i) label (.range F j lo hi) (.single (.famIdx G d)) dst =
      .ifStmt (HeapExpr.rangeGuard lo hi dInv)
        (.readChannel dstAtI label (some dInv) (.famIdx F dInv) (.famIdx G i)) .skip := by
  simp [epCommReceive, hinv, HeapExpr.ofSingularRef_eq]

/-- Send-mode skip: when `sort(α) ≠ sort(r)`, send-mode projection yields `{}`. -/
theorem epCommSend_skip (r : SingularRef) (label : CommLabel)
    (α : EndpointTarget) (msg : HeapExpr) (β : EndpointTarget) (hne : α.sort ≠ r.sort) :
    epCommSend r label α msg β = .skip := by
  simp [epCommSend, hne]

/-- Receive-mode skip: when `sort(β) ≠ sort(r)`, receive-mode projection yields `{}`. -/
theorem epCommReceive_skip (invFn : VarName → PureExpr → PureExpr → Option PureExpr)
    (r : SingularRef) (label : CommLabel)
    (α β : EndpointTarget) (dst : HeapExpr) (hne : β.sort ≠ r.sort) :
    epCommReceive invFn r label α β dst = .skip := by
  simp [epCommReceive, hne]

/-! ## Full Statement Endpoint Projection -/

/-- Endpoint statement projection `⟦S_chor⟧_r` parameterized by index inverter `invFn`,
implementing all statement rules of Figure 4 (`EpAssign`, `EpAssignSkip`, `EpComm`, `EpCommSkip`,
`EpIf`, `EpWhile`, plus method calls matching `CpMethodCall` and `CpMethodCallRange`;
`main.tex:917-961`). -/
def epStmtWith (invFn : VarName → PureExpr → PureExpr → Option PureExpr)
    (r : SingularRef) : ChorStmt → Stmt
  | .skip => .skip
  | .seq s₁ s₂ => .seq (epStmtWith invFn r s₁) (epStmtWith invFn r s₂)
  | .assertStmt res => .assertStmt (epChorRes r res).toBoolHeap
  | .ifStmt cond sTrue sFalse =>
      .ifStmt (epChorHeap r cond) (epStmtWith invFn r sTrue) (epStmtWith invFn r sFalse)
  | .whileStmt inv cond body =>
      .whileStmt (epChorRes r inv) (epChorHeap r cond) (epStmtWith invFn r body)
  | .endpointStmt α (.assign loc rhs) =>
      if α.sort ≠ r.sort then
        .skip
      else
        match α, r with
        | .single (.singular _), .singular _ => .assign loc rhs
        | .single (.famIdx _ idx), .famIdx _ i =>
            .ifStmt (.pure (.eq i idx)) (.assign loc rhs) .skip
        | _, _ => .skip
  | .endpointStmt α (.methodCall obj m args) =>
      if α.sort ≠ r.sort then
        .skip
      else
        match α, r with
        | .single (.singular _), .singular _ => .methodCall obj m args
        | .single (.famIdx _ idx), .famIdx _ i =>
            .ifStmt (.pure (.eq i idx)) (.methodCall obj m args) .skip
        | .range _ j lo hi, .famIdx _ i =>
            .ifStmt (HeapExpr.rangeGuard lo hi i)
              (.methodCall (obj.substVar j i) m (args.map (fun a => a.substVar j i))) .skip
        | _, _ => .skip
  | .communicate label _ _ sender msg receiver dst =>
      if sender.sort ≠ r.sort ∧ receiver.sort ≠ r.sort then
        .skip
      else
        .seq (epCommSend r label sender msg receiver)
          (epCommReceive invFn r label sender receiver dst)

/-- Default endpoint statement projection `⟦S_chor⟧_r` using VeyMont's pattern-matching index
inverter `invertIndexExpr` (`main.tex:960`). -/
def epStmt (r : SingularRef) (s : ChorStmt) : Stmt :=
  epStmtWith invertIndexExpr r s

/-- `epStmt` on `ChorStmt.skip` yields `Stmt.skip`. -/
@[simp]
theorem epStmt_skip (r : SingularRef) : epStmt r .skip = .skip := by
  rw [epStmt, epStmtWith]

/-- `epStmt` distributes over sequential composition. -/
@[simp]
theorem epStmt_seq (r : SingularRef) (s₁ s₂ : ChorStmt) :
    epStmt r (.seq s₁ s₂) = .seq (epStmt r s₁) (epStmt r s₂) := by
  rw [epStmt, epStmtWith, epStmt, epStmt]

/-- `epStmt` on an indexed family assignment `endpoint F[idx]: loc := rhs` at `F[i]`. -/
@[simp]
theorem epAssign_famIdx_eq (F : FamilyName) (i idx : PureExpr) (loc rhs : HeapExpr) :
    epStmt (.famIdx F i) (.endpointStmt (.single (.famIdx F idx)) (.assign loc rhs)) =
      .ifStmt (.pure (.eq i idx)) (.assign loc rhs) .skip := by
  simp [epStmt, epStmtWith]

/-- `epStmt` on an indexed family assignment at a different sort yields `Stmt.skip`. -/
theorem epAssign_famIdx_skip (F : FamilyName) (idx : PureExpr) (r : SingularRef)
    (loc rhs : HeapExpr) (hne : EndpointSort.family F ≠ r.sort) :
    epStmt r (.endpointStmt (.single (.famIdx F idx)) (.assign loc rhs)) = .skip := by
  simp [epStmt, epStmtWith, hne]

/-- Rule `EpAssign`: `⟦e: H_loc := H_v;⟧_e = H_loc = H_v;` (`main.tex:570-574`). -/
@[simp]
theorem epAssign_eq (e : EndpointName) (loc rhs : HeapExpr) :
    epStmt (.singular e) (.endpointStmt (.single (.singular e)) (.assign loc rhs)) =
      .assign loc rhs := by
  simp [epStmt, epStmtWith]

/-- Rule `EpAssignSkip`: `⟦e: H_loc := H_v;⟧_r = {}` when `sort(e) ≠ sort(r)`
(`main.tex:576-580`). -/
theorem epAssignSkip_eq (e : EndpointName) (r : SingularRef) (loc rhs : HeapExpr)
    (hne : EndpointSort.singular e ≠ r.sort) :
    epStmt r (.endpointStmt (.single (.singular e)) (.assign loc rhs)) = .skip := by
  simp [epStmt, epStmtWith, hne]

/-- Rule `EpComm` for a participating endpoint (`sort(α) = sort(r) ∨ sort(β) = sort(r)`):
`⟦L: channel_invariant R_inv; communicate α: H_msg -> β: H_dst;⟧_r = send_r; receive_r;`
(`main.tex:606-619, 948`). -/
theorem epComm_eq (r : SingularRef) (label : CommLabel) (ty : PvlType) (inv : ChanResExpr)
    (α : EndpointTarget) (msg : HeapExpr) (β : EndpointTarget) (dst : HeapExpr)
    (hpart : α.sort = r.sort ∨ β.sort = r.sort) :
    epStmt r (.communicate label ty inv α msg β dst) =
      .seq (epCommSend r label α msg β)
        (epCommReceive invertIndexExpr r label α β dst) := by
  have hnot : ¬ (α.sort ≠ r.sort ∧ β.sort ≠ r.sort) := by
    rintro ⟨h₁, h₂⟩
    rcases hpart with h | h
    · exact h₁ h
    · exact h₂ h
  simp [epStmt, epStmtWith, hnot]

/-- Rule `EpCommSkip` (generalized to `sort(α) ≠ sort(r) ∧ sort(β) ≠ sort(r)` per prose
`main.tex:948`): `⟦L: communicate α: H_msg -> β: H_dst;⟧_r = {}`. -/
theorem epCommSkip_of_ne (r : SingularRef) (label : CommLabel) (ty : PvlType) (inv : ChanResExpr)
    (α : EndpointTarget) (msg : HeapExpr) (β : EndpointTarget) (dst : HeapExpr)
    (hα : α.sort ≠ r.sort) (hβ : β.sort ≠ r.sort) :
    epStmt r (.communicate label ty inv α msg β dst) = .skip := by
  simp [epStmt, epStmtWith, hα, hβ]

/-- Rule `EpCommSkip` under the exact printed side condition of Figure 4 (`main.tex:621-630`):
if `sort(α), sort(β), sort(r)` are pairwise distinct, the communication projects to `{}`. -/
theorem epCommSkip_eq (r : SingularRef) (label : CommLabel) (ty : PvlType) (inv : ChanResExpr)
    (α : EndpointTarget) (msg : HeapExpr) (β : EndpointTarget) (dst : HeapExpr)
    (hpair : [α.sort, β.sort, r.sort].Pairwise (· ≠ ·)) :
    epStmt r (.communicate label ty inv α msg β dst) = .skip := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hpair
  exact epCommSkip_of_ne r label ty inv α msg β dst hpair.1.2 hpair.2.1

/-- Rule `EpIf`: `⟦if (H) S_true S_false⟧_r = if (⟦H⟧_r) ⟦S_true⟧_r ⟦S_false⟧_r`
(`main.tex:688-692`). -/
@[simp]
theorem epIf_eq (r : SingularRef) (H : ChorHeapExpr) (sTrue sFalse : ChorStmt) :
    epStmt r (.ifStmt H sTrue sFalse) =
      .ifStmt (epChorHeap r H) (epStmt r sTrue) (epStmt r sFalse) := by
  rw [epStmt, epStmtWith, epStmt, epStmt]

/-- Rule `EpWhile`:
`⟦loop_invariant R_i; while (H) S⟧_r = loop_invariant ⟦R_i⟧_r; while (⟦H⟧_r) ⟦S⟧_r`
(`main.tex:694-703`). -/
@[simp]
theorem epWhile_eq (r : SingularRef) (inv : ChorResExpr) (H : ChorHeapExpr) (body : ChorStmt) :
    epStmt r (.whileStmt inv H body) =
      .whileStmt (epChorRes r inv) (epChorHeap r H) (epStmt r body) := by
  rw [epStmt, epStmtWith, epStmt]

end Papers.arxiv_2502_15382
