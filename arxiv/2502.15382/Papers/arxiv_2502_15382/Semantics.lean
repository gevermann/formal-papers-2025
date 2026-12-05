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

public import Cslib.Languages.Mech.LocalComputation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2502_15382.Syntax
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Stratified-Permission Heap and Expression/Resource Semantics for PVL Choreographies

Provides genuine stratified-permission heap, expression, and separation-logic resource semantics
for the PVL choreographic language of *Verified Parameterized Choreographies Technical Report*
(`arXiv:2502.15382`), building on `Cslib.Mech.LocalStore`.

## Main definitions

- `Val`, `Store` (aliasing `Cslib.Mech.LocalStore VarName Val`), `PermMap`, `StratifiedHeap`,
  `PermMap.WellFormed`, `PermMap.Split`, `PermMap.RangeSplit`, `PermMap.transfer`.
- `evalPure`, `evalPureInt`, `evalSingular`, `evalTarget`, `evalHeap`, `HoldsRes`.

## Main results

- `PermMap.WellFormed.write_exclusive`, `PermMap.WellFormed.no_read_write_conflict`:
  exclusivity of full write permissions in the stratified permissions memory model.
- `PermMap.transfer_preserves_wellFormed` and `PermMap.transfer_conserves_sum`:
  permission transfer (`exhale` at sender, `inhale` at receiver) preserves well-formedness and
  conserves total permissions across endpoints.
- `evalHeap_confined_frame`: memory confinement theorem (`main.tex:897`).
- `evalSingular_sort`, `evalTarget_sort`, `evalPure_substVar`, `evalHeap_substVar`:
  sort tracking and substitution semantics.
-/

public section

namespace Papers.arxiv_2502_15382

/-! ## Runtime Values and Local Stores -/

/-- Runtime values in PVL (integers, booleans, endpoint references, family handles, fractional
permission amounts, and immutable sequences; `main.tex:782, 828-832`). -/
inductive Val where
  /-- Integer value. -/
  | int (n : ℤ)
  /-- Boolean value. -/
  | bool (b : Bool)
  /-- Reference to a runtime endpoint object `e` or `F[i]`. -/
  | ref (ep : RuntimeEndpoint)
  /-- Handle to an endpoint family `F`. -/
  | family (F : FamilyName)
  /-- Rational permission fraction. -/
  | frac (q : ℚ)
  /-- Immutable sequence value `seq<T>`. -/
  | seq (vs : List Val)

mutual
/-- Structural Boolean equality for `Val`. -/
def Val.beq : Val → Val → Bool
  | .int n₁, .int n₂ => decide (n₁ = n₂)
  | .bool b₁, .bool b₂ => decide (b₁ = b₂)
  | .ref r₁, .ref r₂ => decide (r₁ = r₂)
  | .family F₁, .family F₂ => decide (F₁ = F₂)
  | .frac q₁, .frac q₂ => decide (q₁ = q₂)
  | .seq s₁, .seq s₂ => valListBeq s₁ s₂
  | _, _ => false

/-- Structural Boolean equality for lists of `Val`. -/
def valListBeq : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && valListBeq as bs
  | _, _ => false
end

mutual
/-- `Val.beq` reflects propositional equality. -/
theorem Val.beq_iff_eq : ∀ v₁ v₂ : Val, v₁.beq v₂ = true ↔ v₁ = v₂
  | .int n₁, v₂ => by cases v₂ <;> simp [Val.beq]
  | .bool b₁, v₂ => by cases v₂ <;> simp [Val.beq]
  | .ref r₁, v₂ => by cases v₂ <;> simp [Val.beq]
  | .family F₁, v₂ => by cases v₂ <;> simp [Val.beq]
  | .frac q₁, v₂ => by cases v₂ <;> simp [Val.beq]
  | .seq s₁, v₂ => by
      cases v₂
      case seq s₂ =>
        simp only [Val.beq, Val.seq.injEq]
        exact valListBeq_iff_eq s₁ s₂
      all_goals simp [Val.beq]

/-- `valListBeq` reflects list equality. -/
theorem valListBeq_iff_eq : ∀ l₁ l₂ : List Val, valListBeq l₁ l₂ = true ↔ l₁ = l₂
  | [], l₂ => by cases l₂ <;> simp [valListBeq]
  | a :: as, l₂ => by
      cases l₂
      case nil => simp [valListBeq]
      case cons b bs =>
        simp only [valListBeq, Bool.and_eq_true, List.cons.injEq]
        rw [Val.beq_iff_eq a b, valListBeq_iff_eq as bs]
end

instance : DecidableEq Val :=
  fun a b => decidable_of_iff (a.beq b = true) (Val.beq_iff_eq a b)

/-- Local variable store mapping variable names to values, reusing `Cslib.Mech.LocalStore`. -/
abbrev Store := Cslib.Mech.LocalStore VarName Val

/-! ## Stratified Permissions Heap (`main.tex:897, 905, 907, 915`) -/

/-- Stratified fractional permission map `p owner obj fld`: permission fraction held by endpoint
`owner` to field `obj.fld`. -/
abbrev PermMap := RuntimeEndpoint → RuntimeEndpoint → FieldName → ℚ

/-- A stratified permission map is well-formed iff all permissions are nonnegative and for every
heap location `(obj, fld)` and every finite set of distinct owners, total permissions are `≤ 1`. -/
def PermMap.WellFormed (p : PermMap) : Prop :=
  (∀ owner obj fld, 0 ≤ p owner obj fld) ∧
  (∀ (S : Finset RuntimeEndpoint) (obj : RuntimeEndpoint) (fld : FieldName),
    ∑ owner ∈ S, p owner obj fld ≤ 1)

/-- Characterization of `PermMap.WellFormed`. -/
theorem PermMap.wellFormed_iff {p : PermMap} :
    p.WellFormed ↔
      (∀ owner obj fld, 0 ≤ p owner obj fld) ∧
      (∀ (S : Finset RuntimeEndpoint) (obj : RuntimeEndpoint) (fld : FieldName),
        ∑ owner ∈ S, p owner obj fld ≤ 1) := by
  rw [PermMap.WellFormed]

/-- In a well-formed permission map, every permission is nonnegative. -/
theorem PermMap.WellFormed.nonneg {p : PermMap} (hp : p.WellFormed)
    (owner obj : RuntimeEndpoint) (fld : FieldName) :
    0 ≤ p owner obj fld :=
  hp.1 owner obj fld

/-- In a well-formed permission map, every single owner's permission is at most `1`. -/
theorem PermMap.WellFormed.le_one {p : PermMap} (hp : p.WellFormed)
    (owner obj : RuntimeEndpoint) (fld : FieldName) :
    p owner obj fld ≤ 1 := by
  have h := hp.2 {owner} obj fld
  simpa only [Finset.sum_singleton] using h

/-- In a well-formed permission map, any two distinct owners have permissions summing to `≤ 1`. -/
theorem PermMap.WellFormed.add_le_one_of_ne {p : PermMap} (hp : p.WellFormed)
    {o₁ o₂ : RuntimeEndpoint} (hne : o₁ ≠ o₂) (obj : RuntimeEndpoint) (fld : FieldName) :
    p o₁ obj fld + p o₂ obj fld ≤ 1 := by
  have h := hp.2 {o₁, o₂} obj fld
  simpa only [Finset.sum_pair hne] using h

/-- Write exclusivity: if `o₁` holds full write permission `1` to `obj.fld`, any distinct owner
`o₂ ≠ o₁` holds permission `0`. -/
theorem PermMap.WellFormed.write_exclusive {p : PermMap} (hp : p.WellFormed)
    {o₁ o₂ : RuntimeEndpoint} (hne : o₁ ≠ o₂) (obj : RuntimeEndpoint) (fld : FieldName)
    (hfull : p o₁ obj fld = 1) :
    p o₂ obj fld = 0 := by
  have hsum := hp.add_le_one_of_ne hne obj fld
  have hnn := hp.nonneg o₂ obj fld
  linarith

/-- Read-write exclusivity: if `o₁` has positive read permission and `o₂` has full write
permission `1` to the same location `obj.fld`, then `o₁ = o₂`. -/
theorem PermMap.WellFormed.no_read_write_conflict {p : PermMap} (hp : p.WellFormed)
    {o₁ o₂ : RuntimeEndpoint} {obj : RuntimeEndpoint} {fld : FieldName}
    (hread : 0 < p o₁ obj fld) (hwrite : p o₂ obj fld = 1) :
    o₁ = o₂ := by
  by_contra hne
  have hzero := hp.write_exclusive (Ne.symm hne) obj fld hwrite
  linarith

/-- Subtract permission footprint `δ` from owner `src`'s stratum (`exhale` effect). -/
def PermMap.exhale (p : PermMap) (src : RuntimeEndpoint)
    (δ : RuntimeEndpoint → FieldName → ℚ) : PermMap :=
  fun o obj fld => if o = src then p o obj fld - δ obj fld else p o obj fld

/-- Add permission footprint `δ` to owner `dst`'s stratum (`inhale` effect). -/
def PermMap.inhale (p : PermMap) (dst : RuntimeEndpoint)
    (δ : RuntimeEndpoint → FieldName → ℚ) : PermMap :=
  fun o obj fld => if o = dst then p o obj fld + δ obj fld else p o obj fld

/-- Transfer permission footprint `δ` from `src` to `dst` (`exhale` at `src`, then `inhale` at
`dst`; models `CpComm` `main.tex:484-485, 907`). -/
def PermMap.transfer (p : PermMap) (src dst : RuntimeEndpoint)
    (δ : RuntimeEndpoint → FieldName → ℚ) : PermMap :=
  (p.exhale src δ).inhale dst δ

/-- Value of `PermMap.transfer` at any owner `o`. -/
theorem PermMap.transfer_apply (p : PermMap) (src dst : RuntimeEndpoint)
    (δ : RuntimeEndpoint → FieldName → ℚ) (o obj : RuntimeEndpoint) (fld : FieldName) :
    p.transfer src dst δ o obj fld =
      p o obj fld - (if o = src then δ obj fld else 0) +
        (if o = dst then δ obj fld else 0) := by
  simp only [PermMap.transfer, PermMap.inhale, PermMap.exhale]
  split_ifs <;> linarith

/-- Permission transfer conserves total permission over any finite owner set containing both
`src` and `dst` (including self-communication `src = dst`). -/
theorem PermMap.transfer_conserves_sum (p : PermMap) (src dst : RuntimeEndpoint)
    (δ : RuntimeEndpoint → FieldName → ℚ) (S : Finset RuntimeEndpoint)
    (hsrc : src ∈ S) (hdst : dst ∈ S) (obj : RuntimeEndpoint) (fld : FieldName) :
    ∑ o ∈ S, p.transfer src dst δ o obj fld = ∑ o ∈ S, p o obj fld := by
  have hrew : ∀ o ∈ S,
      p.transfer src dst δ o obj fld =
        p o obj fld - (if o = src then δ obj fld else 0) +
          (if o = dst then δ obj fld else 0) :=
    fun o _ => p.transfer_apply src dst δ o obj fld
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', hsrc, hdst, ↓reduceIte]
  linarith

/-- Permission transfer from `src` to `dst` preserves stratified permission well-formedness
whenever `0 ≤ δ ≤ p src` (for all `src, dst`, including `src = dst`). -/
theorem PermMap.transfer_preserves_wellFormed {p : PermMap} (hp : p.WellFormed)
    (src dst : RuntimeEndpoint) (δ : RuntimeEndpoint → FieldName → ℚ)
    (hδ_nonneg : ∀ obj fld, 0 ≤ δ obj fld)
    (hδ_le : ∀ obj fld, δ obj fld ≤ p src obj fld) :
    (p.transfer src dst δ).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro o obj fld
    rw [p.transfer_apply]
    have hnn := hp.nonneg o obj fld
    have hdn := hδ_nonneg obj fld
    split_ifs with h1 h2
    · linarith
    · subst h1
      have hle := hδ_le obj fld
      linarith
    · linarith
    · linarith
  · intro S obj fld
    let S' := insert src (insert dst S)
    have hsub : S ⊆ S' := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    have hnonneg : ∀ o ∈ S', 0 ≤ p.transfer src dst δ o obj fld := by
      intro o _
      rw [p.transfer_apply]
      have hnn := hp.nonneg o obj fld
      have hdn := hδ_nonneg obj fld
      split_ifs with h1 h2
      · linarith
      · subst h1
        have hle := hδ_le obj fld
        linarith
      · linarith
      · linarith
    have hle_big : ∑ o ∈ S, p.transfer src dst δ o obj fld ≤
        ∑ o ∈ S', p.transfer src dst δ o obj fld :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun o ho _ => hnonneg o ho)
    have hcons := p.transfer_conserves_sum src dst δ S'
      (Finset.mem_insert_self src _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self dst _)) obj fld
    rw [hcons] at hle_big
    exact hle_big.trans (hp.2 S' obj fld)

/-- Separating-conjunction splitting of a permission map `p = p₁ + p₂` into nonnegative halves. -/
def PermMap.Split (p p₁ p₂ : PermMap) : Prop :=
  ∀ o obj fld, 0 ≤ p₁ o obj fld ∧ 0 ≤ p₂ o obj fld ∧ p₁ o obj fld + p₂ o obj fld = p o obj fld

/-- Pointwise specification of `PermMap.Split`. -/
theorem PermMap.Split.at {p p₁ p₂ : PermMap} (h : PermMap.Split p p₁ p₂)
    (o obj : RuntimeEndpoint) (fld : FieldName) :
    0 ≤ p₁ o obj fld ∧ 0 ≤ p₂ o obj fld ∧ p₁ o obj fld + p₂ o obj fld = p o obj fld :=
  h o obj fld

/-- Characterization of `PermMap.Split`. -/
theorem PermMap.split_iff {p p₁ p₂ : PermMap} :
    PermMap.Split p p₁ p₂ ↔
      ∀ o obj fld, 0 ≤ p₁ o obj fld ∧ 0 ≤ p₂ o obj fld ∧
        p₁ o obj fld + p₂ o obj fld = p o obj fld := by
  rw [PermMap.Split]

/-- Quantified separating-conjunction splitting of a permission map across integer range
`[lo, hi)`: each index `k ∈ [lo, hi)` receives a nonnegative permission map `ps k`, and their sum
is bounded pointwise by `p`. -/
def PermMap.RangeSplit (p : PermMap) (lo hi : ℤ) (ps : ℤ → PermMap) : Prop :=
  (∀ k, lo ≤ k → k < hi → ∀ o obj fld, 0 ≤ ps k o obj fld) ∧
  (∀ o obj fld, ∑ k ∈ Finset.Ico lo hi, ps k o obj fld ≤ p o obj fld)

/-- Characterization of `PermMap.RangeSplit`. -/
theorem PermMap.rangeSplit_iff {p : PermMap} {lo hi : ℤ} {ps : ℤ → PermMap} :
    PermMap.RangeSplit p lo hi ps ↔
      (∀ k, lo ≤ k → k < hi → ∀ o obj fld, 0 ≤ ps k o obj fld) ∧
      (∀ o obj fld, ∑ k ∈ Finset.Ico lo hi, ps k o obj fld ≤ p o obj fld) := by
  rw [PermMap.RangeSplit]

/-- Nonnegativity of each slice in `PermMap.RangeSplit`. -/
theorem PermMap.RangeSplit.nonneg {p : PermMap} {lo hi : ℤ} {ps : ℤ → PermMap}
    (h : PermMap.RangeSplit p lo hi ps) {k : ℤ} (hl : lo ≤ k) (hu : k < hi)
    (o obj : RuntimeEndpoint) (fld : FieldName) :
    0 ≤ ps k o obj fld :=
  h.1 k hl hu o obj fld

/-- Sum bound across `Finset.Ico lo hi` in `PermMap.RangeSplit`. -/
theorem PermMap.RangeSplit.sum_le {p : PermMap} {lo hi : ℤ} {ps : ℤ → PermMap}
    (h : PermMap.RangeSplit p lo hi ps) (o obj : RuntimeEndpoint) (fld : FieldName) :
    ∑ k ∈ Finset.Ico lo hi, ps k o obj fld ≤ p o obj fld :=
  h.2 o obj fld

/-- Global stratified heap combining field values and stratified endpoint permissions
(`[Rubbens2024]`, `main.tex:897, 905, 907`). -/
@[ext]
structure StratifiedHeap where
  /-- Field values `obj.fld ↦ Val`. -/
  fields : RuntimeEndpoint → FieldName → Val
  /-- Stratified permissions `owner ↦ obj ↦ fld ↦ ℚ`. -/
  perms : PermMap

/-- A stratified heap is well-formed iff its permission map is well-formed. -/
def StratifiedHeap.WellFormed (h : StratifiedHeap) : Prop :=
  h.perms.WellFormed

/-- Characterization of `StratifiedHeap.WellFormed`. -/
theorem StratifiedHeap.wellFormed_iff {h : StratifiedHeap} :
    h.WellFormed ↔ h.perms.WellFormed := by
  rw [StratifiedHeap.WellFormed]

/-- In a well-formed stratified heap, every single owner's permission is at most `1`. -/
theorem StratifiedHeap.WellFormed.le_one {h : StratifiedHeap} (hwf : h.WellFormed)
    (owner obj : RuntimeEndpoint) (fld : FieldName) :
    h.perms owner obj fld ≤ 1 :=
  PermMap.WellFormed.le_one hwf owner obj fld

/-- Update a single field `(obj, fld)` in a stratified heap, leaving all other fields and all
permissions unchanged. -/
def StratifiedHeap.writeField (h : StratifiedHeap) (obj : RuntimeEndpoint)
    (fld : FieldName) (v : Val) : StratifiedHeap where
  fields ep x := if ep = obj ∧ x = fld then v else h.fields ep x
  perms := h.perms

/-- Reading back the field written by `writeField` returns the written value. -/
@[simp]
theorem StratifiedHeap.writeField_self (h : StratifiedHeap) (obj : RuntimeEndpoint)
    (fld : FieldName) (v : Val) :
    (h.writeField obj fld v).fields obj fld = v := by
  simp [StratifiedHeap.writeField]

/-- `writeField` leaves every distinct location `(ep, x) ≠ (obj, fld)` unchanged. -/
theorem StratifiedHeap.writeField_ne (h : StratifiedHeap) {obj ep : RuntimeEndpoint}
    {fld x : FieldName} (hne : ep ≠ obj ∨ x ≠ fld) (v : Val) :
    (h.writeField obj fld v).fields ep x = h.fields ep x := by
  have hnot : ¬ (ep = obj ∧ x = fld) := by
    rintro ⟨rfl, rfl⟩
    rcases hne with h | h <;> exact h rfl
  simp [StratifiedHeap.writeField, hnot]

/-- `writeField` preserves permissions identically. -/
@[simp]
theorem StratifiedHeap.writeField_perms (h : StratifiedHeap) (obj : RuntimeEndpoint)
    (fld : FieldName) (v : Val) :
    (h.writeField obj fld v).perms = h.perms := by
  rw [StratifiedHeap.writeField]

/-- `writeField` preserves heap well-formedness. -/
theorem StratifiedHeap.writeField_wellFormed {h : StratifiedHeap} (hwf : h.WellFormed)
    (obj : RuntimeEndpoint) (fld : FieldName) (v : Val) :
    (h.writeField obj fld v).WellFormed :=
  hwf

/-- Two distinct field writes commute on `StratifiedHeap`. -/
theorem StratifiedHeap.writeField_comm (h : StratifiedHeap)
    {o₁ o₂ : RuntimeEndpoint} {f₁ f₂ : FieldName}
    (hne : (o₁, f₁) ≠ (o₂, f₂)) (v₁ v₂ : Val) :
    (h.writeField o₁ f₁ v₁).writeField o₂ f₂ v₂ =
      (h.writeField o₂ f₂ v₂).writeField o₁ f₁ v₁ := by
  ext ep x
  · simp only [StratifiedHeap.writeField]
    split_ifs with h2 h1
    · exfalso
      exact hne (by rw [← h1.1, ← h1.2, h2.1, h2.2])
    · rfl
    · rfl
    · rfl
  · rfl

/-! ## Expression, Reference, Target, and Resource Evaluation -/

/-- Evaluate a pure PVL expression `E` in local store `σ` (`main.tex:791, 830`). -/
def evalPure (σ : Store) : PureExpr → Option Val
  | .var v => some (σ v)
  | .intLit n => some (.int n)
  | .boolLit b => some (.bool b)
  | .fracLit q => some (.frac q)
  | .endpoint e => some (.ref (.singular e))
  | .family F => some (.family F)
  | .famIdx F idx =>
      match evalPure σ idx with
      | some (.int k) => some (.ref (.familyMember F k))
      | _ => none
  | .add e₁ e₂ =>
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.int n₁), some (.int n₂) => some (.int (n₁ + n₂))
      | _, _ => none
  | .sub e₁ e₂ =>
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.int n₁), some (.int n₂) => some (.int (n₁ - n₂))
      | _, _ => none
  | .eq e₁ e₂ =>
      match evalPure σ e₁, evalPure σ e₂ with
      | some v₁, some v₂ => some (.bool (decide (v₁ = v₂)))
      | _, _ => none
  | .le e₁ e₂ =>
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.int n₁), some (.int n₂) => some (.bool (decide (n₁ ≤ n₂)))
      | _, _ => none
  | .lt e₁ e₂ =>
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.int n₁), some (.int n₂) => some (.bool (decide (n₁ < n₂)))
      | _, _ => none
  | .and e₁ e₂ =>
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.bool b₁), some (.bool b₂) => some (.bool (b₁ && b₂))
      | _, _ => none
  | .imp e₁ e₂ =>
      -- Short-circuiting implication matching PVL/Viper semantics.
      match evalPure σ e₁ with
      | some (.bool false) => some (.bool true)
      | some (.bool true) =>
          match evalPure σ e₂ with
          | some (.bool b₂) => some (.bool b₂)
          | _ => none
      | _ => none
  | .call _ _ _ => none

/-- Evaluate a pure expression as an integer. -/
def evalPureInt (σ : Store) (e : PureExpr) : Option ℤ :=
  match evalPure σ e with
  | some (.int n) => some n
  | _ => none

/-- `evalPure` on a variable returns its store binding. -/
@[simp]
theorem evalPure_var (σ : Store) (v : VarName) : evalPure σ (.var v) = some (σ v) := by
  rw [evalPure]

/-- `evalPure` on an integer literal returns `some (.int n)`. -/
@[simp]
theorem evalPure_intLit (σ : Store) (n : ℤ) : evalPure σ (.intLit n) = some (.int n) := by
  rw [evalPure]

/-- `evalPure` on a boolean literal returns `some (.bool b)`. -/
@[simp]
theorem evalPure_boolLit (σ : Store) (b : Bool) : evalPure σ (.boolLit b) = some (.bool b) := by
  rw [evalPure]

/-- `evalPure` on a fraction literal returns `some (.frac q)`. -/
@[simp]
theorem evalPure_fracLit (σ : Store) (q : ℚ) : evalPure σ (.fracLit q) = some (.frac q) := by
  rw [evalPure]

/-- `evalPure` on a singular endpoint returns `some (.ref (.singular e))`. -/
@[simp]
theorem evalPure_endpoint (σ : Store) (e : EndpointName) :
    evalPure σ (.endpoint e) = some (.ref (.singular e)) := by
  rw [evalPure]

/-- `evalPureInt` on an integer literal returns `some n`. -/
@[simp]
theorem evalPureInt_intLit (σ : Store) (n : ℤ) : evalPureInt σ (.intLit n) = some n := by
  simp [evalPureInt]

/-- Characterization of `evalPureInt σ e = some n` via `evalPure`. -/
theorem evalPureInt_eq_some_iff (σ : Store) (e : PureExpr) (n : ℤ) :
    evalPureInt σ e = some n ↔ evalPure σ e = some (.int n) := by
  rw [evalPureInt]
  cases evalPure σ e with
  | none => simp
  | some v => cases v <;> simp

/-- `evalPure` on `PureExpr.add` when both operands evaluate to integers. -/
theorem evalPure_add_eq (σ : Store) (e₁ e₂ : PureExpr) :
    evalPure σ (.add e₁ e₂) =
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.int n₁), some (.int n₂) => some (.int (n₁ + n₂))
      | _, _ => none := by
  rw [evalPure]
  cases evalPure σ e₁ with
  | none => rfl
  | some v₁ => cases v₁ <;> (cases evalPure σ e₂ with | none => rfl | some v₂ => cases v₂ <;> rfl)

/-- `evalPure` on `PureExpr.sub` when both operands evaluate to integers. -/
theorem evalPure_sub_eq (σ : Store) (e₁ e₂ : PureExpr) :
    evalPure σ (.sub e₁ e₂) =
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.int n₁), some (.int n₂) => some (.int (n₁ - n₂))
      | _, _ => none := by
  rw [evalPure]
  cases evalPure σ e₁ with
  | none => rfl
  | some v₁ => cases v₁ <;> (cases evalPure σ e₂ with | none => rfl | some v₂ => cases v₂ <;> rfl)

/-- `evalPure` on `PureExpr.eq`. -/
theorem evalPure_eq_eq (σ : Store) (e₁ e₂ : PureExpr) :
    evalPure σ (.eq e₁ e₂) =
      match evalPure σ e₁, evalPure σ e₂ with
      | some v₁, some v₂ => some (.bool (decide (v₁ = v₂)))
      | _, _ => none := by
  rw [evalPure]
  cases evalPure σ e₁ <;> cases evalPure σ e₂ <;> rfl

/-- `evalPure` on `PureExpr.and`. -/
theorem evalPure_and_eq (σ : Store) (e₁ e₂ : PureExpr) :
    evalPure σ (.and e₁ e₂) =
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.bool b₁), some (.bool b₂) => some (.bool (b₁ && b₂))
      | _, _ => none := by
  rw [evalPure]
  cases evalPure σ e₁ with
  | none => rfl
  | some v₁ => cases v₁ <;> (cases evalPure σ e₂ with | none => rfl | some v₂ => cases v₂ <;> rfl)

/-- `evalPure` on `PureExpr.imp` (short-circuiting implication). -/
theorem evalPure_imp_eq (σ : Store) (e₁ e₂ : PureExpr) :
    evalPure σ (.imp e₁ e₂) =
      match evalPure σ e₁ with
      | some (.bool false) => some (.bool true)
      | some (.bool true) =>
          match evalPure σ e₂ with
          | some (.bool b₂) => some (.bool b₂)
          | _ => none
      | _ => none := by
  rw [evalPure]
  cases evalPure σ e₁ with
  | none => rfl
  | some v₁ =>
      cases v₁ with
      | bool b₁ =>
          cases b₁ with
          | false => rfl
          | true =>
              cases evalPure σ e₂ with
              | none => rfl
              | some v₂ => cases v₂ <;> rfl
      | _ => rfl

/-- `evalPure` on `PureExpr.le`. -/
theorem evalPure_le_eq (σ : Store) (e₁ e₂ : PureExpr) :
    evalPure σ (.le e₁ e₂) =
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.int n₁), some (.int n₂) => some (.bool (decide (n₁ ≤ n₂)))
      | _, _ => none := by
  rw [evalPure]
  cases evalPure σ e₁ with
  | none => rfl
  | some v₁ => cases v₁ <;> (cases evalPure σ e₂ with | none => rfl | some v₂ => cases v₂ <;> rfl)

/-- `evalPure` on `PureExpr.lt`. -/
theorem evalPure_lt_eq (σ : Store) (e₁ e₂ : PureExpr) :
    evalPure σ (.lt e₁ e₂) =
      match evalPure σ e₁, evalPure σ e₂ with
      | some (.int n₁), some (.int n₂) => some (.bool (decide (n₁ < n₂)))
      | _, _ => none := by
  rw [evalPure]
  cases evalPure σ e₁ with
  | none => rfl
  | some v₁ => cases v₁ <;> (cases evalPure σ e₂ with | none => rfl | some v₂ => cases v₂ <;> rfl)

/-- `evalPure` on `PureExpr.famIdx`. -/
theorem evalPure_famIdx_eq (σ : Store) (F : FamilyName) (idx : PureExpr) :
    evalPure σ (.famIdx F idx) =
      match evalPure σ idx with
      | some (.int k) => some (.ref (.familyMember F k))
      | _ => none := by
  rw [evalPure]
  cases evalPure σ idx with
  | none => rfl
  | some v => cases v <;> rfl

/-- Pure expression evaluation depends only on free variables of the expression. -/
theorem evalPure_congr_freeVars {σ₁ σ₂ : Store} :
    ∀ e : PureExpr, (∀ v ∈ e.freeVars, σ₁ v = σ₂ v) → evalPure σ₁ e = evalPure σ₂ e
  | .var v, h => by
      simp only [evalPure, Option.some.injEq]
      exact h v (by simp)
  | .intLit _, _ => rfl
  | .boolLit _, _ => rfl
  | .fracLit _, _ => rfl
  | .endpoint _, _ => rfl
  | .family _, _ => rfl
  | .famIdx F idx, h => by
      simp only [PureExpr.freeVars_famIdx] at h
      simp only [evalPure, evalPure_congr_freeVars idx h]
  | .add e₁ e₂, h => by
      simp only [PureExpr.freeVars_add, Finset.mem_union] at h
      rw [evalPure, evalPure,
        evalPure_congr_freeVars e₁ (fun v hv => h v (Or.inl hv)),
        evalPure_congr_freeVars e₂ (fun v hv => h v (Or.inr hv))]
  | .sub e₁ e₂, h => by
      simp only [PureExpr.freeVars_sub, Finset.mem_union] at h
      rw [evalPure, evalPure,
        evalPure_congr_freeVars e₁ (fun v hv => h v (Or.inl hv)),
        evalPure_congr_freeVars e₂ (fun v hv => h v (Or.inr hv))]
  | .eq e₁ e₂, h => by
      simp only [PureExpr.freeVars_eq, Finset.mem_union] at h
      rw [evalPure, evalPure,
        evalPure_congr_freeVars e₁ (fun v hv => h v (Or.inl hv)),
        evalPure_congr_freeVars e₂ (fun v hv => h v (Or.inr hv))]
  | .le e₁ e₂, h => by
      simp only [PureExpr.freeVars_le, Finset.mem_union] at h
      rw [evalPure, evalPure,
        evalPure_congr_freeVars e₁ (fun v hv => h v (Or.inl hv)),
        evalPure_congr_freeVars e₂ (fun v hv => h v (Or.inr hv))]
  | .lt e₁ e₂, h => by
      simp only [PureExpr.freeVars_lt, Finset.mem_union] at h
      rw [evalPure, evalPure,
        evalPure_congr_freeVars e₁ (fun v hv => h v (Or.inl hv)),
        evalPure_congr_freeVars e₂ (fun v hv => h v (Or.inr hv))]
  | .and e₁ e₂, h => by
      simp only [PureExpr.freeVars_and, Finset.mem_union] at h
      rw [evalPure, evalPure,
        evalPure_congr_freeVars e₁ (fun v hv => h v (Or.inl hv)),
        evalPure_congr_freeVars e₂ (fun v hv => h v (Or.inr hv))]
  | .imp e₁ e₂, h => by
      simp only [PureExpr.freeVars_imp, Finset.mem_union] at h
      rw [evalPure, evalPure,
        evalPure_congr_freeVars e₁ (fun v hv => h v (Or.inl hv)),
        evalPure_congr_freeVars e₂ (fun v hv => h v (Or.inr hv))]
  | .call _ _ _, _ => rfl

/-- Updating a variable not in `e.freeVars` does not change `evalPure σ e`. -/
theorem evalPure_update_of_not_mem (σ : Store) (v : VarName) (val : Val) (e : PureExpr)
    (hv : v ∉ e.freeVars) :
    evalPure (Function.update σ v val) e = evalPure σ e := by
  apply evalPure_congr_freeVars
  intro w hw
  have hne : w ≠ v := fun h => hv (h ▸ hw)
  exact Function.update_of_ne hne val σ

/-- Substitution lemma for `evalPure`: evaluating `e.substVar v repl` equals evaluating `e` in the
updated store `σ[v := val]` whenever `evalPure σ repl = some val`. -/
theorem evalPure_substVar (σ : Store) (v : VarName) (repl : PureExpr) (val : Val)
    (hrepl : evalPure σ repl = some val) :
    ∀ e : PureExpr, evalPure σ (e.substVar v repl) = evalPure (Function.update σ v val) e
  | .var w => by
      by_cases h : w = v
      · subst h
        simp [evalPure, hrepl]
      · simp [PureExpr.substVar_var_ne h, evalPure, Function.update_of_ne h]
  | .intLit _ => by simp [evalPure]
  | .boolLit _ => by simp [evalPure]
  | .fracLit _ => by simp [evalPure]
  | .endpoint _ => by simp [evalPure]
  | .family _ => by simp [evalPure]
  | .famIdx F idx => by
      rw [PureExpr.substVar_famIdx, evalPure, evalPure, evalPure_substVar σ v repl val hrepl idx]
  | .add e₁ e₂ => by
      rw [PureExpr.substVar_add, evalPure, evalPure,
        evalPure_substVar σ v repl val hrepl e₁, evalPure_substVar σ v repl val hrepl e₂]
  | .sub e₁ e₂ => by
      rw [PureExpr.substVar_sub, evalPure, evalPure,
        evalPure_substVar σ v repl val hrepl e₁, evalPure_substVar σ v repl val hrepl e₂]
  | .eq e₁ e₂ => by
      rw [PureExpr.substVar_eq, evalPure, evalPure,
        evalPure_substVar σ v repl val hrepl e₁, evalPure_substVar σ v repl val hrepl e₂]
  | .le e₁ e₂ => by
      rw [PureExpr.substVar_le, evalPure, evalPure,
        evalPure_substVar σ v repl val hrepl e₁, evalPure_substVar σ v repl val hrepl e₂]
  | .lt e₁ e₂ => by
      rw [PureExpr.substVar_lt, evalPure, evalPure,
        evalPure_substVar σ v repl val hrepl e₁, evalPure_substVar σ v repl val hrepl e₂]
  | .and e₁ e₂ => by
      rw [PureExpr.substVar_and, evalPure, evalPure,
        evalPure_substVar σ v repl val hrepl e₁, evalPure_substVar σ v repl val hrepl e₂]
  | .imp e₁ e₂ => by
      rw [PureExpr.substVar_imp, evalPure, evalPure,
        evalPure_substVar σ v repl val hrepl e₁, evalPure_substVar σ v repl val hrepl e₂]
  | .call _ _ _ => by simp [evalPure]

/-- Evaluate a singular endpoint reference `r ::= e | F[E]` to a runtime endpoint. -/
def evalSingular (σ : Store) : SingularRef → Option RuntimeEndpoint
  | .singular e => some (.singular e)
  | .famIdx F idx =>
      match evalPureInt σ idx with
      | some k => some (.familyMember F k)
      | none => none

/-- `evalSingular` on a singular endpoint returns `some (.singular e)`. -/
@[simp]
theorem evalSingular_singular (σ : Store) (e : EndpointName) :
    evalSingular σ (.singular e) = some (.singular e) := by
  rw [evalSingular]

/-- `evalSingular` on `F[intLit k]` returns `some (.familyMember F k)`. -/
@[simp]
theorem evalSingular_famIdx_intLit (σ : Store) (F : FamilyName) (k : ℤ) :
    evalSingular σ (.famIdx F (.intLit k)) = some (.familyMember F k) := by
  simp [evalSingular, evalPureInt]

/-- `evalSingular` on `F[idx]` returns `some (.familyMember F k)` iff `idx` evaluates to `k`. -/
theorem evalSingular_famIdx_eq_some_iff (σ : Store) (F : FamilyName) (idx : PureExpr)
    (p : RuntimeEndpoint) :
    evalSingular σ (.famIdx F idx) = some p ↔
      ∃ k : ℤ, evalPureInt σ idx = some k ∧ p = .familyMember F k := by
  rw [evalSingular]
  cases h : evalPureInt σ idx with
  | none => simp
  | some k =>
      simp only [Option.some.injEq, exists_eq_left']
      exact eq_comm

/-- Convert a runtime endpoint back into a closed singular endpoint reference. -/
def RuntimeEndpoint.toSingularRef : RuntimeEndpoint → SingularRef
  | .singular e => .singular e
  | .familyMember F k => .famIdx F (.intLit k)

/-- `toSingularRef` on a singular runtime endpoint returns `.singular e`. -/
@[simp]
theorem RuntimeEndpoint.toSingularRef_singular (e : EndpointName) :
    (RuntimeEndpoint.singular e).toSingularRef = .singular e := by
  rw [RuntimeEndpoint.toSingularRef]

/-- `toSingularRef` on an indexed family runtime endpoint returns `.famIdx F (.intLit k)`. -/
@[simp]
theorem RuntimeEndpoint.toSingularRef_familyMember (F : FamilyName) (k : ℤ) :
    (RuntimeEndpoint.familyMember F k).toSingularRef = .famIdx F (.intLit k) := by
  rw [RuntimeEndpoint.toSingularRef]

/-- Evaluating `p.toSingularRef` always recovers `p`. -/
@[simp]
theorem evalSingular_toSingularRef (σ : Store) (p : RuntimeEndpoint) :
    evalSingular σ p.toSingularRef = some p := by
  cases p <;> simp [RuntimeEndpoint.toSingularRef, evalSingular]

/-- `p.toSingularRef.sort` equals `p.sort`. -/
@[simp]
theorem RuntimeEndpoint.toSingularRef_sort (p : RuntimeEndpoint) :
    p.toSingularRef.sort = p.sort := by
  cases p <;> simp [RuntimeEndpoint.toSingularRef]

/-- `evalSingular` always preserves static sort (`main.tex:867`). -/
theorem evalSingular_sort {σ : Store} {r : SingularRef} {p : RuntimeEndpoint}
    (h : evalSingular σ r = some p) :
    p.sort = r.sort := by
  cases r with
  | singular e =>
      simp only [evalSingular, Option.some.injEq] at h
      subst h
      simp
  | famIdx F idx =>
      simp only [evalSingular] at h
      cases hidx : evalPureInt σ idx with
      | none => simp [hidx] at h
      | some k =>
          simp only [hidx, Option.some.injEq] at h
          subst h
          simp

/-- Runtime endpoint set denoted by an endpoint target `α ::= r | F[v := E_l .. E_h]`. -/
def evalTarget (σ : Store) : EndpointTarget → Set RuntimeEndpoint
  | .single r => { p | evalSingular σ r = some p }
  | .range F _ lo hi =>
      { p | ∃ l u k : ℤ, evalPureInt σ lo = some l ∧ evalPureInt σ hi = some u ∧
          l ≤ k ∧ k < u ∧ p = .familyMember F k }

/-- Membership in `evalTarget σ (.single r)` means `evalSingular σ r = some p`. -/
@[simp]
theorem mem_evalTarget_single (σ : Store) (r : SingularRef) (p : RuntimeEndpoint) :
    p ∈ evalTarget σ (.single r) ↔ evalSingular σ r = some p := by
  rw [evalTarget]; rfl

/-- Membership in `evalTarget σ (.range F v lo hi)`. -/
theorem mem_evalTarget_range (σ : Store) (F : FamilyName) (v : VarName) (lo hi : PureExpr)
    (p : RuntimeEndpoint) :
    p ∈ evalTarget σ (.range F v lo hi) ↔
      ∃ l u k : ℤ, evalPureInt σ lo = some l ∧ evalPureInt σ hi = some u ∧
        l ≤ k ∧ k < u ∧ p = .familyMember F k := by
  rw [evalTarget]; rfl

/-- Every runtime endpoint in `evalTarget σ α` has static sort equal to `α.sort`
(`main.tex:867, 899`). -/
theorem evalTarget_sort {σ : Store} {α : EndpointTarget} {p : RuntimeEndpoint}
    (hp : p ∈ evalTarget σ α) :
    p.sort = α.sort := by
  cases α with
  | single r =>
      simpa only [EndpointTarget.sort_single] using evalSingular_sort hp
  | range F v lo hi =>
      rcases hp with ⟨_, _, k, _, _, _, _, rfl⟩
      simp

/-- Auxiliary evaluator for bounded universal quantification over `l .. u`. -/
private def evalForallList (evalBody : ℤ → Option Val) (l : ℤ) : ℕ → Option Val
  | 0 => some (.bool true)
  | n + 1 =>
      match evalForallList evalBody l n, evalBody (l + n) with
      | some (.bool b₁), some (.bool b₂) => some (.bool (b₁ && b₂))
      | _, _ => none

private theorem evalForallList_eq_some_true {evalBody : ℤ → Option Val} {l : ℤ} {m : ℕ} :
    evalForallList evalBody l m = some (.bool true) ↔
      ∀ j : ℕ, j < m → evalBody (l + j) = some (.bool true) := by
  induction m with
  | zero =>
      simp [evalForallList]
  | succ m ih =>
      simp only [evalForallList]
      constructor
      · intro h
        cases h₁ : evalForallList evalBody l m with
        | none => simp [h₁] at h
        | some v₁ =>
            cases v₁ with
            | bool b₁ =>
                cases h₂ : evalBody (l + m) with
                | none => simp [h₁, h₂] at h
                | some v₂ =>
                    cases v₂ with
                    | bool b₂ =>
                        simp only [h₁, h₂, Option.some.injEq, Val.bool.injEq,
                          Bool.and_eq_true] at h
                        rcases h with ⟨rfl, rfl⟩
                        intro j hj
                        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                        · exact ih.mp h₁ j hlt
                        · exact h₂
                    | _ => simp [h₁, h₂] at h
            | _ => simp [h₁] at h
      · intro hall
        have hm : evalForallList evalBody l m = some (.bool true) :=
          ih.mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
        have hlast : evalBody (l + m) = some (.bool true) :=
          hall m (Nat.lt_succ_self m)
        simp [hm, hlast]

/-- Evaluate a heap-dependent expression `H` in store `σ`, stratified heap `h`, optional `this`
receiver `thisObj`, and optional confinement owner `owner` (when `owner = some r`, field reads
require positive permission `0 < h.perms r ep fld` in `r`'s stratum; `main.tex:897`). -/
def evalHeap (σ : Store) (h : StratifiedHeap) (thisObj : Option RuntimeEndpoint)
    (owner : Option RuntimeEndpoint) : HeapExpr → Option Val
  | .pure e => evalPure σ e
  | .this => thisObj.map Val.ref
  | .field obj fld =>
      match evalHeap σ h thisObj owner obj with
      | some (.ref ep) =>
          match owner with
          | none => some (h.fields ep fld)
          | some r => if 0 < h.perms r ep fld then some (h.fields ep fld) else none
      | _ => none
  | .heapCall _ _ _ => none
  | .famIdx F idx =>
      match evalHeap σ h thisObj owner idx with
      | some (.int k) => some (.ref (.familyMember F k))
      | _ => none
  | .add h₁ h₂ =>
      match evalHeap σ h thisObj owner h₁, evalHeap σ h thisObj owner h₂ with
      | some (.int n₁), some (.int n₂) => some (.int (n₁ + n₂))
      | _, _ => none
  | .sub h₁ h₂ =>
      match evalHeap σ h thisObj owner h₁, evalHeap σ h thisObj owner h₂ with
      | some (.int n₁), some (.int n₂) => some (.int (n₁ - n₂))
      | _, _ => none
  | .eq h₁ h₂ =>
      match evalHeap σ h thisObj owner h₁, evalHeap σ h thisObj owner h₂ with
      | some v₁, some v₂ => some (.bool (decide (v₁ = v₂)))
      | _, _ => none
  | .le h₁ h₂ =>
      match evalHeap σ h thisObj owner h₁, evalHeap σ h thisObj owner h₂ with
      | some (.int n₁), some (.int n₂) => some (.bool (decide (n₁ ≤ n₂)))
      | _, _ => none
  | .lt h₁ h₂ =>
      match evalHeap σ h thisObj owner h₁, evalHeap σ h thisObj owner h₂ with
      | some (.int n₁), some (.int n₂) => some (.bool (decide (n₁ < n₂)))
      | _, _ => none
  | .and h₁ h₂ =>
      match evalHeap σ h thisObj owner h₁, evalHeap σ h thisObj owner h₂ with
      | some (.bool b₁), some (.bool b₂) => some (.bool (b₁ && b₂))
      | _, _ => none
  | .imp h₁ h₂ =>
      -- Short-circuiting implication: false antecedent succeeds without inspecting RHS.
      match evalHeap σ h thisObj owner h₁ with
      | some (.bool false) => some (.bool true)
      | some (.bool true) =>
          match evalHeap σ h thisObj owner h₂ with
          | some (.bool b₂) => some (.bool b₂)
          | _ => none
      | _ => none
  | .forallRange v lo hi body =>
      match evalPureInt σ lo, evalPureInt σ hi with
      | some l, some u =>
          evalForallList
            (fun k => evalHeap (Function.update σ v (.int k)) h thisObj owner body)
            l (u - l).toNat
      | _, _ => none
  | .confined r expr =>
      match evalSingular σ r with
      | some ep => evalHeap σ h thisObj (some ep) expr
      | none => none

/-- `evalHeap` on `.pure e` equals `evalPure σ e`. -/
@[simp]
theorem evalHeap_pure (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (e : PureExpr) :
    evalHeap σ h thisObj owner (.pure e) = evalPure σ e := by
  rw [evalHeap]

/-- `evalHeap` on `HeapExpr.trueExpr` always evaluates to `some (.bool true)`. -/
@[simp]
theorem evalHeap_trueExpr (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) :
    evalHeap σ h thisObj owner HeapExpr.trueExpr = some (.bool true) := by
  rw [HeapExpr.trueExpr_eq, evalHeap_pure, evalPure_boolLit]

/-- Characterization of `evalHeap` on `.and h₁ h₂` returning `some (.bool true)`. -/
theorem evalHeap_and_eq_true (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (h₁ h₂ : HeapExpr) :
    evalHeap σ h thisObj owner (.and h₁ h₂) = some (.bool true) ↔
      evalHeap σ h thisObj owner h₁ = some (.bool true) ∧
      evalHeap σ h thisObj owner h₂ = some (.bool true) := by
  rw [evalHeap]
  cases hv₁ : evalHeap σ h thisObj owner h₁ with
  | none => simp
  | some v₁ =>
      cases v₁ with
      | bool b₁ =>
          cases hv₂ : evalHeap σ h thisObj owner h₂ with
          | none => simp
          | some v₂ =>
              cases v₂ with
              | bool b₂ => simp
              | _ => simp
      | _ => simp

/-- Characterization of short-circuiting `evalHeap` on `.imp h₁ h₂` returning `some (.bool true)`
when `h₁` evaluates to a boolean. -/
theorem evalHeap_imp_eq_true_of_bool (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (h₁ h₂ : HeapExpr) {b₁ : Bool}
    (hb₁ : evalHeap σ h thisObj owner h₁ = some (.bool b₁)) :
    evalHeap σ h thisObj owner (.imp h₁ h₂) = some (.bool true) ↔
      (b₁ = true → evalHeap σ h thisObj owner h₂ = some (.bool true)) := by
  rw [evalHeap, hb₁]
  cases b₁ with
  | false => simp
  | true =>
      simp only [true_implies]
      cases hv₂ : evalHeap σ h thisObj owner h₂ with
      | none => simp
      | some v₂ => cases v₂ <;> simp

/-- Characterization of `evalHeap` on `HeapExpr.forallRange` returning `some (.bool true)`. -/
theorem evalHeap_forallRange_eq_true (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (v : VarName) (lo hi : PureExpr) (body : HeapExpr) :
    evalHeap σ h thisObj owner (.forallRange v lo hi body) = some (.bool true) ↔
      ∃ l u : ℤ, evalPureInt σ lo = some l ∧ evalPureInt σ hi = some u ∧
        ∀ k : ℤ, l ≤ k → k < u →
          evalHeap (Function.update σ v (.int k)) h thisObj owner body = some (.bool true) := by
  rw [evalHeap]
  cases hlo : evalPureInt σ lo with
  | none => simp
  | some l =>
      cases hhi : evalPureInt σ hi with
      | none => simp
      | some u =>
          rw [evalForallList_eq_some_true]
          constructor
          · intro hall
            refine ⟨l, u, rfl, rfl, ?_⟩
            intro k hlk hku
            have hlt : (k - l).toNat < (u - l).toNat := by omega
            have hk : l + ((k - l).toNat : ℤ) = k := by omega
            simpa only [hk] using hall (k - l).toNat hlt
          · rintro ⟨l', u', hl', hu', hall⟩ j hj
            simp only [Option.some.injEq] at hl' hu'
            subst hl'
            subst hu'
            have hlj : l ≤ l + (j : ℤ) := by omega
            have hju : l + (j : ℤ) < u := by omega
            exact hall (l + (j : ℤ)) hlj hju

/-- `evalHeap` on `.confined r expr` evaluates `expr` with confinement owner `r`. -/
theorem evalHeap_confined_eq (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (r : SingularRef) (expr : HeapExpr)
    {ep : RuntimeEndpoint} (hr : evalSingular σ r = some ep) :
    evalHeap σ h thisObj owner (.confined r expr) = evalHeap σ h thisObj (some ep) expr := by
  rw [evalHeap, hr]

/-- `evalHeap` on `.eq h₁ h₂`. -/
theorem evalHeap_eq_eq (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (h₁ h₂ : HeapExpr) :
    evalHeap σ h thisObj owner (.eq h₁ h₂) =
      match evalHeap σ h thisObj owner h₁, evalHeap σ h thisObj owner h₂ with
      | some v₁, some v₂ => some (.bool (decide (v₁ = v₂)))
      | _, _ => none := by
  rw [evalHeap]
  cases evalHeap σ h thisObj owner h₁ <;> cases evalHeap σ h thisObj owner h₂ <;> rfl

/-- `evalHeap` on `.and h₁ h₂`. -/
theorem evalHeap_and_eq (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (h₁ h₂ : HeapExpr) :
    evalHeap σ h thisObj owner (.and h₁ h₂) =
      match evalHeap σ h thisObj owner h₁, evalHeap σ h thisObj owner h₂ with
      | some (.bool b₁), some (.bool b₂) => some (.bool (b₁ && b₂))
      | _, _ => none := by
  rw [evalHeap]
  cases evalHeap σ h thisObj owner h₁ with
  | none => rfl
  | some v₁ =>
      cases v₁ <;>
        (cases evalHeap σ h thisObj owner h₂ with | none => rfl | some v₂ => cases v₂ <;> rfl)

/-- `evalHeap` on `.imp h₁ h₂`. -/
theorem evalHeap_imp_eq (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (h₁ h₂ : HeapExpr) :
    evalHeap σ h thisObj owner (.imp h₁ h₂) =
      match evalHeap σ h thisObj owner h₁ with
      | some (.bool false) => some (.bool true)
      | some (.bool true) =>
          match evalHeap σ h thisObj owner h₂ with
          | some (.bool b₂) => some (.bool b₂)
          | _ => none
      | _ => none := by
  rw [evalHeap]
  cases evalHeap σ h thisObj owner h₁ with
  | none => rfl
  | some v₁ =>
      cases v₁ with
      | bool b₁ =>
          cases b₁ with
          | false => rfl
          | true =>
              cases evalHeap σ h thisObj owner h₂ with
              | none => rfl
              | some v₂ => cases v₂ <;> rfl
      | _ => rfl

/-- `evalHeap` on `.field obj fld`. -/
theorem evalHeap_field_eq (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (obj : HeapExpr) (fld : FieldName) :
    evalHeap σ h thisObj owner (.field obj fld) =
      match evalHeap σ h thisObj owner obj with
      | some (.ref ep) =>
          match owner with
          | none => some (h.fields ep fld)
          | some r => if 0 < h.perms r ep fld then some (h.fields ep fld) else none
      | _ => none := by
  rw [evalHeap]
  cases evalHeap σ h thisObj owner obj with
  | none => rfl
  | some v => cases v <;> rfl

/-- Predicate stating that a heap expression contains no nested `.confined` wrappers (i.e., it is
a plain source heap expression `H` from Figure 1, `main.tex:792`). -/
def HeapExpr.isUnconfined : HeapExpr → Prop
  | .pure _ | .this | .heapCall _ _ _ => True
  | .field obj _ => obj.isUnconfined
  | .famIdx _ idx => idx.isUnconfined
  | .add h₁ h₂ | .sub h₁ h₂ | .eq h₁ h₂ | .le h₁ h₂ | .lt h₁ h₂
  | .and h₁ h₂ | .imp h₁ h₂ => h₁.isUnconfined ∧ h₂.isUnconfined
  | .forallRange _ _ _ body => body.isUnconfined
  | .confined _ _ => False

/-- Pure heap expressions are unconfined. -/
@[simp]
theorem HeapExpr.isUnconfined_pure (e : PureExpr) : (HeapExpr.pure e).isUnconfined := by
  rw [HeapExpr.isUnconfined]
  trivial

/-- Field access `obj.fld` is unconfined whenever `obj` is unconfined. -/
theorem HeapExpr.isUnconfined_field {obj : HeapExpr} {fld : FieldName} (h : obj.isUnconfined) :
    (HeapExpr.field obj fld).isUnconfined := by
  rw [HeapExpr.isUnconfined]
  exact h

/-- Equality `h₁ == h₂` is unconfined whenever both operands are unconfined. -/
theorem HeapExpr.isUnconfined_eq {h₁ h₂ : HeapExpr} (h₁u : h₁.isUnconfined)
    (h₂u : h₂.isUnconfined) : (HeapExpr.eq h₁ h₂).isUnconfined := by
  rw [HeapExpr.isUnconfined]
  exact ⟨h₁u, h₂u⟩

/-- Confined memory framing (`main.tex:897`): evaluating any unconfined source heap expression
`e` in confined mode for endpoint `r` depends solely on `r`'s permissions and on field values
where `r` holds positive permission (`0 < h₁.perms r obj fld`). -/
theorem evalHeap_confined_frame {h₁ h₂ : StratifiedHeap}
    (thisObj : Option RuntimeEndpoint) (r : RuntimeEndpoint)
    (hperm : ∀ obj fld, h₁.perms r obj fld = h₂.perms r obj fld)
    (hfields : ∀ obj fld, 0 < h₁.perms r obj fld → h₁.fields obj fld = h₂.fields obj fld) :
    ∀ (e : HeapExpr), e.isUnconfined → ∀ (σ : Store),
      evalHeap σ h₁ thisObj (some r) e = evalHeap σ h₂ thisObj (some r) e
  | .pure _, _, _ => rfl
  | .this, _, _ => rfl
  | .heapCall _ _ _, _, _ => rfl
  | .field obj fld, huc, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields obj huc σ]
      cases evalHeap σ h₂ thisObj (some r) obj with
      | none => rfl
      | some v =>
          cases v with
          | ref ep =>
              dsimp only
              rw [← hperm ep fld]
              split_ifs with hpos
              · rw [hfields ep fld hpos]
              · rfl
          | _ => rfl
  | .famIdx F idx, huc, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields idx huc σ]
  | .add a b, ⟨ha, hb⟩, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields a ha σ,
        evalHeap_confined_frame thisObj r hperm hfields b hb σ]
  | .sub a b, ⟨ha, hb⟩, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields a ha σ,
        evalHeap_confined_frame thisObj r hperm hfields b hb σ]
  | .eq a b, ⟨ha, hb⟩, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields a ha σ,
        evalHeap_confined_frame thisObj r hperm hfields b hb σ]
  | .le a b, ⟨ha, hb⟩, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields a ha σ,
        evalHeap_confined_frame thisObj r hperm hfields b hb σ]
  | .lt a b, ⟨ha, hb⟩, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields a ha σ,
        evalHeap_confined_frame thisObj r hperm hfields b hb σ]
  | .and a b, ⟨ha, hb⟩, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields a ha σ,
        evalHeap_confined_frame thisObj r hperm hfields b hb σ]
  | .imp a b, ⟨ha, hb⟩, σ => by
      simp only [evalHeap]
      rw [evalHeap_confined_frame thisObj r hperm hfields a ha σ]
      cases evalHeap σ h₂ thisObj (some r) a with
      | none => rfl
      | some va =>
          cases va with
          | bool ba =>
              cases ba with
              | false => rfl
              | true =>
                  dsimp only
                  rw [evalHeap_confined_frame thisObj r hperm hfields b hb σ]
          | _ => rfl
  | .forallRange v lo hi body, huc, σ => by
      simp only [evalHeap]
      cases evalPureInt σ lo with
      | none => rfl
      | some l =>
          cases evalPureInt σ hi with
          | none => rfl
          | some u =>
              dsimp only
              congr 1
              funext k
              exact evalHeap_confined_frame thisObj r hperm hfields body huc
                (Function.update σ v (.int k))
  | .confined _ _, huc, _ => False.elim huc

/-- Substitution lemma for `evalHeap` when substituting a variable `v` by a closed pure expression
`repl` evaluating to `val`. -/
theorem evalHeap_substVar (σ : Store) (h : StratifiedHeap) (thisObj : Option RuntimeEndpoint)
    (v : VarName) (repl : PureExpr) (val : Val) (hrepl : evalPure σ repl = some val)
    (hclosed : repl.freeVars = ∅) :
    ∀ (owner : Option RuntimeEndpoint) (e : HeapExpr),
      evalHeap σ h thisObj owner (e.substVar v repl) =
        evalHeap (Function.update σ v val) h thisObj owner e
  | owner, .pure e => by
      simp only [HeapExpr.substVar_pure, evalHeap_pure]
      exact evalPure_substVar σ v repl val hrepl e
  | _, .this => by rw [HeapExpr.substVar_this, evalHeap, evalHeap]
  | owner, .field obj fld => by
      rw [HeapExpr.substVar_field, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner obj]
  | _, .heapCall _ _ _ => by rw [HeapExpr.substVar_heapCall, evalHeap, evalHeap]
  | owner, .famIdx F idx => by
      rw [HeapExpr.substVar_famIdx, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner idx]
  | owner, .add h₁ h₂ => by
      rw [HeapExpr.substVar_add, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₁,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₂]
  | owner, .sub h₁ h₂ => by
      rw [HeapExpr.substVar_sub, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₁,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₂]
  | owner, .eq h₁ h₂ => by
      rw [HeapExpr.substVar_eq, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₁,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₂]
  | owner, .le h₁ h₂ => by
      rw [HeapExpr.substVar_le, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₁,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₂]
  | owner, .lt h₁ h₂ => by
      rw [HeapExpr.substVar_lt, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₁,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₂]
  | owner, .and h₁ h₂ => by
      rw [HeapExpr.substVar_and, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₁,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₂]
  | owner, .imp h₁ h₂ => by
      rw [HeapExpr.substVar_imp, evalHeap, evalHeap,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₁,
        evalHeap_substVar σ h thisObj v repl val hrepl hclosed owner h₂]
  | owner, .forallRange w lo hi body => by
      rw [HeapExpr.substVar_forallRange, evalHeap, evalHeap]
      have hlo : evalPureInt σ (lo.substVar v repl) =
          evalPureInt (Function.update σ v val) lo := by
        simp only [evalPureInt, evalPure_substVar σ v repl val hrepl lo]
      have hhi : evalPureInt σ (hi.substVar v repl) =
          evalPureInt (Function.update σ v val) hi := by
        simp only [evalPureInt, evalPure_substVar σ v repl val hrepl hi]
      rw [hlo, hhi]
      cases evalPureInt (Function.update σ v val) lo with
      | none => rfl
      | some l =>
          cases evalPureInt (Function.update σ v val) hi with
          | none => rfl
          | some u =>
              dsimp only
              congr 1
              funext k
              by_cases hwv : w = v
              · subst hwv
                simp only [↓reduceIte, Function.update_idem]
              · simp only [hwv, ↓reduceIte]
                have hrepl' : evalPure (Function.update σ w (.int k)) repl = some val := by
                  rw [evalPure_update_of_not_mem _ _ _ _ (by simp [hclosed]), hrepl]
                rw [evalHeap_substVar (Function.update σ w (.int k)) h thisObj v repl val
                  hrepl' hclosed owner body, Function.update_comm (Ne.symm hwv)]
  | owner, .confined r expr => by
      rw [HeapExpr.substVar_confined, evalHeap, evalHeap]
      have hr : evalSingular σ (r.substVar v repl) = evalSingular (Function.update σ v val) r := by
        cases r with
        | singular e => simp [evalSingular]
        | famIdx F idx =>
            simp only [SingularRef.substVar_famIdx, evalSingular, evalPureInt,
              evalPure_substVar σ v repl val hrepl idx]
      rw [hr]
      cases evalSingular (Function.update σ v val) r with
      | none => rfl
      | some ep =>
          exact evalHeap_substVar σ h thisObj v repl val hrepl hclosed (some ep) expr

/-- Separation-logic satisfaction `HoldsRes predEnv σ h owner R` for resource expressions `R`
on stratified heaps (`main.tex:793-794, 830`). -/
def HoldsRes (predEnv : PredName → List Val → Prop)
    (σ : Store) (h : StratifiedHeap) (owner : Option RuntimeEndpoint) : ResExpr → Prop
  | .heap e => evalHeap σ h none owner e = some (.bool true)
  | .perm obj fld amt =>
      ∃ ep q, evalHeap σ h none owner obj = some (.ref ep) ∧
        evalHeap σ h none owner amt = some (.frac q) ∧ 0 ≤ q ∧
        match owner with
        | some r => q ≤ h.perms r ep fld
        | none => ∃ r, q ≤ h.perms r ep fld
  | .star r₁ r₂ =>
      ∃ p₁ p₂, PermMap.Split h.perms p₁ p₂ ∧
        HoldsRes predEnv σ ⟨h.fields, p₁⟩ owner r₁ ∧
        HoldsRes predEnv σ ⟨h.fields, p₂⟩ owner r₂
  | .pred name args =>
      ∃ vals, List.Forall₂ (fun a v => evalHeap σ h none owner a = some v) args vals ∧
        predEnv name vals
  | .imp cond body =>
      evalHeap σ h none owner cond = some (.bool true) → HoldsRes predEnv σ h owner body
  | .qp v lo hi body =>
      ∃ l u ps, evalPureInt σ lo = some l ∧ evalPureInt σ hi = some u ∧
        PermMap.RangeSplit h.perms l u ps ∧
        ∀ k, l ≤ k → k < u →
          HoldsRes predEnv (Function.update σ v (.int k)) ⟨h.fields, ps k⟩ owner body
  | .confined r res =>
      ∃ ep, evalSingular σ r = some ep ∧ HoldsRes predEnv σ h (some ep) res

/-- Characterization of `HoldsRes` on a quantified resource `QP`. -/
theorem holdsRes_qp_iff (predEnv : PredName → List Val → Prop)
    (σ : Store) (h : StratifiedHeap) (owner : Option RuntimeEndpoint)
    (v : VarName) (lo hi : PureExpr) (body : ResExpr) :
    HoldsRes predEnv σ h owner (.qp v lo hi body) ↔
      ∃ l u ps, evalPureInt σ lo = some l ∧ evalPureInt σ hi = some u ∧
        PermMap.RangeSplit h.perms l u ps ∧
        ∀ k, l ≤ k → k < u →
          HoldsRes predEnv (Function.update σ v (.int k)) ⟨h.fields, ps k⟩ owner body := by
  rw [HoldsRes]

/-- Characterization of `HoldsRes` on a separating conjunction `r₁ ** r₂`. -/
theorem holdsRes_star_iff (predEnv : PredName → List Val → Prop)
    (σ : Store) (h : StratifiedHeap) (owner : Option RuntimeEndpoint) (r₁ r₂ : ResExpr) :
    HoldsRes predEnv σ h owner (.star r₁ r₂) ↔
      ∃ p₁ p₂, PermMap.Split h.perms p₁ p₂ ∧
        HoldsRes predEnv σ ⟨h.fields, p₁⟩ owner r₁ ∧
        HoldsRes predEnv σ ⟨h.fields, p₂⟩ owner r₂ := by
  rw [HoldsRes]

/-- Characterization of `HoldsRes` on a confined resource `⦃res⦄_r`. -/
theorem holdsRes_confined_iff (predEnv : PredName → List Val → Prop)
    (σ : Store) (h : StratifiedHeap) (owner : Option RuntimeEndpoint)
    (r : SingularRef) (res : ResExpr) :
    HoldsRes predEnv σ h owner (.confined r res) ↔
      ∃ ep, evalSingular σ r = some ep ∧ HoldsRes predEnv σ h (some ep) res := by
  rw [HoldsRes]

/-- Characterization of `HoldsRes` on a confined permission `Perm(obj.fld, amt)` under `some r`. -/
theorem holdsRes_perm_confined_iff (predEnv : PredName → List Val → Prop)
    (σ : Store) (h : StratifiedHeap) (r : RuntimeEndpoint)
    (obj : HeapExpr) (fld : FieldName) (amt : HeapExpr) :
    HoldsRes predEnv σ h (some r) (.perm obj fld amt) ↔
      ∃ ep q, evalHeap σ h none (some r) obj = some (.ref ep) ∧
        evalHeap σ h none (some r) amt = some (.frac q) ∧ 0 ≤ q ∧ q ≤ h.perms r ep fld := by
  rw [HoldsRes]

end Papers.arxiv_2502_15382
