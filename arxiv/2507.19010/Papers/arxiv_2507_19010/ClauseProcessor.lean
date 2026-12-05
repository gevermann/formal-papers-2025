module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Manjrekar, "On Automating Proofs of
   Multiplier Adder Trees using the RTL Books", arXiv:2507.19010,
   https://arxiv.org/abs/2507.19010v1, DOI: https://doi.org/10.4204/EPTCS.423.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19010.BitwiseAST
public import Papers.arxiv_2507_19010.CompressionTree

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# The `ctv-cp` Clause Processor and End-to-End `8 × 8` Compression Verification

This module formalizes under standard Lean axioms the core normalizing transformations,
deferred `integerp` hypothesis resolution, main equality-checking decision procedure `ctv-cp`,
and end-to-end verification of the `8 × 8` compression tree lemma (`compress-lemma-8x8`) from
Sections 1 and 2 of Mayank Manjrekar, *On Automating Proofs of Multiplier Adder Trees using the
RTL Books* (`arXiv:2507.19010v1`, EPTCS 423, 2025, pp. 51–55).

## Main declarations

* `Papers.arxiv_2507_19010.normBvf`, `Papers.arxiv_2507_19010.sortBvfsl`, and
  `Papers.arxiv_2507_19010.dropZeroBvfsl`: canonical normalization and sorting of bit-vector
  formulas (`Bvf`) and weighted formula lists (`Bvfsl`), proved sound via `normBvf_interp`,
  `sortBvfsl_interp`, and `dropZeroBvfsl_interp`.
* `Papers.arxiv_2507_19010.reduceAdd3` and `Papers.arxiv_2507_19010.reduceAdd3_interp`:
  Transformation 1, matching `((:fas a b c) k)` with `((:fac a b c) (k + 1))` across `Bvfsl`
  and replacing them with `(a k)`, `(b k)`, `(c k)` until fixpoint, proved identically sound on `ℤ`.
* `Papers.arxiv_2507_19010.reduceAdd3Mod` and
  `Papers.arxiv_2507_19010.reduceAdd3Mod_interp_modEq`: width-`w` modular Add-3 normalization
  combining exact `reduceAdd3` with top-bit (`w - 1`) `fas` expansion and truncation modulo `2 ^ w`.
* `Papers.arxiv_2507_19010.substBv`, `Papers.arxiv_2507_19010.substBvf`,
  `Papers.arxiv_2507_19010.substBvfs`, `Papers.arxiv_2507_19010.substBvfsl`, and
  `Papers.arxiv_2507_19010.substBvfsl_sound`: Transformation 2, applying a substitution to a
  `Bvfsl` via `getNthBit` and proved sound against `applySubstEnv`.
* `Papers.arxiv_2507_19010.ctvCpRunStackExact`, `Papers.arxiv_2507_19010.ctvCpRunStack`,
  `Papers.arxiv_2507_19010.ctvCpNorm`, `Papers.arxiv_2507_19010.ctvCpCheck`, and
  `Papers.arxiv_2507_19010.ctvCpCheck_sound`: main bottom-up `ctv-cp` normalization loop and
  end-to-end semantic equality soundness theorem.
* `Papers.arxiv_2507_19010.RtlExpr.evalOpt`, `Papers.arxiv_2507_19010.isRtlIntExpr`,
  `Papers.arxiv_2507_19010.checkDeferredIntObls`, and
  `Papers.arxiv_2507_19010.ctvCpCheckWithHyps_sound`: deferred `integerp` side-condition
  tracking and syntactic discharge across substitutions.
* `Papers.arxiv_2507_19010.compressExpr8x8`, `Papers.arxiv_2507_19010.compressRhsExpr8x8`,
  and `Papers.arxiv_2507_19010.compressLemma8x8_by_ctvCp`: AST representation of the `8 × 8`
  compression tree and automated proof of `compressLemma8x8` directly via `ctvCpCheck_sound`.

## Source correspondence

* Section 2, Transformation 1 (Add-3 matching, normalization, and sorting): `normBvf`,
  `sortBvfsl`, `dropZeroBvfsl`, `reduceAdd3`, `reduceAdd3_interp`, `reduceAdd3Mod`,
  `reduceAdd3Mod_interp_modEq`.
* Section 2, Transformation 2 (substitution step via `get-nth-bit`): `substBv`, `substBvf`,
  `substBvfs`, `substBvfsl`, `substBvfsl_sound`.
* Section 2, `ctv-cp` stack loop and LHS/RHS equality check: `ctvCpRunStack`, `ctvCpNorm`,
  `ctvCpCheck`, `ctvCpCheck_sound`.
* Section 2, deferred `integerp` side-conditions and syntactic resolution: `RtlExpr.evalOpt`,
  `isRtlIntExpr`, `collectIntOblVars`, `runIntOblStack`, `checkDeferredIntObls`,
  `ctvCpCheckWithHyps_sound`.
* Section 1, ACL2 `compress-lemma-8x8`: `compressExpr8x8`, `compressExpr8x8LetStar`,
  `compressRhsExpr8x8`, `compressExpr8x8_ctvCpCheck`, `compressLemma8x8_by_ctvCp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19010

/-! ### Total ordering and canonical normalization of `Bvf` and `Bvfsl` -/

/-- Constructor tag used for fast total comparison of `RtlExpr` values. -/
def rtlCtorTag : RtlExpr → ℕ
  | .var _ => 0 | .const _ => 1 | .add _ _ => 2 | .logxor _ _ => 3 | .logior _ _ => 4
  | .logand _ _ => 5 | .ash _ _ => 6 | .bits _ _ _ => 7 | .setbits _ _ _ _ _ => 8
  | .bitn _ _ => 9 | .letApp _ _ => 10

mutual
  /-- Structural total comparison on `RtlExpr`. -/
  def cmpRtlExpr : RtlExpr → RtlExpr → Ordering
    | .var x, .var y => compare x y | .const m, .const n => compare m n
    | .add a₁ b₁, .add a₂ b₂ => (cmpRtlExpr a₁ a₂).then (cmpRtlExpr b₁ b₂)
    | .logxor a₁ b₁, .logxor a₂ b₂ => (cmpRtlExpr a₁ a₂).then (cmpRtlExpr b₁ b₂)
    | .logior a₁ b₁, .logior a₂ b₂ => (cmpRtlExpr a₁ a₂).then (cmpRtlExpr b₁ b₂)
    | .logand a₁ b₁, .logand a₂ b₂ => (cmpRtlExpr a₁ a₂).then (cmpRtlExpr b₁ b₂)
    | .ash a₁ s₁, .ash a₂ s₂ => (cmpRtlExpr a₁ a₂).then (compare s₁ s₂)
    | .bits a₁ h₁ l₁, .bits a₂ h₂ l₂ =>
      ((cmpRtlExpr a₁ a₂).then (compare h₁ h₂)).then (compare l₁ l₂)
    | .setbits d₁ w₁ h₁ l₁ s₁, .setbits d₂ w₂ h₂ l₂ s₂ =>
      ((((cmpRtlExpr d₁ d₂).then (compare w₁ w₂)).then (compare h₁ h₂)).then
        (compare l₁ l₂)).then (cmpRtlExpr s₁ s₂)
    | .bitn a₁ p₁, .bitn a₂ p₂ => (cmpRtlExpr a₁ a₂).then (compare p₁ p₂)
    | .letApp σ₁ e₁, .letApp σ₂ e₂ => (cmpSubst σ₁ σ₂).then (cmpRtlExpr e₁ e₂)
    | a, b => compare (rtlCtorTag a) (rtlCtorTag b)

  /-- Structural total comparison on substitutions `Subst`. -/
  def cmpSubst : Subst → Subst → Ordering
    | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
    | (k₁, v₁) :: t₁, (k₂, v₂) :: t₂ =>
      ((compare k₁ k₂).then (cmpRtlExpr v₁ v₂)).then (cmpSubst t₁ t₂)
end

/-- Structural total comparison on atomic bits `Bv`, comparing bit position before expression. -/
def cmpBv : Bv → Bv → Ordering
  | .v0, .v0 => .eq | .v0, _ => .lt | .v1, .v0 => .gt | .v1, .v1 => .eq | .v1, .bit _ _ => .lt
  | .bit t₁ p₁, .bit t₂ p₂ => (compare p₁ p₂).then (cmpRtlExpr t₁ t₂) | .bit _ _, _ => .gt

/-- Structural total comparison on bit-vector formulas `Bvf`. -/
def cmpBvf : Bvf → Bvf → Ordering
  | .bv b₁, .bv b₂ => cmpBv b₁ b₂ | .bv _, _ => .lt | .fas _ _ _, .bv _ => .gt
  | .fas a₁ b₁ c₁, .fas a₂ b₂ c₂ => ((cmpBvf a₁ a₂).then (cmpBvf b₁ b₂)).then (cmpBvf c₁ c₂)
  | .fas _ _ _, .fac _ _ _ => .lt
  | .fac a₁ b₁ c₁, .fac a₂ b₂ c₂ => ((cmpBvf a₁ a₂).then (cmpBvf b₁ b₂)).then (cmpBvf c₁ c₂)
  | .fac _ _ _, _ => .gt

/-- Total comparison on weighted bit-vector formulas `Bvfs`, comparing weight first. -/
def cmpBvfs (x y : Bvfs) : Ordering := (compare x.weight y.weight).then (cmpBvf x.bvf y.bvf)

/-- Boolean `≤` order derived from `cmpBvfs`. -/
def bvfsLe (x y : Bvfs) : Bool := cmpBvfs x y != .gt

/-- Two-element compare-and-swap on `Bvf` using `cmpBvf`. -/
def sortTwoBvf (a b : Bvf) : Bvf × Bvf := if cmpBvf a b == .gt then (b, a) else (a, b)

/-- Three-element sorting network on `Bvf` using `sortTwoBvf`. -/
def sortThreeBvf (a b c : Bvf) : Bvf × Bvf × Bvf :=
  let p₁ := sortTwoBvf a b; let p₂ := sortTwoBvf p₁.2 c; let p₃ := sortTwoBvf p₁.1 p₂.1
  (p₃.1, p₃.2, p₂.2)

/-- Canonicalize a `Bvf` by sorting the three arguments of `.fas` and `.fac` nodes and folding
constant-zero or duplicate symmetric inputs. -/
def normBvf : Bvf → Bvf
  | .bv b => .bv b
  | .fas a b c =>
    let t := sortThreeBvf (normBvf a) (normBvf b) (normBvf c)
    if t.1 == .bv .v0 && t.2.1 == .bv .v0 then t.2.2
    else if t.1 == t.2.1 then t.2.2 else if t.2.1 == t.2.2 then t.1 else .fas t.1 t.2.1 t.2.2
  | .fac a b c =>
    let t := sortThreeBvf (normBvf a) (normBvf b) (normBvf c)
    if t.1 == .bv .v0 && t.2.1 == .bv .v0 then .bv .v0
    else if t.1 == t.2.1 then t.1 else if t.2.1 == t.2.2 then t.2.1 else .fac t.1 t.2.1 t.2.2

/-- Normalize the `bvf` component of a `Bvfs` while preserving its `weight`. -/
def normBvfs (x : Bvfs) : Bvfs := ⟨normBvf x.bvf, x.weight⟩

private lemma compressorSum_comm12 (x y z : ℤ) :
    compressorSum x y z = compressorSum y x z := by
  refine eq_of_bitn_eq fun k ↦ ?_; simp only [bitn_compressorSum]
  rcases bitn_zero_or_one x k with hx | hx <;> rcases bitn_zero_or_one y k with hy | hy <;>
    rcases bitn_zero_or_one z k with hz | hz <;>
    simp only [compressorSum_def, hx, hy, hz] <;> decide

private lemma compressorSum_comm23 (x y z : ℤ) :
    compressorSum x y z = compressorSum x z y := by
  refine eq_of_bitn_eq fun k ↦ ?_; simp only [bitn_compressorSum]
  rcases bitn_zero_or_one x k with hx | hx <;> rcases bitn_zero_or_one y k with hy | hy <;>
    rcases bitn_zero_or_one z k with hz | hz <;>
    simp only [compressorSum_def, hx, hy, hz] <;> decide

private lemma compressorCarry_comm12 (x y z : ℤ) :
    compressorCarry x y z = compressorCarry y x z := by
  refine eq_of_bitn_eq fun k ↦ ?_; simp only [bitn_compressorCarry]
  rcases bitn_zero_or_one x k with hx | hx <;> rcases bitn_zero_or_one y k with hy | hy <;>
    rcases bitn_zero_or_one z k with hz | hz <;>
    simp only [compressorCarry_def, hx, hy, hz] <;> decide

private lemma compressorCarry_comm23 (x y z : ℤ) :
    compressorCarry x y z = compressorCarry x z y := by
  refine eq_of_bitn_eq fun k ↦ ?_; simp only [bitn_compressorCarry]
  rcases bitn_zero_or_one x k with hx | hx <;> rcases bitn_zero_or_one y k with hy | hy <;>
    rcases bitn_zero_or_one z k with hz | hz <;>
    simp only [compressorCarry_def, hx, hy, hz] <;> decide

private lemma compressorSum_sortTwo (env : String → ℤ) (a b : Bvf) (z : ℤ) :
    compressorSum ((sortTwoBvf a b).1.interp env) ((sortTwoBvf a b).2.interp env) z =
      compressorSum (a.interp env) (b.interp env) z := by
  rw [sortTwoBvf]; split_ifs; · exact compressorSum_comm12 _ _ _
  · rfl

private lemma compressorCarry_sortTwo (env : String → ℤ) (a b : Bvf) (z : ℤ) :
    compressorCarry ((sortTwoBvf a b).1.interp env) ((sortTwoBvf a b).2.interp env) z =
      compressorCarry (a.interp env) (b.interp env) z := by
  rw [sortTwoBvf]; split_ifs; · exact compressorCarry_comm12 _ _ _
  · rfl

private lemma compressorSum_sortThree (env : String → ℤ) (a b c : Bvf) :
    let t := sortThreeBvf a b c
    compressorSum (t.1.interp env) (t.2.1.interp env) (t.2.2.interp env) =
      compressorSum (a.interp env) (b.interp env) (c.interp env) := by
  dsimp only [sortThreeBvf]
  rw [compressorSum_sortTwo, compressorSum_comm12, compressorSum_comm23,
    compressorSum_sortTwo, compressorSum_comm23, compressorSum_comm12, compressorSum_sortTwo]

private lemma compressorCarry_sortThree (env : String → ℤ) (a b c : Bvf) :
    let t := sortThreeBvf a b c
    compressorCarry (t.1.interp env) (t.2.1.interp env) (t.2.2.interp env) =
      compressorCarry (a.interp env) (b.interp env) (c.interp env) := by
  dsimp only [sortThreeBvf]
  rw [compressorCarry_sortTwo, compressorCarry_comm12, compressorCarry_comm23,
    compressorCarry_sortTwo, compressorCarry_comm23, compressorCarry_comm12,
    compressorCarry_sortTwo]

private lemma compressorSum_dup12 {v w : ℤ} (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1) :
    compressorSum v v w = w := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp only [compressorSum_def] <;> decide

private lemma compressorSum_dup23 {v w : ℤ} (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1) :
    compressorSum v w w = v := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp only [compressorSum_def] <;> decide

private lemma compressorCarry_dup12 {v w : ℤ} (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1) :
    compressorCarry v v w = v := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp only [compressorCarry_def] <;> decide

private lemma compressorCarry_dup23 {v w : ℤ} (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1) :
    compressorCarry v w w = w := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp only [compressorCarry_def] <;> decide

/-- Canonical normalization of a `Bvf` preserves its integer interpretation in every environment. -/
theorem normBvf_interp (env : String → ℤ) :
    ∀ x : Bvf, (normBvf x).interp env = x.interp env
  | .bv _ => rfl
  | .fas a b c => by
    have iha := normBvf_interp env a; have ihb := normBvf_interp env b
    have ihc := normBvf_interp env c; rw [normBvf]
    set t := sortThreeBvf (normBvf a) (normBvf b) (normBvf c)
    have hbase : compressorSum (t.1.interp env) (t.2.1.interp env) (t.2.2.interp env) =
        (Bvf.fas a b c).interp env := by
      rw [compressorSum_sortThree, iha, ihb, ihc, bvf_interp_fas]
    split_ifs with h0 h12 h23
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rw [← hbase, h0.1, h0.2, bvf_interp_bv, bv_interp_v0]
      exact (compressorSum_dup12 (Or.inl rfl) (bvf_interp_zero_or_one env t.2.2)).symm
    · simp only [beq_iff_eq] at h12; rw [← hbase, h12]
      exact (compressorSum_dup12 (bvf_interp_zero_or_one env t.2.1)
        (bvf_interp_zero_or_one env t.2.2)).symm
    · simp only [beq_iff_eq] at h23; rw [← hbase, h23]
      exact (compressorSum_dup23 (bvf_interp_zero_or_one env t.1)
        (bvf_interp_zero_or_one env t.2.2)).symm
    · rw [bvf_interp_fas, hbase]
  | .fac a b c => by
    have iha := normBvf_interp env a; have ihb := normBvf_interp env b
    have ihc := normBvf_interp env c; rw [normBvf]
    set t := sortThreeBvf (normBvf a) (normBvf b) (normBvf c)
    have hbase : compressorCarry (t.1.interp env) (t.2.1.interp env) (t.2.2.interp env) =
        (Bvf.fac a b c).interp env := by
      rw [compressorCarry_sortThree, iha, ihb, ihc, bvf_interp_fac]
    split_ifs with h0 h12 h23
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rw [← hbase, h0.1, h0.2, bvf_interp_bv, bv_interp_v0]
      exact (compressorCarry_dup12 (Or.inl rfl) (bvf_interp_zero_or_one env t.2.2)).symm
    · simp only [beq_iff_eq] at h12; rw [← hbase, h12]
      exact (compressorCarry_dup12 (bvf_interp_zero_or_one env t.2.1)
        (bvf_interp_zero_or_one env t.2.2)).symm
    · simp only [beq_iff_eq] at h23; rw [← hbase, h23]
      exact (compressorCarry_dup23 (bvf_interp_zero_or_one env t.1)
        (bvf_interp_zero_or_one env t.2.2)).symm
    · rw [bvf_interp_fac, hbase]

/-- Normalizing a weighted `Bvfs` preserves its integer interpretation. -/
theorem normBvfs_interp (env : String → ℤ) (x : Bvfs) :
    (normBvfs x).interp env = x.interp env := by
  rw [normBvfs, bvfs_interp_def, bvfs_interp_def, normBvf_interp]

/-- Normalize every entry of a `Bvfsl`. -/
def mapNormBvfs (xs : Bvfsl) : Bvfsl := xs.map normBvfs

/-- Normalizing every entry of a `Bvfsl` preserves its integer interpretation. -/
theorem mapNormBvfs_interp (env : String → ℤ) (xs : Bvfsl) :
    Bvfsl.interp env (mapNormBvfs xs) = Bvfsl.interp env xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mapNormBvfs, List.map_cons, bvfsl_interp_cons, bvfsl_interp_cons, normBvfs_interp]
    exact congrArg (_ + ·) ih

/-- Any permutation of a `Bvfsl` has the same integer interpretation. -/
theorem bvfsl_interp_perm (env : String → ℤ) {xs ys : Bvfsl} (h : xs.Perm ys) :
    xs.interp env = ys.interp env := by
  induction h with
  | nil => rfl | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [bvfsl_interp_cons]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma bvfsl_interp_reverseAux (env : String → ℤ) (l r : Bvfsl) :
    Bvfsl.interp env (List.reverseAux l r) = Bvfsl.interp env l + Bvfsl.interp env r := by
  induction l generalizing r with
  | nil => simp [List.reverseAux]
  | cons a l ih => rw [List.reverseAux, ih (a :: r), bvfsl_interp_cons, bvfsl_interp_cons]; ring

private lemma perm_cons_append {α : Type*} (a : α) :
    ∀ l r : List α, (l ++ a :: r).Perm (a :: l ++ r)
  | [], _ => List.Perm.refl _
  | x :: l, r => (List.Perm.cons x (perm_cons_append a l r)).trans (List.Perm.swap a x _)

private lemma reverseAux_perm {α : Type*} (l r : List α) :
    (List.reverseAux l r).Perm (l ++ r) := by
  induction l generalizing r with
  | nil => exact List.Perm.refl _
  | cons a l ih => rw [List.reverseAux]; exact (ih (a :: r)).trans (perm_cons_append a l r)

/-- Fuel-bounded tail-recursive merge of two `Bvfsl` lists ordered by `bvfsLe`. -/
def mergeBvfslFuel : ℕ → Bvfsl → Bvfsl → Bvfsl → Bvfsl
  | 0, acc, xs, ys => List.reverseAux acc (xs ++ ys)
  | _ + 1, acc, [], ys => List.reverseAux acc ys
  | _ + 1, acc, x :: xs, [] => List.reverseAux acc (x :: xs)
  | fuel + 1, acc, x :: xs, y :: ys =>
    if bvfsLe x y then mergeBvfslFuel fuel (x :: acc) xs (y :: ys)
    else mergeBvfslFuel fuel (y :: acc) (x :: xs) ys

/-- Merge two `Bvfsl` lists. -/
def mergeBvfsl (xs ys : Bvfsl) : Bvfsl := mergeBvfslFuel (xs.length + ys.length) [] xs ys

private lemma mergeBvfslFuel_perm :
    ∀ (fuel : ℕ) (acc xs ys : Bvfsl), (mergeBvfslFuel fuel acc xs ys).Perm (acc ++ xs ++ ys)
  | 0, acc, xs, ys => by rw [mergeBvfslFuel, List.append_assoc]; exact reverseAux_perm acc _
  | _ + 1, acc, [], ys => by rw [mergeBvfslFuel, List.append_nil]; exact reverseAux_perm acc ys
  | _ + 1, acc, x :: xs, [] => by
    rw [mergeBvfslFuel, List.append_nil]; exact reverseAux_perm acc (x :: xs)
  | fuel + 1, acc, x :: xs, y :: ys => by
    rw [mergeBvfslFuel]; split_ifs
    · exact (mergeBvfslFuel_perm fuel (x :: acc) xs (y :: ys)).trans
        (List.Perm.append_right (y :: ys) (perm_cons_append x acc xs).symm)
    · have ih := mergeBvfslFuel_perm fuel (y :: acc) (x :: xs) ys; rw [List.append_assoc]
      have h1 : ((y :: acc) ++ (x :: xs) ++ ys).Perm (acc ++ y :: (x :: xs ++ ys)) := by
        rw [List.append_assoc]; exact (perm_cons_append y acc (x :: xs ++ ys)).symm
      exact ih.trans (h1.trans (List.Perm.append_left acc (perm_cons_append y (x :: xs) ys).symm))

/-- Tail-recursive pairwise merge pass over a list of runs. -/
def mergePairsAux (acc : List Bvfsl) : List Bvfsl → List Bvfsl
  | [] => List.reverseAux acc [] | [r] => List.reverseAux (r :: acc) []
  | r₁ :: r₂ :: rest => mergePairsAux (mergeBvfsl r₁ r₂ :: acc) rest

private lemma mergePairsAux_flatten_perm (acc runs : List Bvfsl) :
    (mergePairsAux acc runs).flatten.Perm (acc.flatten ++ runs.flatten) := by
  match runs with
  | [] =>
    rw [mergePairsAux, List.flatten_nil, List.append_nil]
    have hp := reverseAux_perm acc []; rw [List.append_nil] at hp; exact hp.flatten
  | [r] =>
    rw [mergePairsAux]; have hp := reverseAux_perm (r :: acc) []; rw [List.append_nil] at hp
    have hf := hp.flatten; simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf ⊢
    exact hf.trans List.perm_append_comm
  | r₁ :: r₂ :: rest =>
    rw [mergePairsAux]; have ih := mergePairsAux_flatten_perm (mergeBvfsl r₁ r₂ :: acc) rest
    have hm : (mergeBvfsl r₁ r₂).Perm (r₁ ++ r₂) := by
      rw [mergeBvfsl]; simpa using mergeBvfslFuel_perm (r₁.length + r₂.length) [] r₁ r₂
    simp only [List.flatten_cons] at ih ⊢
    have h1 : ((mergeBvfsl r₁ r₂ ++ acc.flatten) ++ rest.flatten).Perm
        ((acc.flatten ++ mergeBvfsl r₁ r₂) ++ rest.flatten) :=
      List.Perm.append_right rest.flatten List.perm_append_comm
    have h2 : ((acc.flatten ++ mergeBvfsl r₁ r₂) ++ rest.flatten).Perm
        (acc.flatten ++ (mergeBvfsl r₁ r₂ ++ rest.flatten)) := by rw [List.append_assoc]
    have h3 : (acc.flatten ++ (mergeBvfsl r₁ r₂ ++ rest.flatten)).Perm
        (acc.flatten ++ (r₁ ++ (r₂ ++ rest.flatten))) := by
      rw [← List.append_assoc r₁]
      exact List.Perm.append_left acc.flatten (List.Perm.append_right rest.flatten hm)
    exact ih.trans (h1.trans (h2.trans h3))

/-- Repeatedly merge runs in `runs` using `fuel` pairwise passes. -/
def mergeAllFuel : ℕ → List Bvfsl → Bvfsl
  | _, [] => [] | _, [r] => r | 0, r₁ :: r₂ :: rs => r₁ ++ r₂ ++ rs.flatten
  | fuel + 1, r₁ :: r₂ :: rs => mergeAllFuel fuel (mergePairsAux [] (r₁ :: r₂ :: rs))

private lemma mergeAllFuel_perm :
    ∀ (fuel : ℕ) (runs : List Bvfsl), (mergeAllFuel fuel runs).Perm runs.flatten
  | 0, [] => List.Perm.refl _ | 0, [r] => by simp [mergeAllFuel]
  | 0, r₁ :: r₂ :: rs => by simp [mergeAllFuel, List.append_assoc]
  | _ + 1, [] => List.Perm.refl _ | _ + 1, [r] => by simp [mergeAllFuel]
  | fuel + 1, r₁ :: r₂ :: rs => by
    rw [mergeAllFuel]; have hp := mergePairsAux_flatten_perm [] (r₁ :: r₂ :: rs)
    simp only [List.flatten_nil, List.nil_append] at hp; exact (mergeAllFuel_perm fuel _).trans hp

private lemma flatten_map_singleton (xs : Bvfsl) : (xs.map ([·])).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.singleton_append]; exact congrArg (x :: ·) ih

/-- Sort a `Bvfsl` canonically using bottom-up merge sort. -/
def sortBvfsl (xs : Bvfsl) : Bvfsl := mergeAllFuel xs.length (xs.map ([·]))

/-- Sorting a `Bvfsl` produces a permutation of the input list. -/
theorem sortBvfsl_perm (xs : Bvfsl) : (sortBvfsl xs).Perm xs := by
  rw [sortBvfsl]; have h1 := mergeAllFuel_perm xs.length (xs.map ([·]))
  rwa [flatten_map_singleton] at h1

/-- Sorting a `Bvfsl` preserves its integer interpretation in every environment. -/
theorem sortBvfsl_interp (env : String → ℤ) (xs : Bvfsl) :
    (sortBvfsl xs).interp env = xs.interp env := bvfsl_interp_perm env (sortBvfsl_perm xs)

/-- Drop constant-zero atomic entries (`Bvf.bv .v0`) from a `Bvfsl`. -/
def dropZeroBvfsl (xs : Bvfsl) : Bvfsl := xs.filter fun x ↦ x.bvf != .bv .v0

/-- Dropping constant-zero terms preserves the integer interpretation of a `Bvfsl`. -/
theorem dropZeroBvfsl_interp (env : String → ℤ) (xs : Bvfsl) :
    (dropZeroBvfsl xs).interp env = xs.interp env := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [dropZeroBvfsl] at ih ⊢; rw [List.filter_cons]; split_ifs with h
    · rw [bvfsl_interp_cons, bvfsl_interp_cons]; exact congrArg (_ + ·) ih
    · simp only [bne_iff_ne, ne_eq] at h
      have hx : x.interp env = 0 := by
        rw [bvfs_interp_def, of_not_not h, bvf_interp_bv, bv_interp_v0]; simp
      rw [bvfsl_interp_cons, hx, zero_add]; exact ih

/-- Drop terms whose weight is at least `w` (vanishing modulo `2 ^ w`). -/
def dropHighBvfsl (w : ℕ) (xs : Bvfsl) : Bvfsl := xs.filter fun x ↦ x.weight < w

private lemma bvfs_interp_mod_eq_zero_of_le {w : ℕ} {x : Bvfs} (hw : w ≤ x.weight)
    (env : String → ℤ) : x.interp env % (2 ^ w : ℤ) = 0 := by
  rw [bvfs_interp_eq_mul_pow, show (2 ^ x.weight : ℤ) = 2 ^ (x.weight - w) * 2 ^ w by
    rw [← pow_add, Nat.sub_add_cancel hw], ← mul_assoc]
  exact Int.mul_emod_left _ _

/-- Dropping terms with weight `≥ w` preserves `Bvfsl.interp` modulo `2 ^ w`. -/
theorem dropHighBvfsl_interp_modEq (w : ℕ) (env : String → ℤ) (xs : Bvfsl) :
    (dropHighBvfsl w xs).interp env % (2 ^ w : ℤ) = xs.interp env % (2 ^ w : ℤ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [dropHighBvfsl] at ih ⊢; rw [List.filter_cons]; split_ifs with h
    · rw [bvfsl_interp_cons, bvfsl_interp_cons, Int.add_emod, ih, ← Int.add_emod]
    · simp only [decide_eq_true_eq, not_lt] at h
      rw [bvfsl_interp_cons, Int.add_emod, bvfs_interp_mod_eq_zero_of_le h env, zero_add,
        Int.emod_emod]; exact ih

/-! ### Transformation 1: Add-3 compressor rewriting (`reduceAdd3` and `reduceAdd3Mod`) -/

/-- Structural AST size of a `Bvf`, strictly decreasing under Add-3 reductions. -/
def bvfSize : Bvf → ℕ
  | .bv _ => 1 | .fas a b c => bvfSize a + bvfSize b + bvfSize c + 1
  | .fac a b c => bvfSize a + bvfSize b + bvfSize c + 1

/-- Total AST size of all formulas in a `Bvfsl`. -/
def bvfslSize : Bvfsl → ℕ | [] => 0 | x :: xs => bvfSize x.bvf + bvfslSize xs

private lemma bvfSize_pos (x : Bvf) : 0 < bvfSize x := by cases x <;> simp [bvfSize]

private lemma bvfslSize_perm {xs ys : Bvfsl} (h : xs.Perm ys) : bvfslSize xs = bvfslSize ys := by
  induction h with
  | nil => rfl | cons _ _ ih => simp [bvfslSize, ih]
  | swap _ _ _ => simp [bvfslSize]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma bvfslSize_reverseAux (l r : Bvfsl) :
    bvfslSize (List.reverseAux l r) = bvfslSize l + bvfslSize r := by
  induction l generalizing r with
  | nil => simp [List.reverseAux, bvfslSize]
  | cons a l ih => rw [List.reverseAux, ih (a :: r), bvfslSize, bvfslSize]; omega

private lemma sortTwoBvf_size (a b : Bvf) :
    bvfSize (sortTwoBvf a b).1 + bvfSize (sortTwoBvf a b).2 = bvfSize a + bvfSize b := by
  rw [sortTwoBvf]; cases cmpBvf a b == .gt <;> simp [Nat.add_comm]

private lemma sortThreeBvf_size (a b c : Bvf) :
    let t := sortThreeBvf a b c
    bvfSize t.1 + bvfSize t.2.1 + bvfSize t.2.2 = bvfSize a + bvfSize b + bvfSize c := by
  dsimp only [sortThreeBvf]
  have h₁ := sortTwoBvf_size a b; have h₂ := sortTwoBvf_size (sortTwoBvf a b).2 c
  have h₃ := sortTwoBvf_size (sortTwoBvf a b).1 (sortTwoBvf (sortTwoBvf a b).2 c).1; omega

private lemma normBvf_size_le : ∀ x : Bvf, bvfSize (normBvf x) ≤ bvfSize x
  | .bv _ => le_rfl
  | .fas a b c => by
    have ha := normBvf_size_le a; have hb := normBvf_size_le b; have hc := normBvf_size_le c
    rw [normBvf]; have hsort := sortThreeBvf_size (normBvf a) (normBvf b) (normBvf c)
    dsimp only at hsort; split_ifs <;> simp only [bvfSize] <;> omega
  | .fac a b c => by
    have ha := normBvf_size_le a; have hb := normBvf_size_le b; have hc := normBvf_size_le c
    rw [normBvf]; have hsort := sortThreeBvf_size (normBvf a) (normBvf b) (normBvf c)
    dsimp only at hsort; split_ifs <;> simp only [bvfSize] <;> omega

private lemma mapNormBvfs_size_le (xs : Bvfsl) : bvfslSize (mapNormBvfs xs) ≤ bvfslSize xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [mapNormBvfs, List.map_cons, bvfslSize, normBvfs]
    exact Nat.add_le_add (normBvf_size_le x.bvf) ih

private lemma dropZeroBvfsl_size_le (xs : Bvfsl) : bvfslSize (dropZeroBvfsl xs) ≤ bvfslSize xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [dropZeroBvfsl] at ih ⊢; rw [List.filter_cons]; split_ifs <;> simp only [bvfslSize] <;> omega

/-- Tail-recursive search removing the first occurrence of `⟨.fac a b c, w⟩` in `xs`. -/
def extractFacAux (a b c : Bvf) (w : ℕ) (acc : Bvfsl) : Bvfsl → Option Bvfsl
  | [] => none
  | y :: ys =>
    if y.weight == w && y.bvf == .fac a b c then some (List.reverseAux acc ys)
    else extractFacAux a b c w (y :: acc) ys

/-- Search for and remove the first occurrence of `⟨.fac a b c, w⟩` in `xs`. -/
def extractFac (a b c : Bvf) (w : ℕ) (xs : Bvfsl) : Option Bvfsl :=
  extractFacAux a b c w [] xs

private lemma extractFacAux_perm {a b c : Bvf} {w : ℕ} :
    ∀ {acc xs ys : Bvfsl}, extractFacAux a b c w acc xs = some ys →
      (acc ++ xs).Perm (⟨.fac a b c, w⟩ :: ys)
  | _, [], _, h => by simp [extractFacAux] at h
  | acc, y :: ys, zs, h => by
    simp only [extractFacAux] at h; split_ifs at h with heq
    · cases h; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      have hy : y = ⟨.fac a b c, w⟩ := by ext <;> simp [heq.1, heq.2]
      rw [hy]
      exact (perm_cons_append ⟨.fac a b c, w⟩ acc ys).trans
        (List.Perm.cons _ (reverseAux_perm acc ys).symm)
    · exact (perm_cons_append y acc ys).trans (extractFacAux_perm h)

/-- Whenever `extractFac a b c w xs = some ys`, `xs` is a permutation of `⟨.fac a b c, w⟩ :: ys`. -/
theorem extractFac_perm {a b c : Bvf} {w : ℕ} {xs ys : Bvfsl}
    (h : extractFac a b c w xs = some ys) : xs.Perm (⟨.fac a b c, w⟩ :: ys) :=
  extractFacAux_perm h

/-- Tail-recursive pass reducing matched pairs `(⟨.fas a b c, k⟩, ⟨.fac a b c, k + 1⟩)` to
`[⟨a, k⟩, ⟨b, k⟩, ⟨c, k⟩]`, bounded structurally by `fuel`. -/
def reduceAdd3PassAux : ℕ → Bvfsl → Bool → Bvfsl → Bvfsl × Bool
  | 0, acc, ch, xs => (List.reverseAux acc xs, ch)
  | _ + 1, acc, ch, [] => (List.reverseAux acc [], ch)
  | fuel + 1, acc, ch, x :: xs =>
    match x.bvf with
    | .fas a b c =>
      match extractFac a b c (x.weight + 1) xs with
      | some rest =>
        reduceAdd3PassAux fuel
          (⟨c, x.weight⟩ :: ⟨b, x.weight⟩ :: ⟨a, x.weight⟩ :: acc) true rest
      | none => reduceAdd3PassAux fuel (x :: acc) ch xs
    | _ => reduceAdd3PassAux fuel (x :: acc) ch xs

/-- Single sweep of Transformation 1 over a `Bvfsl`. -/
def reduceAdd3Pass (xs : Bvfsl) : Bvfsl × Bool :=
  reduceAdd3PassAux xs.length [] false xs

private lemma reduceAdd3PassAux_interp (env : String → ℤ) :
    ∀ (fuel : ℕ) (acc : Bvfsl) (ch : Bool) (xs : Bvfsl),
      Bvfsl.interp env (reduceAdd3PassAux fuel acc ch xs).1 =
        Bvfsl.interp env acc + Bvfsl.interp env xs
  | 0, acc, _, xs => bvfsl_interp_reverseAux env acc xs
  | _ + 1, acc, _, [] => by
    rw [reduceAdd3PassAux, bvfsl_interp_reverseAux, bvfsl_interp_nil, add_zero]
  | fuel + 1, acc, ch, x :: xs => by
    rw [reduceAdd3PassAux]; rcases x with ⟨xb, xw⟩
    cases xb with
    | bv b =>
      rw [reduceAdd3PassAux_interp env fuel (⟨.bv b, xw⟩ :: acc) ch xs, bvfsl_interp_cons,
        bvfsl_interp_cons]; ring
    | fac a b c =>
      rw [reduceAdd3PassAux_interp env fuel (⟨.fac a b c, xw⟩ :: acc) ch xs, bvfsl_interp_cons,
        bvfsl_interp_cons]; ring
    | fas a b c =>
      dsimp only; cases hex : extractFac a b c (xw + 1) xs with
      | none =>
        rw [reduceAdd3PassAux_interp env fuel (⟨.fas a b c, xw⟩ :: acc) ch xs, bvfsl_interp_cons,
          bvfsl_interp_cons]; ring
      | some rest =>
        rw [reduceAdd3PassAux_interp env fuel _ true rest]
        have hperm := bvfsl_interp_perm env (extractFac_perm hex)
        have hstep := add3_shift_step (a.interp env) (b.interp env) (c.interp env) xw
        simp only [bvfsl_interp_cons, bvfs_interp_def, bvf_interp_fas, bvf_interp_fac] at hperm ⊢
        rw [hperm]; omega

/-- Soundness of `reduceAdd3Pass`: one pass preserves `Bvfsl.interp` identically on `ℤ`. -/
theorem reduceAdd3Pass_interp (env : String → ℤ) (xs : Bvfsl) :
    (reduceAdd3Pass xs).1.interp env = xs.interp env := by
  rw [reduceAdd3Pass, reduceAdd3PassAux_interp, bvfsl_interp_nil, zero_add]

private lemma reduceAdd3PassAux_size :
    ∀ (fuel : ℕ) (acc : Bvfsl) (ch : Bool) (xs : Bvfsl),
      bvfslSize (reduceAdd3PassAux fuel acc ch xs).1 ≤ bvfslSize acc + bvfslSize xs ∧
        (ch = false → (reduceAdd3PassAux fuel acc ch xs).2 = true →
          bvfslSize (reduceAdd3PassAux fuel acc ch xs).1 < bvfslSize acc + bvfslSize xs)
  | 0, acc, ch, xs => by
    rw [reduceAdd3PassAux, bvfslSize_reverseAux]
    exact ⟨le_rfl, fun h1 h2 ↦ by simp at h2; simp [h1] at h2⟩
  | _ + 1, acc, ch, [] => by
    rw [reduceAdd3PassAux, bvfslSize_reverseAux]
    exact ⟨by simp [bvfslSize], fun h1 h2 ↦ by simp at h2; simp [h1] at h2⟩
  | fuel + 1, acc, ch, x :: xs => by
    rw [reduceAdd3PassAux]; rcases x with ⟨xb, xw⟩
    cases xb with
    | bv b =>
      rcases reduceAdd3PassAux_size fuel (⟨.bv b, xw⟩ :: acc) ch xs with ⟨h1, h2⟩
      simp only [bvfslSize] at h1 h2 ⊢; exact ⟨by omega, fun hc ht ↦ by have := h2 hc ht; omega⟩
    | fac a b c =>
      rcases reduceAdd3PassAux_size fuel (⟨.fac a b c, xw⟩ :: acc) ch xs with ⟨h1, h2⟩
      simp only [bvfslSize] at h1 h2 ⊢; exact ⟨by omega, fun hc ht ↦ by have := h2 hc ht; omega⟩
    | fas a b c =>
      dsimp only; cases hex : extractFac a b c (xw + 1) xs with
      | none =>
        rcases reduceAdd3PassAux_size fuel (⟨.fas a b c, xw⟩ :: acc) ch xs with ⟨h1, h2⟩
        simp only [bvfslSize] at h1 h2 ⊢
        exact ⟨by omega, fun hc ht ↦ by have := h2 hc ht; omega⟩
      | some rest =>
        rcases reduceAdd3PassAux_size fuel
          (⟨c, xw⟩ :: ⟨b, xw⟩ :: ⟨a, xw⟩ :: acc) true rest with ⟨h1, _⟩
        have hps := bvfslSize_perm (extractFac_perm hex)
        simp only [bvfslSize, bvfSize] at h1 hps ⊢; exact ⟨by omega, fun _ _ ↦ by omega⟩

/-- Iterated Transformation 1 loop: normalize, drop zero terms, sort, and sweep matched Add-3
pairs up to `fuel` iterations until fixpoint. -/
def reduceAdd3Fuel : ℕ → Bvfsl → Bvfsl
  | 0, xs => sortBvfsl (dropZeroBvfsl (mapNormBvfs xs))
  | fuel + 1, xs =>
    let xs0 := sortBvfsl (dropZeroBvfsl (mapNormBvfs xs))
    let p := reduceAdd3Pass xs0
    if p.2 then reduceAdd3Fuel fuel p.1 else xs0

/-- Transformation 1 (Add-3 compressor rewriting to fixpoint) on a `Bvfsl`. -/
def reduceAdd3 (xs : Bvfsl) : Bvfsl := reduceAdd3Fuel (bvfslSize xs) xs

private lemma reduceAdd3Fuel_interp (env : String → ℤ) :
    ∀ (fuel : ℕ) (xs : Bvfsl), (reduceAdd3Fuel fuel xs).interp env = xs.interp env
  | 0, xs => by rw [reduceAdd3Fuel, sortBvfsl_interp, dropZeroBvfsl_interp, mapNormBvfs_interp]
  | fuel + 1, xs => by
    rw [reduceAdd3Fuel]; set xs0 := sortBvfsl (dropZeroBvfsl (mapNormBvfs xs))
    have hxs0 : xs0.interp env = xs.interp env := by
      rw [sortBvfsl_interp, dropZeroBvfsl_interp, mapNormBvfs_interp]
    split_ifs
    · rw [reduceAdd3Fuel_interp env fuel, reduceAdd3Pass_interp, hxs0]
    · exact hxs0

/-- Soundness of Transformation 1 (`reduceAdd3`): matching and replacing all `(fas, fac)`
compressor pairs preserves `Bvfsl.interp` identically over `ℤ` in every environment. -/
theorem reduceAdd3_interp (env : String → ℤ) (xs : Bvfsl) :
    (reduceAdd3 xs).interp env = xs.interp env :=
  reduceAdd3Fuel_interp env (bvfslSize xs) xs

private lemma reduceAdd3Fuel_fixpoint :
    ∀ (fuel : ℕ) (xs : Bvfsl),
      bvfslSize xs ≤ fuel → (reduceAdd3Pass (reduceAdd3Fuel fuel xs)).2 = false
  | 0, xs, hle => by
    have h0 : bvfslSize xs = 0 := Nat.le_zero.mp hle
    cases xs with
    | nil => rfl
    | cons x _ => have hp := bvfSize_pos x.bvf; rw [bvfslSize] at h0; omega
  | fuel + 1, xs, hle => by
    rw [reduceAdd3Fuel]; set xs0 := sortBvfsl (dropZeroBvfsl (mapNormBvfs xs))
    have hxs0 : bvfslSize xs0 ≤ bvfslSize xs := by
      rw [bvfslSize_perm (sortBvfsl_perm _)]
      exact (dropZeroBvfsl_size_le _).trans (mapNormBvfs_size_le xs)
    cases hpass : (reduceAdd3Pass xs0).2 with
    | false => simp only [hpass, Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte]
      have hdec := (reduceAdd3PassAux_size xs0.length [] false xs0).2 rfl hpass
      change bvfslSize (reduceAdd3Pass xs0).1 < bvfslSize [] + bvfslSize xs0 at hdec
      simp only [bvfslSize, zero_add] at hdec
      exact reduceAdd3Fuel_fixpoint fuel (reduceAdd3Pass xs0).1 (by omega)

/-- Fixpoint completeness of `reduceAdd3`: no further Add-3 pair reductions apply to the output
of `reduceAdd3 xs`. -/
theorem reduceAdd3_fixpoint (xs : Bvfsl) : (reduceAdd3Pass (reduceAdd3 xs)).2 = false :=
  reduceAdd3Fuel_fixpoint (bvfslSize xs) xs le_rfl

/-- Tail-recursive pass expanding any `.fas a b c` formula at bit weight `k` into `a, b, c` at
weight `k`. -/
def reduceTopFasPassAux (k : ℕ) (acc : Bvfsl) (ch : Bool) : Bvfsl → Bvfsl × Bool
  | [] => (List.reverseAux acc [], ch)
  | x :: xs =>
    if x.weight == k then
      match x.bvf with
      | .fas a b c => reduceTopFasPassAux k (⟨c, k⟩ :: ⟨b, k⟩ :: ⟨a, k⟩ :: acc) true xs
      | _ => reduceTopFasPassAux k (x :: acc) ch xs
    else reduceTopFasPassAux k (x :: acc) ch xs

/-- Single pass expanding any `.fas a b c` formula at bit weight `k` into `a, b, c` at weight `k`,
justified modulo `2 ^ w` whenever `w ≤ k + 1` (in particular at the top bit `k = w - 1`). -/
def reduceTopFasPass (k : ℕ) (xs : Bvfsl) : Bvfsl × Bool := reduceTopFasPassAux k [] false xs

private lemma reduceTopFasPassAux_interp_modEq {w k : ℕ} (hk : w ≤ k + 1) (env : String → ℤ)
    (acc : Bvfsl) (ch : Bool) (xs : Bvfsl) :
    Bvfsl.interp env (reduceTopFasPassAux k acc ch xs).1 % (2 ^ w : ℤ) =
      (Bvfsl.interp env acc + Bvfsl.interp env xs) % (2 ^ w : ℤ) := by
  induction xs generalizing acc ch with
  | nil => rw [reduceTopFasPassAux, bvfsl_interp_reverseAux, bvfsl_interp_nil, add_zero]
  | cons x xs ih =>
    rw [reduceTopFasPassAux]; split_ifs with hwk
    · simp only [beq_iff_eq] at hwk; rcases x with ⟨xb, xw⟩; dsimp only at hwk; subst hwk
      cases xb with
      | bv _ | fac _ _ _ => rw [ih, bvfsl_interp_cons, bvfsl_interp_cons]; ring_nf
      | fas a b c =>
        rw [ih]
        have hstep := add3_shift_step (a.interp env) (b.interp env) (c.interp env) xw
        have hcarry : (compressorCarry (a.interp env) (b.interp env) (c.interp env) <<< (xw + 1)) %
            (2 ^ w : ℤ) = 0 := by
          rw [shiftLeft_nat_eq_mul_pow,
            show (2 ^ (xw + 1) : ℤ) = 2 ^ (xw + 1 - w) * 2 ^ w by
              rw [← pow_add, Nat.sub_add_cancel hk], ← mul_assoc]
          exact Int.mul_emod_left _ _
        have hfas :
            (compressorSum (a.interp env) (b.interp env) (c.interp env) <<< xw) % (2 ^ w : ℤ) =
              ((a.interp env <<< xw) + (b.interp env <<< xw) + (c.interp env <<< xw)) %
                (2 ^ w : ℤ) := by
          rw [show compressorSum (a.interp env) (b.interp env) (c.interp env) <<< xw =
            ((a.interp env <<< xw) + (b.interp env <<< xw) + (c.interp env <<< xw)) -
              (compressorCarry (a.interp env) (b.interp env) (c.interp env) <<< (xw + 1)) by omega,
            Int.sub_emod, hcarry, sub_zero, Int.emod_emod]
        simp only [bvfsl_interp_cons, bvfs_interp_def, bvf_interp_fas]
        have hl : (c.interp env <<< xw + (b.interp env <<< xw +
            (a.interp env <<< xw + Bvfsl.interp env acc)) + Bvfsl.interp env xs) % (2 ^ w : ℤ) =
            ((a.interp env <<< xw + b.interp env <<< xw + c.interp env <<< xw) +
              (Bvfsl.interp env acc + Bvfsl.interp env xs)) % (2 ^ w : ℤ) := by ring_nf
        have hr : (Bvfsl.interp env acc + (compressorSum (a.interp env) (b.interp env)
              (c.interp env) <<< xw + Bvfsl.interp env xs)) % (2 ^ w : ℤ) =
            (compressorSum (a.interp env) (b.interp env) (c.interp env) <<< xw +
              (Bvfsl.interp env acc + Bvfsl.interp env xs)) % (2 ^ w : ℤ) := by ring_nf
        rw [hl, hr, Int.add_emod, ← hfas, ← Int.add_emod]
    · rw [ih, bvfsl_interp_cons, bvfsl_interp_cons]; ring_nf

/-- Width-`w` modular Add-3 reduction loop combining exact `reduceAdd3`, weight-`< w` filtering,
and top-bit (`w - 1`) `fas` unfolding until fixpoint. -/
def reduceAdd3ModFuel (w : ℕ) : ℕ → Bvfsl → Bvfsl
  | 0, xs => sortBvfsl (dropZeroBvfsl (dropHighBvfsl w (mapNormBvfs xs)))
  | fuel + 1, xs =>
    let xs1 := reduceAdd3 (dropHighBvfsl w xs)
    if 0 < w then
      let p := reduceTopFasPass (w - 1) xs1
      if p.2 then reduceAdd3ModFuel w fuel p.1 else xs1
    else xs1

/-- Width-`w` modular Add-3 normalization of a `Bvfsl`. -/
def reduceAdd3Mod (w : ℕ) (xs : Bvfsl) : Bvfsl := reduceAdd3ModFuel w (bvfslSize xs) xs

private lemma reduceAdd3ModFuel_interp_modEq {w : ℕ} (hw : 0 < w) (env : String → ℤ) :
    ∀ (fuel : ℕ) (xs : Bvfsl),
      (reduceAdd3ModFuel w fuel xs).interp env % (2 ^ w : ℤ) = xs.interp env % (2 ^ w : ℤ)
  | 0, xs => by
    rw [reduceAdd3ModFuel, sortBvfsl_interp, dropZeroBvfsl_interp,
      dropHighBvfsl_interp_modEq, mapNormBvfs_interp]
  | fuel + 1, xs => by
    rw [reduceAdd3ModFuel, ite_eq_left_iff.mpr fun h ↦ (h hw).elim]; dsimp only
    have hbase :
        (reduceAdd3 (dropHighBvfsl w xs)).interp env % (2 ^ w : ℤ) =
          xs.interp env % (2 ^ w : ℤ) := by
      rw [reduceAdd3_interp, dropHighBvfsl_interp_modEq]
    split_ifs
    · rw [reduceAdd3ModFuel_interp_modEq hw env fuel, reduceTopFasPass,
        reduceTopFasPassAux_interp_modEq (by omega) env, bvfsl_interp_nil, zero_add, hbase]
    · exact hbase

/-- Soundness of width-`w` modular Add-3 normalization (`reduceAdd3Mod`) for `0 < w`: preserves
`Bvfsl.interp` modulo `2 ^ w` in every environment. -/
theorem reduceAdd3Mod_interp_modEq {w : ℕ} (hw : 0 < w) (env : String → ℤ) (xs : Bvfsl) :
    (reduceAdd3Mod w xs).interp env % (2 ^ w : ℤ) = xs.interp env % (2 ^ w : ℤ) :=
  reduceAdd3ModFuel_interp_modEq hw env (bvfslSize xs) xs

/-! ### Transformation 2: Substitution step (`substBv`, `substBvf`, `substBvfs`, `substBvfsl`) -/

/-- Apply substitution `σ` to an atomic `Bv` using `getNthBit` on substituted variable bits. -/
def substBv (σ : Subst) : Bv → Option Bvf
  | .v0 => some (.bv .v0) | .v1 => some (.bv .v1)
  | .bit (.var x) l =>
    match lookupSubst σ x with | some t => getNthBit t l | none => some (.bv (.bit (.var x) l))
  | .bit _ _ => none

/-- Apply substitution `σ` recursively to a bit-vector formula `Bvf`. -/
def substBvf (σ : Subst) : Bvf → Option Bvf
  | .bv b => substBv σ b
  | .fas a b c => match substBvf σ a, substBvf σ b, substBvf σ c with
    | some a', some b', some c' => some (.fas a' b' c') | _, _, _ => none
  | .fac a b c => match substBvf σ a, substBvf σ b, substBvf σ c with
    | some a', some b', some c' => some (.fac a' b' c') | _, _, _ => none

/-- Apply substitution `σ` to a weighted `Bvfs`, preserving its bit weight. -/
def substBvfs (σ : Subst) (x : Bvfs) : Option Bvfs :=
  (substBvf σ x.bvf).map (⟨·, x.weight⟩)

/-- Tail-recursive helper applying substitution `σ` across a `Bvfsl`. -/
def substBvfslAux (σ : Subst) (acc : Bvfsl) : Bvfsl → Option Bvfsl
  | [] => some (List.reverseAux acc [])
  | x :: xs => match substBvfs σ x with | some x' => substBvfslAux σ (x' :: acc) xs | none => none

/-- Apply substitution `σ` across an entire `Bvfsl`. -/
def substBvfsl (σ : Subst) (xs : Bvfsl) : Option Bvfsl := substBvfslAux σ [] xs

/-- Soundness of `substBv`: substituting `σ` into `b` yields a `Bvf` whose interpretation in `env`
equals `b.interp (applySubstEnv σ env)`. -/
theorem substBv_sound {σ : Subst} {b : Bv} {r : Bvf} (h : substBv σ b = some r) :
    ∀ env : String → ℤ, r.interp env = b.interp (applySubstEnv σ env) := by
  intro env; cases b with
  | v0 => simp only [substBv, Option.some.injEq] at h; subst h; rfl
  | v1 => simp only [substBv, Option.some.injEq] at h; subst h; rfl
  | bit term pos =>
    cases term with
    | var x =>
      simp only [substBv] at h; cases hl : lookupSubst σ x with
      | none =>
        simp only [hl, Option.some.injEq] at h; subst h
        rw [bvf_interp_bv, bv_interp_bit, bv_interp_bit, eval_var, eval_var,
          applySubstEnv_eq_of_lookup_none hl]
      | some t =>
        simp only [hl] at h; rw [bv_interp_bit, eval_var, applySubstEnv_eq_of_lookup_some hl]
        exact getNthBit_sound h env
    | _ => simp [substBv] at h

/-- Soundness of `substBvf`: substituting `σ` into `f` preserves interpretation up to
`applySubstEnv σ env`. -/
theorem substBvf_sound {σ : Subst} :
    ∀ {f r : Bvf}, substBvf σ f = some r →
      ∀ env : String → ℤ, r.interp env = f.interp (applySubstEnv σ env)
  | .bv b, r, h, env => substBv_sound h env
  | .fas a b c, r, h, env => by
    simp only [substBvf] at h
    cases ha : substBvf σ a <;> cases hb : substBvf σ b <;> cases hc : substBvf σ c <;>
      simp only [ha, hb, hc] at h <;> cases h
    rw [bvf_interp_fas, bvf_interp_fas, substBvf_sound ha env, substBvf_sound hb env,
      substBvf_sound hc env]
  | .fac a b c, r, h, env => by
    simp only [substBvf] at h
    cases ha : substBvf σ a <;> cases hb : substBvf σ b <;> cases hc : substBvf σ c <;>
      simp only [ha, hb, hc] at h <;> cases h
    rw [bvf_interp_fac, bvf_interp_fac, substBvf_sound ha env, substBvf_sound hb env,
      substBvf_sound hc env]

/-- Soundness of `substBvfs`: substituting `σ` into `x` preserves interpretation up to
`applySubstEnv σ env`. -/
theorem substBvfs_sound {σ : Subst} {x y : Bvfs} (h : substBvfs σ x = some y) :
    ∀ env : String → ℤ, y.interp env = x.interp (applySubstEnv σ env) := by
  intro env; simp only [substBvfs] at h; cases hb : substBvf σ x.bvf with
  | none => simp [hb] at h
  | some b' =>
    simp only [hb, Option.map_some, Option.some.injEq] at h; subst h
    rw [bvfs_interp_def, bvfs_interp_def, substBvf_sound hb env]

private lemma substBvfslAux_sound {σ : Subst} :
    ∀ {acc xs ys : Bvfsl}, substBvfslAux σ acc xs = some ys →
      ∀ env : String → ℤ, ys.interp env = acc.interp env + xs.interp (applySubstEnv σ env)
  | acc, [], ys, h, env => by
    simp only [substBvfslAux, Option.some.injEq] at h; subst h
    simp only [bvfsl_interp_reverseAux, bvfsl_interp_nil, add_zero]
  | acc, x :: xs, ys, h, env => by
    simp only [substBvfslAux] at h; cases hx : substBvfs σ x with
    | none => simp [hx] at h
    | some x' =>
      simp only [hx] at h
      rw [substBvfslAux_sound h env, bvfsl_interp_cons, bvfsl_interp_cons, substBvfs_sound hx env]
      ring

/-- Soundness of Transformation 2 (`substBvfsl`): substituting `σ` across a `Bvfsl` preserves
integer interpretation under `applySubstEnv σ env`. -/
theorem substBvfsl_sound {σ : Subst} {xs ys : Bvfsl} (h : substBvfsl σ xs = some ys) :
    ∀ env : String → ℤ, ys.interp env = xs.interp (applySubstEnv σ env) := by
  intro env; have hs := substBvfslAux_sound h env; rwa [bvfsl_interp_nil, zero_add] at hs

/-! ### Main `ctv-cp` normalization loop and equality check -/

/-- Exact-integer stack loop applying `reduceAdd3` and `substBvfsl` from the innermost frame
outwards without modular bit truncation. -/
def ctvCpRunStackExact : SubstStack → Bvfsl → Option Bvfsl
  | [], xs => some (reduceAdd3 xs)
  | σ :: rest, xs => (substBvfsl σ (reduceAdd3 xs)).bind (ctvCpRunStackExact rest)

/-- Exact integer soundness of `ctvCpRunStackExact`. -/
theorem ctvCpRunStackExact_sound :
    ∀ {stk : SubstStack} {xs ys : Bvfsl},
      ctvCpRunStackExact stk xs = some ys →
      ∀ env : String → ℤ, ys.interp env = xs.interp (evalStack env stk)
  | [], xs, ys, h, env => by
    simp only [ctvCpRunStackExact, Option.some.injEq] at h; subst h
    rw [evalStack_nil, reduceAdd3_interp]
  | σ :: rest, xs, ys, h, env => by
    simp only [ctvCpRunStackExact] at h
    cases hsub : substBvfsl σ (reduceAdd3 xs) with
    | none => simp [hsub] at h
    | some xs2 =>
      simp only [hsub, Option.bind_some] at h
      rw [ctvCpRunStackExact_sound h env, substBvfsl_sound hsub (evalStack env rest),
        reduceAdd3_interp, evalStack_cons]

/-- Width-`w` modular stack loop of `ctv-cp`, alternating `reduceAdd3Mod w` and `substBvfsl`
from the innermost substitution frame outwards. -/
def ctvCpRunStack (w : ℕ) : SubstStack → Bvfsl → Option Bvfsl
  | [], xs => some (reduceAdd3Mod w xs)
  | σ :: rest, xs => (substBvfsl σ (reduceAdd3Mod w xs)).bind (ctvCpRunStack w rest)

/-- Modular soundness of `ctvCpRunStack` for positive bit-width `0 < w`. -/
theorem ctvCpRunStack_sound {w : ℕ} (hw : 0 < w) :
    ∀ {stk : SubstStack} {xs ys : Bvfsl},
      ctvCpRunStack w stk xs = some ys →
      ∀ env : String → ℤ,
        (ys.interp env) % (2 ^ w : ℤ) = (xs.interp (evalStack env stk)) % (2 ^ w : ℤ)
  | [], xs, ys, h, env => by
    simp only [ctvCpRunStack, Option.some.injEq] at h; subst h
    rw [evalStack_nil, reduceAdd3Mod_interp_modEq hw]
  | σ :: rest, xs, ys, h, env => by
    simp only [ctvCpRunStack] at h
    cases hsub : substBvfsl σ (reduceAdd3Mod w xs) with
    | none => simp [hsub] at h
    | some xs2 =>
      simp only [hsub, Option.bind_some] at h
      rw [ctvCpRunStack_sound hw h env, substBvfsl_sound hsub (evalStack env rest),
        reduceAdd3Mod_interp_modEq hw, evalStack_cons]

/-- Normalize an `RtlExpr` via `diveLam`, `expandToBvfsl`, and `ctvCpRunStack`, returning its
inferred bit-width `w` and canonical `Bvfsl`. -/
def ctvCpNorm (e : RtlExpr) : Option (ℕ × Bvfsl) :=
  let (stk, core) := diveLam e
  (expandToBvfsl core).bind fun (w, xs) ↦ (ctvCpRunStack w stk xs).map (w, ·)

/-- Soundness of `ctvCpNorm`: whenever `ctvCpNorm e = some (w, ys)`, `w` is positive and
`(ys.interp env) % (2 ^ w : ℤ) = e.eval env` in every environment `env`. -/
theorem ctvCpNorm_sound {e : RtlExpr} {w : ℕ} {ys : Bvfsl} (h : ctvCpNorm e = some (w, ys)) :
    0 < w ∧ ∀ env : String → ℤ, (ys.interp env) % (2 ^ w : ℤ) = e.eval env := by
  simp only [ctvCpNorm] at h; cases hexp : expandToBvfsl (diveLam e).2 with
  | none => simp [hexp] at h
  | some p =>
    rcases p with ⟨w', xs⟩; simp only [hexp, Option.bind_some] at h
    cases hrun : ctvCpRunStack w' (diveLam e).1 xs with
    | none => simp [hrun] at h
    | some zs =>
      simp only [hrun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; have hexp_sound := expandToBvfsl_sound hexp
      refine ⟨hexp_sound.1, fun env ↦ ?_⟩
      rw [ctvCpRunStack_sound hexp_sound.1 hrun env,
        hexp_sound.2 (evalStack env (diveLam e).1), diveLam_eval]

/-- Verified `ctv-cp` equality checker comparing the normalized bit-widths and canonical `Bvfsl`
forms of `lhs` and `rhs`. -/
def ctvCpCheck (lhs rhs : RtlExpr) : Bool :=
  match ctvCpNorm lhs, ctvCpNorm rhs with
  | some (w₁, xs₁), some (w₂, xs₂) => w₁ == w₂ && xs₁ == xs₂ | _, _ => false

/-- Main soundness theorem of `ctv-cp`: whenever `ctvCpCheck lhs rhs = true`, `lhs` and `rhs`
evaluate identically in every integer environment `env : String → ℤ`. -/
theorem ctvCpCheck_sound {lhs rhs : RtlExpr} (h : ctvCpCheck lhs rhs = true) :
    ∀ env : String → ℤ, lhs.eval env = rhs.eval env := by
  intro env; simp only [ctvCpCheck] at h; cases hl : ctvCpNorm lhs with
  | none => simp [hl] at h
  | some p₁ =>
    rcases p₁ with ⟨w₁, xs₁⟩; cases hr : ctvCpNorm rhs with
    | none => simp [hl, hr] at h
    | some p₂ =>
      rcases p₂ with ⟨w₂, xs₂⟩; simp only [hl, hr, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩; rw [← (ctvCpNorm_sound hl).2 env, ← (ctvCpNorm_sound hr).2 env]

/-! ### Deferred `integerp` side-conditions and syntactic resolution -/

private lemma lookupSubst_sizeOf_loc {σ : Subst} {x : String} {e : RtlExpr}
    (h : lookupSubst σ x = some e) : sizeOf e < sizeOf σ := by
  induction σ with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; rw [lookupSubst_cons] at h; split_ifs at h
    · cases h; simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega
    · have hrest := ih h; simp only [List.cons.sizeOf_spec]; omega

private lemma sizeOf_rtlExpr_pos (e : RtlExpr) : 0 < sizeOf e := by cases e <;> simp

/-- Binary partial-integer combinator for `RtlExpr.evalOpt`. -/
def optMap₂ (f : ℤ → ℤ → ℤ) : Option ℤ → Option ℤ → Option ℤ
  | some x, some y => some (f x y) | _, _ => none

mutual
  /-- Partial evaluation of `RtlExpr` modeling ACL2 `integerp` side-conditions: returns `some z`
  only when all constituent subexpressions evaluate to integers. -/
  def RtlExpr.evalOpt (env : String → Option ℤ) : RtlExpr → Option ℤ
    | .var x => env x
    | .const n => some n
    | .add a b => optMap₂ (· + ·) (a.evalOpt env) (b.evalOpt env)
    | .logxor a b => optMap₂ Int.xor (a.evalOpt env) (b.evalOpt env)
    | .logior a b => optMap₂ Int.lor (a.evalOpt env) (b.evalOpt env)
    | .logand a b => optMap₂ Int.land (a.evalOpt env) (b.evalOpt env)
    | .ash a s => (a.evalOpt env).map (· <<< s)
    | .bits a hi lo => (a.evalOpt env).map (bits · hi lo)
    | .setbits dst w hi lo src =>
      optMap₂ (setbits · w hi lo ·) (dst.evalOpt env) (src.evalOpt env)
    | .bitn a p => (a.evalOpt env).map (bitn · p)
    | .letApp σ body => body.evalOpt (evalSubstOpt env σ)
  termination_by e => sizeOf e
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- Lookup variable `x` under substitution `σ` inside partial integer evaluation. -/
  def evalSubstOpt (env : String → Option ℤ) (σ : Subst) (x : String) : Option ℤ :=
    match _h : lookupSubst σ x with
    | some e => e.evalOpt env | none => env x
  termination_by sizeOf σ
  decreasing_by exact lookupSubst_sizeOf_loc ‹_›
end

private lemma evalSubstOpt_eq_none {env : String → Option ℤ} {σ : Subst} {x : String}
    (h : lookupSubst σ x = none) : evalSubstOpt env σ x = env x := by
  rw [evalSubstOpt]; split <;> simp_all

private lemma evalSubstOpt_eq_some {env : String → Option ℤ} {σ : Subst} {x : String} {e : RtlExpr}
    (h : lookupSubst σ x = some e) : evalSubstOpt env σ x = e.evalOpt env := by
  rw [evalSubstOpt]; split <;> simp_all

private lemma isSome_optMap₂ {oa ob : Option ℤ} (ha : oa.isSome) (hb : ob.isSome)
    (f : ℤ → ℤ → ℤ) : (optMap₂ f oa ob).isSome := by
  rcases Option.isSome_iff_exists.mp ha with ⟨x, hx⟩
  rcases Option.isSome_iff_exists.mp hb with ⟨y, hy⟩; simp [optMap₂, hx, hy]

private lemma isSome_map {oa : Option ℤ} (ha : oa.isSome) (f : ℤ → ℤ) : (oa.map f).isSome := by
  rcases Option.isSome_iff_exists.mp ha with ⟨x, hx⟩; simp [hx]

/-- Syntactic `integerp` checker verifying that every variable reachable in `e` is discharged by
`assums` or an enclosing `letApp` integer binding. -/
def isRtlIntExpr (assums : List String) : RtlExpr → Bool
  | .var x => x ∈ assums
  | .const _ => true
  | .add a b | .logxor a b | .logior a b | .logand a b =>
    isRtlIntExpr assums a && isRtlIntExpr assums b
  | .ash a _ | .bits a _ _ | .bitn a _ => isRtlIntExpr assums a
  | .setbits d _ _ _ s => isRtlIntExpr assums d && isRtlIntExpr assums s
  | .letApp σ body =>
    let boundAssums := σ.filterMap fun p ↦
      match _hl : lookupSubst σ p.1 with
      | some v => if isRtlIntExpr assums v then some p.1 else none
      | none => none
    let unshadowed := assums.filter fun k ↦ (lookupSubst σ k).isNone
    isRtlIntExpr (boundAssums ++ unshadowed) body
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := lookupSubst_sizeOf_loc ‹_›; omega)

private lemma mem_boundAssums_of_lookup {assums : List String} {σ : Subst} {k : String}
    (hk :
      k ∈ σ.filterMap fun p ↦
        match _hl : lookupSubst σ p.1 with
        | some v => if isRtlIntExpr assums v then some p.1 else none
        | none => none) :
    ∃ v, lookupSubst σ k = some v ∧ isRtlIntExpr assums v = true := by
  rcases List.mem_filterMap.mp hk with ⟨p, _, hp⟩
  split at hp
  · split_ifs at hp with hv; simp only [Option.some.injEq] at hp; subst hp; exact ⟨_, ‹_›, hv⟩
  · cases hp

private theorem isRtlIntExpr_sound_aux (n : ℕ) :
    ∀ (e : RtlExpr) (assums : List String) (env : String → Option ℤ),
      sizeOf e ≤ n → (∀ x ∈ assums, (env x).isSome) →
      isRtlIntExpr assums e = true → (e.evalOpt env).isSome := by
  induction n with
  | zero => intro e _ _ hle _ _; have := sizeOf_rtlExpr_pos e; omega
  | succ n ih =>
    intro e assums env hle hassums hint
    cases e with
    | var x =>
      simp only [isRtlIntExpr, decide_eq_true_eq] at hint
      rw [RtlExpr.evalOpt]; exact hassums x hint
    | const _ => simp [RtlExpr.evalOpt]
    | add a b | logxor a b | logior a b | logand a b =>
      simp only [isRtlIntExpr, Bool.and_eq_true] at hint; rw [RtlExpr.evalOpt]
      exact isSome_optMap₂ (ih a assums env (by simp at hle; omega) hassums hint.1)
        (ih b assums env (by simp at hle; omega) hassums hint.2) _
    | ash a _ | bits a _ _ | bitn a _ =>
      simp only [isRtlIntExpr] at hint; rw [RtlExpr.evalOpt]
      exact isSome_map (ih a assums env (by simp at hle; omega) hassums hint) _
    | setbits d _ _ _ s =>
      simp only [isRtlIntExpr, Bool.and_eq_true] at hint; rw [RtlExpr.evalOpt]
      exact isSome_optMap₂ (ih d assums env (by simp at hle; omega) hassums hint.1)
        (ih s assums env (by simp at hle; omega) hassums hint.2) _
    | letApp σ body =>
      simp only [isRtlIntExpr] at hint
      have hassums' :
          ∀ x ∈
            (σ.filterMap fun p ↦
              match _hl : lookupSubst σ p.1 with
              | some v => if isRtlIntExpr assums v then some p.1 else none
              | none => none) ++ assums.filter fun k ↦ (lookupSubst σ k).isNone,
            (evalSubstOpt env σ x).isSome := by
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hbound | hunsh
        · obtain ⟨v, hlk, hv⟩ := mem_boundAssums_of_lookup hbound
          rw [evalSubstOpt_eq_some hlk]; have hvs := lookupSubst_sizeOf_loc hlk
          exact ih v assums env (by simp at hle; omega) hassums hv
        · rw [List.mem_filter, Option.isNone_iff_eq_none] at hunsh
          rw [evalSubstOpt_eq_none hunsh.2]; exact hassums x hunsh.1
      rw [RtlExpr.evalOpt]
      exact ih body _ (evalSubstOpt env σ) (by simp at hle; omega) hassums' hint

/-- Soundness of syntactic `integerp` analysis `isRtlIntExpr`: whenever all variables in `assums`
evaluate to integers in `env` and `isRtlIntExpr assums e = true`, `e.evalOpt env` yields an
integer `some z`. -/
theorem isRtlIntExpr_sound {assums : List String} {e : RtlExpr} {env : String → Option ℤ}
    (hassums : ∀ x ∈ assums, (env x).isSome) (h : isRtlIntExpr assums e = true) :
    ∃ z : ℤ, e.evalOpt env = some z :=
  Option.isSome_iff_exists.mp (isRtlIntExpr_sound_aux (sizeOf e) e assums env le_rfl hassums h)

/-- Collect leaf `integerp` variable obligations from a `letApp`-free RTL expression. Returns
`none` if an inline `letApp` occurs inside an expression body. -/
def collectIntOblVars : RtlExpr → Option (List String)
  | .var x => some [x] | .const _ => some []
  | .add a b | .logxor a b | .logior a b | .logand a b =>
    match collectIntOblVars a, collectIntOblVars b with
    | some oa, some ob => some (oa ++ ob) | _, _ => none
  | .ash a _ | .bits a _ _ | .bitn a _ => collectIntOblVars a
  | .setbits d _ _ _ s =>
    match collectIntOblVars d, collectIntOblVars s with
    | some od, some os => some (od ++ os) | _, _ => none
  | .letApp _ _ => none

private theorem collectIntOblVars_sound :
    ∀ {e : RtlExpr} {obls : List String} {env : String → Option ℤ},
      collectIntOblVars e = some obls → (∀ x ∈ obls, (env x).isSome) → (e.evalOpt env).isSome
  | .var x, _, _, h, hobls => by
    simp only [collectIntOblVars, Option.some.injEq] at h; subst h
    rw [RtlExpr.evalOpt]; exact hobls x List.mem_cons_self
  | .const _, _, _, _, _ => by simp [RtlExpr.evalOpt]
  | .add a b, _, _, h, hobls | .logxor a b, _, _, h, hobls
  | .logior a b, _, _, h, hobls | .logand a b, _, _, h, hobls => by
    simp only [collectIntOblVars] at h
    cases ha : collectIntOblVars a <;> cases hb : collectIntOblVars b <;>
      simp only [ha, hb, Option.some.injEq] at h <;> cases h
    rw [RtlExpr.evalOpt]; exact isSome_optMap₂
      (collectIntOblVars_sound ha fun x hx ↦ hobls x (List.mem_append_left _ hx))
      (collectIntOblVars_sound hb fun x hx ↦ hobls x (List.mem_append_right _ hx)) _
  | .ash a _, _, _, h, hobls | .bits a _ _, _, _, h, hobls | .bitn a _, _, _, h, hobls => by
    simp only [collectIntOblVars] at h; rw [RtlExpr.evalOpt]
    exact isSome_map (collectIntOblVars_sound h hobls) _
  | .setbits d _ _ _ s, _, _, h, hobls => by
    simp only [collectIntOblVars] at h
    cases hd : collectIntOblVars d <;> cases hs : collectIntOblVars s <;>
      simp only [hd, hs, Option.some.injEq] at h <;> cases h
    rw [RtlExpr.evalOpt]; exact isSome_optMap₂
      (collectIntOblVars_sound hd fun x hx ↦ hobls x (List.mem_append_left _ hx))
      (collectIntOblVars_sound hs fun x hx ↦ hobls x (List.mem_append_right _ hx)) _
  | .letApp _ _, _, _, h, _ => by simp [collectIntOblVars] at h

/-- Propagate deferred `integerp` variable obligations backwards across one substitution frame `σ`,
simplifying substituted terms into their remaining leaf variable obligations. -/
def stepIntOblVars (σ : Subst) : List String → Option (List String)
  | [] => some []
  | x :: xs =>
    (stepIntOblVars σ xs).bind fun rest ↦
      match lookupSubst σ x with
      | some t => (collectIntOblVars t).map (· ++ rest)
      | none => some (x :: rest)

private theorem stepIntOblVars_sound {σ : Subst} :
    ∀ {obls obls' : List String} {env : String → Option ℤ},
      stepIntOblVars σ obls = some obls' → (∀ y ∈ obls', (env y).isSome) →
      ∀ x ∈ obls, (evalSubstOpt env σ x).isSome
  | [], _, _, _, _, x, hx => by simp at hx
  | z :: xs, _, env, h, hobls', x, hx => by
    simp only [stepIntOblVars] at h
    cases hrest : stepIntOblVars σ xs with
    | none => simp [hrest] at h
    | some rest =>
      simp only [hrest, Option.bind_some] at h
      cases hl : lookupSubst σ z with
      | none =>
        simp only [hl, Option.some.injEq] at h; subst h; rw [List.mem_cons] at hx
        rcases hx with rfl | hxs
        · rw [evalSubstOpt_eq_none hl]; exact hobls' x List.mem_cons_self
        · exact stepIntOblVars_sound hrest (fun w hw ↦ hobls' w (List.mem_cons_of_mem z hw)) x hxs
      | some t =>
        simp only [hl] at h
        cases hot : collectIntOblVars t with
        | none => simp [hot] at h
        | some ot =>
          simp only [hot, Option.map_some, Option.some.injEq] at h
          subst h; rw [List.mem_cons] at hx
          rcases hx with rfl | hxs
          · rw [evalSubstOpt_eq_some hl]
            exact collectIntOblVars_sound hot fun w hw ↦ hobls' w (List.mem_append_left rest hw)
          · exact stepIntOblVars_sound hrest
              (fun w hw ↦ hobls' w (List.mem_append_right ot hw)) x hxs

/-- Propagate deferred `integerp` variable obligations through a substitution stack `stk` from the
innermost substitution outwards. -/
def runIntOblStack : SubstStack → List String → Option (List String)
  | [], obls => some obls
  | σ :: rest, obls => (stepIntOblVars σ obls).bind (runIntOblStack rest)

/-- Evaluate a substitution stack `stk` on a partial integer environment `env`. -/
def evalStackOpt (env : String → Option ℤ) : SubstStack → String → Option ℤ
  | [] => env | σ :: rest => evalSubstOpt (evalStackOpt env rest) σ

private theorem diveLamAux_evalOpt (env : String → Option ℤ) :
    ∀ (acc : SubstStack) (e : RtlExpr),
      (diveLamAux acc e).2.evalOpt (evalStackOpt env (diveLamAux acc e).1) =
        e.evalOpt (evalStackOpt env acc)
  | acc, .letApp σ body => by
    simp only [diveLamAux]
    rw [diveLamAux_evalOpt env (σ :: acc) body, evalStackOpt, RtlExpr.evalOpt]
  | _, .var _ | _, .const _ | _, .add _ _ | _, .logxor _ _ | _, .logior _ _
  | _, .logand _ _ | _, .ash _ _ | _, .bits _ _ _ | _, .setbits _ _ _ _ _
  | _, .bitn _ _ => rfl

private theorem diveLam_evalOpt (env : String → Option ℤ) (e : RtlExpr) :
    (diveLam e).2.evalOpt (evalStackOpt env (diveLam e).1) = e.evalOpt env := by
  rw [diveLam_def, diveLamAux_evalOpt, evalStackOpt]

private theorem runIntOblStack_sound :
    ∀ {stk : SubstStack} {obls obls' : List String} {env : String → Option ℤ},
      runIntOblStack stk obls = some obls' → (∀ y ∈ obls', (env y).isSome) →
      ∀ x ∈ obls, (evalStackOpt env stk x).isSome
  | [], _, _, _, h, hobls', x, hx => by
    simp only [runIntOblStack, Option.some.injEq] at h; subst h; exact hobls' x hx
  | σ :: rest, obls, _, env, h, hobls', x, hx => by
    simp only [runIntOblStack] at h; cases hstep : stepIntOblVars σ obls with
    | none => simp [hstep] at h
    | some obls1 =>
      simp only [hstep, Option.bind_some] at h
      exact stepIntOblVars_sound hstep (runIntOblStack_sound h hobls') x hx

/-- Deduplicate a list of variable names preserving last occurrence order. -/
def dedupStrings : List String → List String
  | [] => []
  | x :: xs => let rest := dedupStrings xs; if x ∈ rest then rest else x :: rest

private lemma mem_dedupStrings {x : String} :
    ∀ {xs : List String}, x ∈ dedupStrings xs ↔ x ∈ xs
  | [] => by simp [dedupStrings]
  | y :: ys => by
    simp only [dedupStrings]; split_ifs with hy
    · simp only [List.mem_cons, mem_dedupStrings]
      refine ⟨fun h ↦ Or.inr h, fun h ↦ ?_⟩
      rcases h with rfl | hys
      · exact mem_dedupStrings.mp hy
      · exact hys
    · simp only [List.mem_cons, mem_dedupStrings]

/-- Compute any deduplicated remaining `integerp` variable obligations of `e` not present in
`assums` after deferred propagation through `diveLam e`. -/
def missingIntHyps (assums : List String) (e : RtlExpr) : Option (List String) :=
  let (stk, core) := diveLam e
  (collectIntOblVars core).bind fun obls ↦
    (runIntOblStack stk obls).map fun oblsFin ↦
      dedupStrings (oblsFin.filter fun x ↦ !(x ∈ assums))

/-- Check that deferred `integerp` obligations of `e` propagate cleanly through `diveLam e` and are
all discharged by `assums`. -/
def checkDeferredIntObls (assums : List String) (e : RtlExpr) : Bool :=
  match missingIntHyps assums e with | some [] => true | _ => false

/-- Soundness of deferred `integerp` checking (`checkDeferredIntObls`): if `assums` are integers in
partial environment `env` and `checkDeferredIntObls assums e = true`, then `e.evalOpt env` evaluates
to an integer `some z`. -/
theorem checkDeferredIntObls_sound {assums : List String} {e : RtlExpr} {env : String → Option ℤ}
    (hassums : ∀ x ∈ assums, (env x).isSome) (h : checkDeferredIntObls assums e = true) :
    ∃ z : ℤ, e.evalOpt env = some z := by
  simp only [checkDeferredIntObls, missingIntHyps] at h
  cases hcol : collectIntOblVars (diveLam e).2 with
  | none => simp [hcol] at h
  | some obls =>
    simp only [hcol, Option.bind_some] at h
    cases hrun : runIntOblStack (diveLam e).1 obls with
    | none => simp [hrun] at h
    | some oblsFin =>
      simp only [hrun, Option.map_some] at h
      cases hfilt : dedupStrings (oblsFin.filter fun x ↦ !(x ∈ assums)) with
      | cons _ _ => simp [hfilt] at h
      | nil =>
        have hoblsFin : ∀ y ∈ oblsFin, (env y).isSome := by
          intro y hy; by_cases hmem : y ∈ assums
          · exact hassums y hmem
          · have hmemf : y ∈ dedupStrings (oblsFin.filter fun x ↦ !(x ∈ assums)) := by
              rw [mem_dedupStrings, List.mem_filter]; exact ⟨hy, by simp [hmem]⟩
            rw [hfilt] at hmemf; cases hmemf
        have hcore := collectIntOblVars_sound hcol (runIntOblStack_sound hrun hoblsFin)
        rw [diveLam_evalOpt] at hcore; exact Option.isSome_iff_exists.mp hcore

private lemma evalOpt_bin_eq {eo : String → Option ℤ} {et : String → ℤ} {a b : RtlExpr}
    {f : ℤ → ℤ → ℤ} {v : ℤ} (h : optMap₂ f (a.evalOpt eo) (b.evalOpt eo) = some v)
    (ha : ∀ x, a.evalOpt eo = some x → a.eval et = x)
    (hb : ∀ y, b.evalOpt eo = some y → b.eval et = y) : f (a.eval et) (b.eval et) = v := by
  cases ha' : a.evalOpt eo with
  | none => simp [optMap₂, ha'] at h
  | some x =>
    cases hb' : b.evalOpt eo with
    | none => simp [optMap₂, ha', hb'] at h
    | some y => simp only [optMap₂, ha', hb', Option.some.injEq] at h; rw [ha x ha', hb y hb', h]

private lemma evalOpt_un_eq {eo : String → Option ℤ} {et : String → ℤ} {a : RtlExpr}
    {f : ℤ → ℤ} {v : ℤ} (h : (a.evalOpt eo).map f = some v)
    (ha : ∀ x, a.evalOpt eo = some x → a.eval et = x) : f (a.eval et) = v := by
  cases ha' : a.evalOpt eo with
  | none => simp [ha'] at h
  | some x => simp only [Option.map_some, ha', Option.some.injEq] at h; rw [ha x ha', h]

private theorem evalOpt_eq_some_eval (n : ℕ) :
    ∀ (e : RtlExpr) (eo : String → Option ℤ) (et : String → ℤ),
      sizeOf e ≤ n → (∀ x z, eo x = some z → et x = z) →
      ∀ v, e.evalOpt eo = some v → e.eval et = v := by
  induction n with
  | zero => intro e _ _ hle _ _ _; have := sizeOf_rtlExpr_pos e; omega
  | succ n ih =>
    intro e eo et hle hagree v hv
    have ih' : ∀ {d : RtlExpr}, sizeOf d ≤ n → ∀ x, d.evalOpt eo = some x → d.eval et = x :=
      fun hd ↦ ih _ eo et hd hagree
    cases e with
    | var x => rw [RtlExpr.evalOpt] at hv; rw [eval_var]; exact hagree x v hv
    | const c => simp only [RtlExpr.evalOpt, Option.some.injEq] at hv; rw [eval_const, hv]
    | add a b =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_add]
      exact evalOpt_bin_eq hv (ih' (by simp at hle; omega)) (ih' (by simp at hle; omega))
    | logxor a b =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_logxor]
      exact evalOpt_bin_eq hv (ih' (by simp at hle; omega)) (ih' (by simp at hle; omega))
    | logior a b =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_logior]
      exact evalOpt_bin_eq hv (ih' (by simp at hle; omega)) (ih' (by simp at hle; omega))
    | logand a b =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_logand]
      exact evalOpt_bin_eq hv (ih' (by simp at hle; omega)) (ih' (by simp at hle; omega))
    | ash a s =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_ash]
      exact evalOpt_un_eq hv (ih' (by simp at hle; omega))
    | bits a hi lo =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_bits]
      exact evalOpt_un_eq hv (ih' (by simp at hle; omega))
    | setbits d w hi lo s =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_setbits]
      exact evalOpt_bin_eq hv (ih' (by simp at hle; omega)) (ih' (by simp at hle; omega))
    | bitn a p =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_bitn]
      exact evalOpt_un_eq hv (ih' (by simp at hle; omega))
    | letApp σ body =>
      rw [RtlExpr.evalOpt] at hv; rw [eval_letApp]
      refine ih body (evalSubstOpt eo σ) (applySubstEnv σ et) (by simp at hle; omega) ?_ v hv
      intro x z hxz; rw [applySubstEnv_def]
      cases hl : lookupSubst σ x with
      | none => rw [evalSubstOpt_eq_none hl] at hxz; exact hagree x z hxz
      | some t =>
        rw [evalSubstOpt_eq_some hl] at hxz; have ht := lookupSubst_sizeOf_loc hl
        exact ih t eo et (by simp at hle; omega) hagree z hxz

/-- Combined `ctv-cp` checker verifying both bit-level equivalence (`ctvCpCheck`) and deferred
`integerp` discharge (`checkDeferredIntObls`) for both sides under `assums`. -/
def ctvCpCheckWithHyps (assums : List String) (lhs rhs : RtlExpr) : Bool :=
  ctvCpCheck lhs rhs && checkDeferredIntObls assums lhs && checkDeferredIntObls assums rhs

/-- Combined soundness theorem: if `ctvCpCheckWithHyps assums lhs rhs = true` and `env` assigns
integers to every variable in `assums`, then both `lhs.evalOpt env` and `rhs.evalOpt env` succeed
with the same integer value. -/
theorem ctvCpCheckWithHyps_sound {assums : List String} {lhs rhs : RtlExpr}
    (h : ctvCpCheckWithHyps assums lhs rhs = true)
    {env : String → Option ℤ} (hassums : ∀ x ∈ assums, (env x).isSome) :
    ∃ z : ℤ, lhs.evalOpt env = some z ∧ rhs.evalOpt env = some z := by
  simp only [ctvCpCheckWithHyps, Bool.and_eq_true] at h; rcases h with ⟨⟨hcp, hlhs⟩, hrhs⟩
  obtain ⟨zl, hzl⟩ := checkDeferredIntObls_sound hassums hlhs
  obtain ⟨zr, hzr⟩ := checkDeferredIntObls_sound hassums hrhs
  let envTotal : String → ℤ := fun x ↦ (env x).getD 0
  have heq : lhs.eval envTotal = rhs.eval envTotal := ctvCpCheck_sound hcp envTotal
  have hagree : ∀ x z, env x = some z → envTotal x = z := fun x z hxz ↦ by simp [envTotal, hxz]
  have hlt := evalOpt_eq_some_eval (sizeOf lhs) lhs env envTotal le_rfl hagree zl hzl
  have hrt := evalOpt_eq_some_eval (sizeOf rhs) rhs env envTotal le_rfl hagree zr hzr
  have hzeq : zl = zr := hlt.symm.trans (heq.trans hrt); subst hzeq; exact ⟨zl, hzl, hzr⟩

/-! ### End-to-end symbolic verification of the `8 × 8` compression tree -/

/-- AST constructor for 3-input bitwise XOR (`logxor (logxor x y) z`). -/
def rtlSum3 (x y z : RtlExpr) : RtlExpr := .logxor (.logxor x y) z

/-- AST constructor for 3-input bitwise majority (`(x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z)`). -/
def rtlCarry3 (x y z : RtlExpr) : RtlExpr :=
  .logior (.logior (.logand x y) (.logand x z)) (.logand y z)

/-- AST constructor for the 16-bit truncated sum output of a 3:2 compressor. -/
def rtlCompressorSum16 (x y z : RtlExpr) : RtlExpr := .setbits (.const 0) 16 15 0 (rtlSum3 x y z)

/-- AST constructor for the 16-bit truncated shifted carry output of a 3:2 compressor. -/
def rtlCompressorCarry16 (x y z : RtlExpr) : RtlExpr :=
  .setbits (.const 0) 16 15 0 (.ash (rtlCarry3 x y z) 1)

private lemma rtlCompressorSum16_eval (x y z : RtlExpr) (env : String → ℤ) :
    (rtlCompressorSum16 x y z).eval env =
      (compressorStage32 16 (x.eval env) (y.eval env) (z.eval env)).1 := by
  simp [rtlCompressorSum16, rtlSum3, compressorStage32_fst, compressorSum_def]

private lemma rtlCompressorCarry16_eval (x y z : RtlExpr) (env : String → ℤ) :
    (rtlCompressorCarry16 x y z).eval env =
      (compressorStage32 16 (x.eval env) (y.eval env) (z.eval env)).2 := by
  have hsh : (1 : ℤ) = ↑(1 : ℕ) := rfl
  simp [rtlCompressorCarry16, rtlCarry3, compressorStage32_snd, compressorCarry_def,
    shiftLeft_int_of_nonneg]

/-- Stage-structured `RtlExpr` representation of the 4-stage `8 × 8` compression tree `compress8x8`
from Section 1 of the paper. -/
def compressExpr8x8 : RtlExpr :=
  .letApp
    [ ("l1pp0", rtlCompressorSum16 (.var "pp0") (.var "pp1") (.var "pp2")),
      ("l1pp1", rtlCompressorCarry16 (.var "pp0") (.var "pp1") (.var "pp2")),
      ("l1pp2", rtlCompressorSum16 (.var "pp3") (.var "pp4") (.var "pp5")),
      ("l1pp3", rtlCompressorCarry16 (.var "pp3") (.var "pp4") (.var "pp5")) ]
    (.letApp
      [ ("l2pp0", rtlCompressorSum16 (.var "l1pp0") (.var "l1pp1") (.var "l1pp2")),
        ("l2pp1", rtlCompressorCarry16 (.var "l1pp0") (.var "l1pp1") (.var "l1pp2")),
        ("l2pp2", rtlCompressorSum16 (.var "l1pp3") (.var "pp6") (.var "pp7")),
        ("l2pp3", rtlCompressorCarry16 (.var "l1pp3") (.var "pp6") (.var "pp7")) ]
      (.letApp
        [ ("l3pp0", rtlCompressorSum16 (.var "l2pp0") (.var "l2pp1") (.var "l2pp2")),
          ("l3pp1", rtlCompressorCarry16 (.var "l2pp0") (.var "l2pp1") (.var "l2pp2")) ]
        (.letApp
          [ ("l4pp0", rtlCompressorSum16 (.var "l3pp0") (.var "l3pp1") (.var "l2pp3")),
            ("l4pp1", rtlCompressorCarry16 (.var "l3pp0") (.var "l3pp1") (.var "l2pp3")) ]
          (.bits (.add (.var "l4pp0") (.var "l4pp1")) 15 0))))

/-- Sequential `let*`-expanded `RtlExpr` representation matching ACL2's nested single-binding
lambda form for `compress`. -/
def compressExpr8x8LetStar : RtlExpr :=
  [ ("l1pp0", rtlCompressorSum16 (.var "pp0") (.var "pp1") (.var "pp2")),
    ("l1pp1", rtlCompressorCarry16 (.var "pp0") (.var "pp1") (.var "pp2")),
    ("l1pp2", rtlCompressorSum16 (.var "pp3") (.var "pp4") (.var "pp5")),
    ("l1pp3", rtlCompressorCarry16 (.var "pp3") (.var "pp4") (.var "pp5")),
    ("l2pp0", rtlCompressorSum16 (.var "l1pp0") (.var "l1pp1") (.var "l1pp2")),
    ("l2pp1", rtlCompressorCarry16 (.var "l1pp0") (.var "l1pp1") (.var "l1pp2")),
    ("l2pp2", rtlCompressorSum16 (.var "l1pp3") (.var "pp6") (.var "pp7")),
    ("l2pp3", rtlCompressorCarry16 (.var "l1pp3") (.var "pp6") (.var "pp7")),
    ("l3pp0", rtlCompressorSum16 (.var "l2pp0") (.var "l2pp1") (.var "l2pp2")),
    ("l3pp1", rtlCompressorCarry16 (.var "l2pp0") (.var "l2pp1") (.var "l2pp2")),
    ("l4pp0", rtlCompressorSum16 (.var "l3pp0") (.var "l3pp1") (.var "l2pp3")),
    ("l4pp1", rtlCompressorCarry16 (.var "l3pp0") (.var "l3pp1") (.var "l2pp3")) ].foldr
    (fun b acc ↦ .letApp [b] acc) (.bits (.add (.var "l4pp0") (.var "l4pp1")) 15 0)

/-- RHS specification expression `(bits (+ pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7) 15 0)`. -/
def compressRhsExpr8x8 : RtlExpr :=
  .bits (.add (.add (.add (.add (.var "pp0") (.var "pp1")) (.var "pp2")) (.var "pp3"))
    (.add (.add (.add (.var "pp4") (.var "pp5")) (.var "pp6")) (.var "pp7"))) 15 0

/-- Evaluating `compressExpr8x8` in `env` yields `compress8x8` applied to `"pp0"`–`"pp7"`. -/
theorem compressExpr8x8_eval (env : String → ℤ) : compressExpr8x8.eval env =
    compress8x8 (env "pp0") (env "pp1") (env "pp2") (env "pp3")
      (env "pp4") (env "pp5") (env "pp6") (env "pp7") := by
  simp only [compressExpr8x8, eval_letApp, eval_bits, eval_add, eval_var, compress8x8_def,
    applySubstEnv_def, lookupSubst_nil, lookupSubst_cons, beq_iff_eq, String.reduceEq, ↓reduceIte,
    rtlCompressorSum16_eval, rtlCompressorCarry16_eval]

/-- Evaluating `compressRhsExpr8x8` in any environment yields `bits (pp0 + ... + pp7) 15 0`. -/
theorem compressRhsExpr8x8_eval (env : String → ℤ) : compressRhsExpr8x8.eval env =
    bits (env "pp0" + env "pp1" + env "pp2" + env "pp3" +
      env "pp4" + env "pp5" + env "pp6" + env "pp7") 15 0 := by
  simp only [compressRhsExpr8x8, eval_bits, eval_add, eval_var]; ring_nf

/-- The verified processor `ctvCpCheck` succeeds automatically on the `8 × 8` compression tree. -/
theorem compressExpr8x8_ctvCpCheck : ctvCpCheck compressExpr8x8 compressRhsExpr8x8 = true := by
  decide +kernel

/-- `ctvCpCheck` also succeeds on the sequential `let*` form `compressExpr8x8LetStar`. -/
theorem compressExpr8x8LetStar_ctvCpCheck :
    ctvCpCheck compressExpr8x8LetStar compressRhsExpr8x8 = true := by decide +kernel

/-- Both equivalence and deferred `integerp` discharge succeed for the `8 × 8` compression tree. -/
theorem compressExpr8x8_ctvCpCheckWithHyps : ctvCpCheckWithHyps
    ["pp0", "pp1", "pp2", "pp3", "pp4", "pp5", "pp6", "pp7"]
    compressExpr8x8 compressRhsExpr8x8 = true := by decide +kernel

private def env8 (pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 : ℤ) : String → ℤ
  | "pp0" => pp0 | "pp1" => pp1 | "pp2" => pp2 | "pp3" => pp3
  | "pp4" => pp4 | "pp5" => pp5 | "pp6" => pp6 | "pp7" => pp7 | _ => 0

/-- Automated proof of the paper's `compress-lemma-8x8` via `ctvCpCheck_sound`. -/
theorem compressLemma8x8_by_ctvCp (pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 : ℤ) :
    compress8x8 pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 =
      bits (pp0 + pp1 + pp2 + pp3 + pp4 + pp5 + pp6 + pp7) 15 0 := by
  have heq := ctvCpCheck_sound compressExpr8x8_ctvCpCheck (env8 pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7)
  rw [compressExpr8x8_eval, compressRhsExpr8x8_eval] at heq; exact heq

/-! ### Canonical normalization and side-condition sanity benchmarks -/

/-- Canonical argument normalization matches permuted 3-input XOR/majority formulas in a 4-bit
3:2 compressor identity. -/
theorem permCompressor4_ctvCpCheck : ctvCpCheck (.letApp
    [ ("s", .setbits (.const 0) 4 3 0 (.logxor (.var "b") (.logxor (.var "c") (.var "a")))),
      ("c", .setbits (.const 0) 4 3 0 (.ash (.logior (.logand (.var "a") (.var "c"))
        (.logior (.logand (.var "a") (.var "b")) (.logand (.var "c") (.var "b")))) 1)) ]
    (.bits (.add (.var "s") (.var "c")) 3 0))
    (.bits (.add (.add (.var "c") (.var "a")) (.var "b")) 3 0) = true := by decide +kernel

/-- Missing `integerp` assumptions are caught by `missingIntHyps` and rejected by
`checkDeferredIntObls`. -/
theorem compressExpr8x8_missing_pp7 :
    missingIntHyps ["pp0", "pp1", "pp2", "pp3", "pp4", "pp5", "pp6"] compressExpr8x8 =
      some ["pp7"] := by decide +kernel

end Papers.arxiv_2507_19010
