module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.DescriptiveComplexityFPDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `FFP^0` Term Combinators and Deterministic BSS Transition Encoding

This module supplies variable-renaming lemmas, `FFP^0` arithmetic/selection combinators
(`tEqReal`, `tIsZero`, `tGuard`, `tLen`, `tPoly`, `tTupleRank`, `tSum`, `tReadAt`, `tLookupZ`),
and the fixed-point transition term `simFPBody` encoding deterministic runs of an oracle-free
constant-free (`ℚ`-constant) BSS machine. Used by `DescriptiveComplexityFPBSS` for Theorem 4
(`satz:dkt-fuer-prn`) of Meer and Wurm (`arXiv:2502.00680`).

## Main definitions

* `Papers.arxiv_2502_00680.tReadAt`, `tLookupZ`: sign-split index selection and table lookup.
* `Papers.arxiv_2502_00680.bssCfgVal`, `simFPBody`: deterministic BSS configuration encoding
  and single-step fixed-point operator body.

## Main results

* `Papers.arxiv_2502_00680.eval_tLookupZ_some`, `eval_tLookupZ_none`: table lookup semantics.
* `Papers.arxiv_2502_00680.eval_initValTerm`: base-step initialization correctness.
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Variable renaming and term combinators for `FFP0Term` -/

/-- Rename free index variables of a `DiscreteFO` formula along `f`. -/
@[expose] def DiscreteFO.liftVars {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) :
    DiscreteFO d₁ → DiscreteFO d₂
  | .bit v => .bit (f v)
  | .lt u v => .lt (f u) (f v)
  | .eq u v => .eq (f u) (f v)
  | .not φ => .not (φ.liftVars f)
  | .and φ ψ => .and (φ.liftVars f) (ψ.liftVars f)
  | .or φ ψ => .or (φ.liftVars f) (ψ.liftVars f)
  | .existsVar φ =>
    .existsVar (φ.liftVars (Fin.lastCases (Fin.last d₂) (fun i => (f i).castSucc)))
  | .forallVar φ =>
    .forallVar (φ.liftVars (Fin.lastCases (Fin.last d₂) (fun i => (f i).castSucc)))

/-- Semantics of `DiscreteFO.liftVars`. -/
theorem DiscreteFO.eval_liftVars (w : List Bool) :
    ∀ {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (φ : DiscreteFO d₁) (ρ : Fin d₂ → Fin w.length),
      (φ.liftVars f).eval w ρ = φ.eval w (ρ ∘ f)
  | _, _, _, .bit _, _ => rfl
  | _, _, _, .lt _ _, _ => rfl
  | _, _, _, .eq _ _, _ => rfl
  | _, _, f, .not φ, ρ => by simp [DiscreteFO.liftVars, eval_liftVars w f φ ρ]
  | _, _, f, .and φ ψ, ρ => by
    simp [DiscreteFO.liftVars, eval_liftVars w f φ ρ, eval_liftVars w f ψ ρ]
  | _, _, f, .or φ ψ, ρ => by
    simp [DiscreteFO.liftVars, eval_liftVars w f φ ρ, eval_liftVars w f ψ ρ]
  | d₁, d₂, f, .existsVar φ, ρ => by
    simp only [DiscreteFO.liftVars, DiscreteFO.eval_existsVar]
    have hfun : (fun a => (φ.liftVars (Fin.lastCases (Fin.last d₂)
        (fun i => (f i).castSucc))).eval w (Fin.snoc ρ a)) =
        (fun a => φ.eval w (Fin.snoc (ρ ∘ f) a)) := by
      funext a
      rw [eval_liftVars w]
      congr 1; funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [Function.comp_def]
    rw [hfun]
  | d₁, d₂, f, .forallVar φ, ρ => by
    simp only [DiscreteFO.liftVars, DiscreteFO.eval_forallVar]
    have hfun : (fun a => (φ.liftVars (Fin.lastCases (Fin.last d₂)
        (fun i => (f i).castSucc))).eval w (Fin.snoc ρ a)) =
        (fun a => φ.eval w (Fin.snoc (ρ ∘ f) a)) := by
      funext a
      rw [eval_liftVars w]
      congr 1; funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [Function.comp_def]
    rw [hfun]

/-- Extend an index renaming `f : Fin d₁ → Fin d₂` by the identity on `k` appended variables. -/
@[expose] def liftAppend {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (k : ℕ) : Fin (d₁ + k) → Fin (d₂ + k) :=
  Fin.addCases (fun i => Fin.castAdd k (f i)) (fun j => Fin.natAdd d₂ j)

/-- Composition law for `Fin.append` and `liftAppend`. -/
theorem append_comp_liftAppend {α : Type*} {d₁ d₂ k : ℕ} (f : Fin d₁ → Fin d₂)
    (ρ : Fin d₂ → α) (s : Fin k → α) :
    Fin.append ρ s ∘ liftAppend f k = Fin.append (ρ ∘ f) s := by
  funext i
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    simp [liftAppend, Function.comp_def, Fin.append_left, Fin.append_right]

/-- Rename free index variables of an `FFP0Term` along `f`. -/
@[expose] def FFP0Term.liftVars {γ : List ℕ} {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) :
    FFP0Term γ d₁ → FFP0Term γ d₂
  | .rat q => .rat q
  | .rank v => .rank (f v)
  | .chi φ => .chi (φ.liftVars f)
  | .add a b => .add (a.liftVars f) (b.liftVars f)
  | .sub a b => .sub (a.liftVars f) (b.liftVars f)
  | .mul a b => .mul (a.liftVars f) (b.liftVars f)
  | .div a b => .div (a.liftVars f) (b.liftVars f)
  | .sg a => .sg (a.liftVars f)
  | .maxOver k body => .maxOver k (body.liftVars (liftAppend f k))
  | .fpApp idx args => .fpApp idx (fun i => f (args i))
  | .fixpoint r body args => .fixpoint r (body.liftVars (liftAppend f r)) (fun i => f (args i))

/-- Semantics of `FFP0Term.liftVars`. -/
theorem FFP0Term.eval_liftVars (w : List Bool) :
    ∀ {γ : List ℕ} {d₁ d₂ : ℕ} (f : Fin d₁ → Fin d₂) (t : FFP0Term γ d₁)
      (env : FFP0Env w.length γ) (ρ : Fin d₂ → Fin w.length),
      (t.liftVars f).eval w env ρ = t.eval w env (ρ ∘ f)
  | _, _, _, _, .rat _, _, _ => rfl
  | _, _, _, _, .rank _, _, _ => rfl
  | _, _, _, f, .chi φ, _, ρ => by
    simp [FFP0Term.liftVars, DiscreteFO.eval_liftVars]
  | _, _, _, f, .add a b, env, ρ => by
    simp [FFP0Term.liftVars, eval_liftVars w f a env ρ, eval_liftVars w f b env ρ]
  | _, _, _, f, .sub a b, env, ρ => by
    simp [FFP0Term.liftVars, eval_liftVars w f a env ρ, eval_liftVars w f b env ρ]
  | _, _, _, f, .mul a b, env, ρ => by
    simp [FFP0Term.liftVars, eval_liftVars w f a env ρ, eval_liftVars w f b env ρ]
  | _, _, _, f, .div a b, env, ρ => by
    simp [FFP0Term.liftVars, eval_liftVars w f a env ρ, eval_liftVars w f b env ρ]
  | _, _, _, f, .sg a, env, ρ => by
    simp [FFP0Term.liftVars, eval_liftVars w f a env ρ]
  | _, _, _, f, .maxOver k body, env, ρ => by
    simp only [FFP0Term.liftVars, FFP0Term.eval_maxOver]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    rw [eval_liftVars w (liftAppend f k) body env (Fin.append ρ s), append_comp_liftAppend]
  | _, _, _, _, .fpApp _ _, _, _ => rfl
  | _, _, _, f, .fixpoint r body args, env, ρ => by
    simp only [FFP0Term.liftVars, FFP0Term.eval_fixpoint]
    have hF : (fun Z x => (body.liftVars (liftAppend f r)).eval w (.cons Z env) (Fin.append ρ x)) =
        (fun Z x => body.eval w (.cons Z env) (Fin.append (ρ ∘ f) x)) := by
      funext Z x
      rw [eval_liftVars w (liftAppend f r) body (.cons Z env) (Fin.append ρ x),
        append_comp_liftAppend]
    rw [hF]; rfl

/-- `optMaxList` returns `none` whenever `none` appears in the list. -/
theorem optMaxList_none_of_mem_none {l : List (Option ℝ)} (h : none ∈ l) :
    optMaxList l = none := by
  induction l with
  | nil => simp only [List.not_mem_nil] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp only [List.mem_singleton] at h; subst h; rfl
    | cons y ys =>
      rw [optMaxList_cons_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · simp
      · rw [ih h']; simp

/-- `tEqReal a b` evaluates to `some 1` if `a = b`, `some 0` if `a ≠ b`, and `none` if either
operand is `none`. -/
@[expose] def tEqReal {γ : List ℕ} {d : ℕ} (a b : FFP0Term γ d) : FFP0Term γ d :=
  .mul (.sg (.sub a b)) (.sg (.sub b a))

/-- Evaluation of `tEqReal` on defined operands. -/
theorem eval_tEqReal {γ : List ℕ} {d : ℕ} (w : List Bool) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) (a b : FFP0Term γ d) {va vb : ℝ}
    (ha : a.eval w env ρ = some va) (hb : b.eval w env ρ = some vb) :
    (tEqReal a b).eval w env ρ = some (if va = vb then 1 else 0) := by
  simp only [tEqReal, FFP0Term.eval_mul, FFP0Term.eval_sg, FFP0Term.eval_sub, ha, hb,
    optSub_some_some, optSg_some, optMul_some_some, Option.some.injEq]
  by_cases heq : va = vb
  · subst heq; simp [realSg_of_nonneg (le_refl _)]
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have h1 : ¬ (0 ≤ va - vb) := by linarith
      have h2 : 0 ≤ vb - va := by linarith
      simp [heq, realSg_of_not_nonneg h1, realSg_of_nonneg h2]
    · have h1 : 0 ≤ va - vb := by linarith
      have h2 : ¬ (0 ≤ vb - va) := by linarith
      simp [heq, realSg_of_nonneg h1, realSg_of_not_nonneg h2]

/-- Equality test with `0`. -/
@[expose] def tIsZero {γ : List ℕ} {d : ℕ} (a : FFP0Term γ d) : FFP0Term γ d :=
  tEqReal a (.rat 0)

/-- Evaluation of `tIsZero` on a defined operand. -/
theorem eval_tIsZero {γ : List ℕ} {d : ℕ} (w : List Bool) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) (a : FFP0Term γ d) {va : ℝ} (ha : a.eval w env ρ = some va) :
    (tIsZero a).eval w env ρ = some (if va = 0 then 1 else 0) :=
  eval_tEqReal w env ρ a (.rat 0) ha (by simp)

/-- Strictness guard `(g - g) + x`: evaluates to `x` if `g` is defined, and `none` if `g = none`. -/
@[expose] def tGuard {γ : List ℕ} {d : ℕ} (g x : FFP0Term γ d) : FFP0Term γ d :=
  .add (.sub g g) x

/-- Evaluation of `tGuard` when the guard is defined. -/
theorem eval_tGuard_some {γ : List ℕ} {d : ℕ} (w : List Bool) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) (g x : FFP0Term γ d) {vg : ℝ} (hg : g.eval w env ρ = some vg) :
    (tGuard g x).eval w env ρ = x.eval w env ρ := by
  simp [tGuard, hg]

/-- Evaluation of `tGuard` when the guard is `none`. -/
theorem eval_tGuard_none {γ : List ℕ} {d : ℕ} (w : List Bool) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) (g x : FFP0Term γ d) (hg : g.eval w env ρ = none) :
    (tGuard g x).eval w env ρ = none := by
  simp [tGuard, hg]

/-- `FFP^0` term evaluating to the universe size `(|w| : ℝ)` whenever `|w| > 0`. -/
@[expose] def tLen {γ : List ℕ} {d : ℕ} : FFP0Term γ d :=
  .add (.maxOver 1 (.rank (Fin.last d))) (.rat 1)

/-- Evaluation of `tLen` on nonempty words. -/
theorem eval_tLen {γ : List ℕ} {d : ℕ} {w : List Bool} (hn : 0 < w.length)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) :
    (tLen (γ := γ) (d := d)).eval w env ρ = some (w.length : ℝ) := by
  simp only [tLen, FFP0Term.eval_add, FFP0Term.eval_maxOver, FFP0Term.eval_rank, FFP0Term.eval_rat,
    Rat.cast_one]
  have hmax : optMaxList ((enumTuples w.length 1).map fun s =>
      some ((Fin.append ρ s (Fin.last d)).val : ℝ)) = some ((w.length - 1 : ℕ) : ℝ) := by
    rw [optMaxList_some_iff]
    have happ : ∀ s : Fin 1 → Fin w.length, Fin.append ρ s (Fin.last d) = s 0 := by
      intro s
      have : Fin.last d = Fin.natAdd d (0 : Fin 1) := by ext; simp
      rw [this, Fin.append_right]
    simp only [happ]
    refine ⟨fun x hx => ?_, ?_, fun r hr => ?_⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    · refine List.mem_map.mpr ⟨fun _ => ⟨w.length - 1, by omega⟩, mem_enumTuples _, ?_⟩
      rfl
    · obtain ⟨s, _, hs⟩ := List.mem_map.mp hr
      cases hs
      exact_mod_cast (show (s 0).val ≤ w.length - 1 by have := (s 0).isLt; omega)
  rw [hmax, optAdd_some_some, Option.some.injEq]
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- Constant natural-number power of an `FFP0Term`. -/
@[expose] def tPow {γ : List ℕ} {d : ℕ} (a : FFP0Term γ d) : ℕ → FFP0Term γ d
  | 0 => .rat 1
  | k + 1 => .mul (tPow a k) a

/-- Evaluation of `tPow`. -/
theorem eval_tPow {γ : List ℕ} {d : ℕ} (w : List Bool) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) (a : FFP0Term γ d) {v : ℝ} (ha : a.eval w env ρ = some v) (k : ℕ) :
    (tPow a k).eval w env ρ = some (v ^ k) := by
  induction k with
  | zero => simp [tPow]
  | succ k ih => simp [tPow, ih, ha, pow_succ]

/-- Evaluation of a fixed polynomial `p : Polynomial ℕ` on an `FFP0Term`. -/
@[expose] def tPoly {γ : List ℕ} {d : ℕ} (p : Polynomial ℕ) (x : FFP0Term γ d) : FFP0Term γ d :=
  (List.range (p.natDegree + 1)).foldl
    (fun (acc : FFP0Term γ d) (k : ℕ) => .add acc (.mul (.rat (p.coeff k : ℚ)) (tPow x k))) (.rat 0)

/-- Evaluation of `tPoly`. -/
theorem eval_tPoly {γ : List ℕ} {d : ℕ} (w : List Bool) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) (p : Polynomial ℕ) (x : FFP0Term γ d) (n : ℕ)
    (hx : x.eval w env ρ = some (n : ℝ)) :
    (tPoly p x).eval w env ρ = some ((p.eval n : ℕ) : ℝ) := by
  have hfold : ∀ (l : List ℕ) (acc : FFP0Term γ d) (va : ℝ),
      acc.eval w env ρ = some va →
      (l.foldl (fun (a : FFP0Term γ d) (k : ℕ) =>
        .add a (.mul (.rat (p.coeff k : ℚ)) (tPow x k))) acc).eval w env ρ =
        some (va + (l.map fun k => ((p.coeff k * n ^ k : ℕ) : ℝ)).sum) := by
    intro l
    induction l with
    | nil => intro acc va hacc; simp [hacc]
    | cons k l ih =>
      intro acc va hacc
      simp only [List.foldl_cons]
      have hstep : (FFP0Term.add acc (.mul (.rat (p.coeff k : ℚ)) (tPow x k))).eval w env ρ =
          some (va + ((p.coeff k * n ^ k : ℕ) : ℝ)) := by
        simp [hacc, eval_tPow w env ρ x hx k]
      rw [ih _ _ hstep]
      simp only [List.map_cons, List.sum_cons, Option.some.injEq]
      ring
  unfold tPoly
  rw [hfold _ _ 0 (by simp), zero_add]
  congr 1
  have hsum : ∀ N : ℕ, ((List.range N).map fun k => ((p.coeff k * n ^ k : ℕ) : ℝ)).sum =
      ((∑ k ∈ Finset.range N, p.coeff k * n ^ k : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih, Finset.sum_range_succ, Nat.cast_add]
  rw [hsum (p.natDegree + 1)]
  congr 1
  exact (Polynomial.eval_eq_sum_range (p := p) (x := n)).symm

/-- Base-`|w|` numeric rank of an `m`-tuple of index variables. -/
@[expose] def tTupleRank {γ : List ℕ} {d : ℕ} : {m : ℕ} → (Fin m → Fin d) → FFP0Term γ d
  | 0, _ => .rat 0
  | m' + 1, u => .add (.mul (.rank (u 0)) (tPow tLen m')) (tTupleRank (fun i => u i.succ))

/-- Evaluation of `tTupleRank` agrees with `tupleVal`. -/
theorem eval_tTupleRank {γ : List ℕ} {d m : ℕ} {w : List Bool} (hn : 0 < w.length)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length) (u : Fin m → Fin d) :
    (tTupleRank u).eval w env ρ = some (tupleVal (fun i => ρ (u i)) : ℝ) := by
  induction m with
  | zero => simp [tTupleRank]
  | succ m' ih =>
    simp only [tTupleRank, FFP0Term.eval_add, FFP0Term.eval_mul, FFP0Term.eval_rank,
      eval_tPow w env ρ tLen (eval_tLen hn env ρ) m', ih (fun i => u i.succ),
      optMul_some_some, optAdd_some_some, Option.some.injEq]
    have ht : tupleVal (fun i => ρ (u i)) =
        (ρ (u 0)).val * w.length ^ m' + tupleVal (fun i : Fin m' => ρ (u i.succ)) := by
      rw [tupleVal_succ, Nat.add_comm]; rfl
    rw [ht]; push_cast; rfl

/-- Finite sum of a list of `FFP0Term`s. -/
@[expose] def tSum {γ : List ℕ} {d : ℕ} : List (FFP0Term γ d) → FFP0Term γ d
  | [] => .rat 0
  | a :: rest => .add a (tSum rest)

@[simp] theorem tSum_nil {γ : List ℕ} {d : ℕ} : tSum ([] : List (FFP0Term γ d)) = .rat 0 := rfl
@[simp] theorem tSum_cons {γ : List ℕ} {d : ℕ} (a : FFP0Term γ d) (rest : List (FFP0Term γ d)) :
    tSum (a :: rest) = .add a (tSum rest) := rfl

/-- Evaluation of `tSum` on defined summands. -/
theorem eval_tSum {γ : List ℕ} {d : ℕ} (w : List Bool) (env : FFP0Env w.length γ)
    (ρ : Fin d → Fin w.length) (l : List (FFP0Term γ d)) (vals : List ℝ)
    (hlen : l.length = vals.length)
    (h : ∀ i (hi : i < l.length), (l[i]'hi).eval w env ρ = some (vals[i]'(hlen ▸ hi))) :
    (tSum l).eval w env ρ = some vals.sum := by
  induction l generalizing vals with
  | nil =>
    cases vals with
    | nil => simp
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons a rest ih =>
    cases vals with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons v vs =>
      simp only [tSum_cons, FFP0Term.eval_add, List.sum_cons]
      have ha := h 0 (by simp)
      have hr := ih vs (by simp only [List.length_cons] at hlen; omega) fun i hi => by
        have hstep := h (i + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.getElem_cons_succ] using hstep
      simp only [List.getElem_cons_zero] at ha
      rw [ha, hr, optAdd_some_some]

/-- Sign-split selection recovering `val(u₀)` at the unique tuple `u₀` with `sel(u₀) = 1`. -/
@[expose] def tReadAt {γ : List ℕ} {d : ℕ} (k : ℕ)
    (sel val : FFP0Term γ (d + k)) : FFP0Term γ d :=
  .sub
    (.maxOver k (.mul sel (.mul (.sg val) val)))
    (.maxOver k (.mul sel (.mul (.sub (.rat 1) (.sg val)) (.sub (.rat 0) val))))

/-- When `sel` selects a unique `u₀` where `val` is defined, `tReadAt` returns `val u₀`. -/
theorem eval_tReadAt_unique {γ : List ℕ} {d k : ℕ} (w : List Bool)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length)
    (sel val : FFP0Term γ (d + k)) (u₀ : Fin k → Fin w.length) {v : ℝ}
    (hsel : ∀ u, sel.eval w env (Fin.append ρ u) = some (if u = u₀ then 1 else 0))
    (hval : val.eval w env (Fin.append ρ u₀) = some v) :
    (tReadAt k sel val).eval w env ρ = some v := by
  simpa only [tReadAt, FFP0Term.eval_sub, FFP0Term.eval_maxOver, FFP0Term.eval_mul,
    FFP0Term.eval_sg, FFP0Term.eval_rat, Rat.cast_one, Rat.cast_zero] using
    optMaxList_readAt_eq u₀ hsel hval

/-- When `sel` is identically `0` on a nonempty tuple domain, `tReadAt` returns `some 0`. -/
theorem eval_tReadAt_allZero {γ : List ℕ} {d k : ℕ} {w : List Bool}
    (hn : 0 < w.length ^ k) (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length)
    (sel val : FFP0Term γ (d + k))
    (hsel : ∀ u, sel.eval w env (Fin.append ρ u) = some 0) :
    (tReadAt k sel val).eval w env ρ = some 0 := by
  have hne : enumTuples w.length k ≠ [] := by
    intro h
    have := enumTuples_length w.length k
    rw [h, List.length_nil] at this; omega
  have hzero : ∀ (g : (Fin k → Fin w.length) → Option ℝ),
      (∀ u, g u = some 0) → optMaxList ((enumTuples w.length k).map g) = some 0 := by
    intro g hg
    rw [optMaxList_some_iff]
    obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨fun x hx => ?_, List.mem_map.mpr ⟨u0, hu0, hg u0⟩, fun r hr => ?_⟩
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; rw [hg u]; rfl
    · obtain ⟨u, _, hgu⟩ := List.mem_map.mp hr; rw [hg u] at hgu; cases hgu; exact le_rfl
  simp only [tReadAt, FFP0Term.eval_sub, FFP0Term.eval_maxOver, FFP0Term.eval_mul]
  rw [hzero _ (fun u => by rw [hsel u, optMul_zero_left]),
    hzero _ (fun u => by rw [hsel u, optMul_zero_left])]
  simp

/-- When `sel u₀ = some 1` and `val u₀ = none`, `tReadAt` returns `none`. -/
theorem eval_tReadAt_none {γ : List ℕ} {d k : ℕ} (w : List Bool)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length)
    (sel val : FFP0Term γ (d + k)) (u₀ : Fin k → Fin w.length)
    (hsel : sel.eval w env (Fin.append ρ u₀) = some 1)
    (hval : val.eval w env (Fin.append ρ u₀) = none) :
    (tReadAt k sel val).eval w env ρ = none := by
  simp only [tReadAt, FFP0Term.eval_sub, FFP0Term.eval_maxOver, FFP0Term.eval_mul,
    FFP0Term.eval_sg]
  have hmem : none ∈ (enumTuples w.length k).map fun s =>
      optMul (sel.eval w env (Fin.append ρ s))
        (optMul (optSg (val.eval w env (Fin.append ρ s))) (val.eval w env (Fin.append ρ s))) := by
    refine List.mem_map.mpr ⟨u₀, mem_enumTuples u₀, ?_⟩
    rw [hsel, hval]; simp
  rw [optMaxList_none_of_mem_none hmem]; rfl

/-! ### Packing `(tag, idx, t)` into a single `(2 + m + m)`-ary fixed point -/

/-- Contiguous slice of `m` variables starting at offset `off` inside `Fin d`. -/
@[expose] def fpBlock {d : ℕ} (off m : ℕ) (h : off + m ≤ d) : Fin m → Fin d :=
  fun i => ⟨off + i.val, by have := i.isLt; omega⟩

@[simp] theorem fpBlock_apply {d : ℕ} (off m : ℕ) (h : off + m ≤ d) (i : Fin m) :
    (fpBlock off m h i).val = off + i.val := rfl

/-- Pack three variable blocks `(tg, ix, vt)` of lengths `2, m, m` into a `2 + m + m` tuple. -/
@[expose] def pack3 {m d : ℕ} (tg : Fin 2 → Fin d) (ix vt : Fin m → Fin d) :
    Fin (2 + m + m) → Fin d :=
  fun i =>
    if h1 : i.val < 2 then tg ⟨i.val, h1⟩
    else if h2 : i.val < 2 + m then ix ⟨i.val - 2, by omega⟩
    else vt ⟨i.val - (2 + m), by have := i.isLt; omega⟩

/-- Pack three domain-element tuples `(tg, ix, vt)` of lengths `2, m, m` into a single tuple. -/
@[expose] def pack3Fin {n m : ℕ} (tg : Fin 2 → Fin n) (ix vt : Fin m → Fin n) :
    Fin (2 + m + m) → Fin n :=
  fun i =>
    if h1 : i.val < 2 then tg ⟨i.val, h1⟩
    else if h2 : i.val < 2 + m then ix ⟨i.val - 2, by omega⟩
    else vt ⟨i.val - (2 + m), by have := i.isLt; omega⟩

@[simp] theorem pack3Fin_apply_lt_two {n m : ℕ} (tg : Fin 2 → Fin n) (ix vt : Fin m → Fin n)
    (i : Fin 2) :
    pack3Fin tg ix vt ⟨i.val, by have := i.isLt; omega⟩ = tg i := by
  simp [pack3Fin, i.isLt]

@[simp] theorem pack3Fin_apply_two_add {n m : ℕ} (tg : Fin 2 → Fin n) (ix vt : Fin m → Fin n)
    (i : Fin m) :
    pack3Fin tg ix vt ⟨2 + i.val, by have := i.isLt; omega⟩ = ix i := by
  have h1 : ¬ 2 + i.val < 2 := by omega
  have h2 : 2 + i.val < 2 + m := by have := i.isLt; omega
  simp [pack3Fin, h1, h2]

@[simp] theorem pack3Fin_apply_two_add_m_add {n m : ℕ} (tg : Fin 2 → Fin n)
    (ix vt : Fin m → Fin n) (i : Fin m) :
    pack3Fin tg ix vt ⟨2 + m + i.val, by have := i.isLt; omega⟩ = vt i := by
  have h1 : ¬ 2 + m + i.val < 2 := by omega
  have h2 : ¬ 2 + m + i.val < 2 + m := by omega
  simp [pack3Fin, h1, h2]

/-- Valuation composition commutes with `pack3`. -/
theorem pack3_comp {n m d : ℕ} (ρ : Fin d → Fin n)
    (tg : Fin 2 → Fin d) (ix vt : Fin m → Fin d) :
    (fun i => ρ (pack3 tg ix vt i)) =
      pack3Fin (fun i => ρ (tg i)) (fun i => ρ (ix i)) (fun i => ρ (vt i)) := by
  funext i; unfold pack3 pack3Fin; split_ifs <;> rfl

/-- Look up `Z(tagVal, idxVal, vt)` from the head fixed-point function `Z` of arity `2 + m + m`. -/
@[expose] def tLookupZ {m : ℕ} {γ : List ℕ} {d : ℕ}
    (tagVal idxVal : FFP0Term ((2 + m + m) :: γ) d) (vt : Fin m → Fin d) :
    FFP0Term ((2 + m + m) :: γ) d :=
  let vTg : Fin 2 → Fin (d + (2 + m)) := fpBlock d 2 (by omega)
  let vIx : Fin m → Fin (d + (2 + m)) := fpBlock (d + 2) m (by omega)
  let vt' : Fin m → Fin (d + (2 + m)) := fun i => Fin.castAdd (2 + m) (vt i)
  let sel : FFP0Term ((2 + m + m) :: γ) (d + (2 + m)) :=
    .mul (tEqReal (tTupleRank vTg) (tagVal.liftVars (Fin.castAdd (2 + m))))
      (tEqReal (tTupleRank vIx) (idxVal.liftVars (Fin.castAdd (2 + m))))
  let val : FFP0Term ((2 + m + m) :: γ) (d + (2 + m)) :=
    .fpApp ⟨0, by simp⟩ (pack3 vTg vIx vt')
  tReadAt (2 + m) sel val

/-- Defined lookup via `tLookupZ`. -/
theorem eval_tLookupZ_some {m : ℕ} {γ : List ℕ} {d : ℕ} {w : List Bool}
    (hn : 0 < w.length) (Z : (Fin (2 + m + m) → Fin w.length) → Option ℝ)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length)
    (tagVal idxVal : FFP0Term ((2 + m + m) :: γ) d) (vt : Fin m → Fin d)
    {c j : ℕ} (hc : c < w.length ^ 2) (hj : j < w.length ^ m)
    (hTag : tagVal.eval w (.cons Z env) ρ = some (c : ℝ))
    (hIdx : idxVal.eval w (.cons Z env) ρ = some (j : ℝ)) {v : ℝ}
    (hZ : Z (pack3Fin (tupleOfVal hn 2 c) (tupleOfVal hn m j) (fun i => ρ (vt i))) = some v) :
    (tLookupZ tagVal idxVal vt).eval w (.cons Z env) ρ = some v := by
  let u₀ : Fin (2 + m) → Fin w.length := fun i =>
    if h : i.val < 2 then tupleOfVal hn 2 c ⟨i.val, h⟩
    else tupleOfVal hn m j ⟨i.val - 2, by have := i.isLt; omega⟩
  have hsplit : ∀ u : Fin (2 + m) → Fin w.length,
      (fun i : Fin 2 => Fin.append ρ u (fpBlock d 2 (by omega) i)) =
        (fun i : Fin 2 => u ⟨i.val, by have := i.isLt; omega⟩) ∧
      (fun i : Fin m => Fin.append ρ u (fpBlock (d + 2) m (by omega) i)) =
        (fun i : Fin m => u ⟨2 + i.val, by have := i.isLt; omega⟩) := by
    intro u; constructor <;> funext i
    · have h1 : fpBlock (d := d + (2 + m)) d 2 (by omega) i =
          Fin.natAdd d ⟨i.val, by have := i.isLt; omega⟩ := by ext; simp [fpBlock]
      rw [h1, Fin.append_right]
    · have h1 : fpBlock (d := d + (2 + m)) (d + 2) m (by omega) i =
          Fin.natAdd d ⟨2 + i.val, by have := i.isLt; omega⟩ := by ext; simp [fpBlock]; omega
      rw [h1, Fin.append_right]
  unfold tLookupZ
  refine eval_tReadAt_unique w (.cons Z env) ρ _ _ u₀ (fun u => ?_) ?_
  · simp only [FFP0Term.eval_mul]
    have hcomp : Fin.append ρ u ∘ Fin.castAdd (2 + m) = ρ := by
      funext i; simp [Fin.append_left]
    have hTag' : (tagVal.liftVars (Fin.castAdd (2 + m))).eval w (.cons Z env) (Fin.append ρ u) =
        some (c : ℝ) := by rw [FFP0Term.eval_liftVars, hcomp]; exact hTag
    have hIdx' : (idxVal.liftVars (Fin.castAdd (2 + m))).eval w (.cons Z env) (Fin.append ρ u) =
        some (j : ℝ) := by rw [FFP0Term.eval_liftVars, hcomp]; exact hIdx
    rw [eval_tEqReal w (.cons Z env) (Fin.append ρ u) _ _ (eval_tTupleRank hn _ _ _) hTag',
      eval_tEqReal w (.cons Z env) (Fin.append ρ u) _ _ (eval_tTupleRank hn _ _ _) hIdx']
    simp only [optMul_some_some, Option.some.injEq, (hsplit u).1, (hsplit u).2]
    have hiff : (u = u₀) ↔
        ((tupleVal (fun i : Fin 2 => u ⟨i.val, by have := i.isLt; omega⟩) : ℝ) = (c : ℝ) ∧
         (tupleVal (fun i : Fin m => u ⟨2 + i.val, by have := i.isLt; omega⟩) : ℝ) = (j : ℝ)) := by
      rw [Nat.cast_inj, Nat.cast_inj]
      constructor
      · rintro rfl
        have h1 : (fun i : Fin 2 => u₀ ⟨i.val, by have := i.isLt; omega⟩) = tupleOfVal hn 2 c := by
          funext i; simp only [u₀, i.isLt, ↓reduceDIte]
        have h2 : (fun i : Fin m => u₀ ⟨2 + i.val, by have := i.isLt; omega⟩) =
            tupleOfVal hn m j := by
          funext i
          simp only [u₀, show ¬ 2 + i.val < 2 by omega, ↓reduceDIte]
          congr 1; ext; simp
        rw [h1, h2, tupleVal_tupleOfVal hn 2 c hc, tupleVal_tupleOfVal hn m j hj]
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        have h1' : (fun i : Fin 2 => u ⟨i.val, by have := i.isLt; omega⟩) = tupleOfVal hn 2 c :=
          tupleVal_injective (by rw [h1, tupleVal_tupleOfVal hn 2 c hc])
        have h2' : (fun i : Fin m => u ⟨2 + i.val, by have := i.isLt; omega⟩) =
            tupleOfVal hn m j :=
          tupleVal_injective (by rw [h2, tupleVal_tupleOfVal hn m j hj])
        funext i; dsimp only [u₀]; split_ifs with hi
        · exact congrFun h1' ⟨i.val, hi⟩
        · have := congrFun h2' ⟨i.val - 2, by have := i.isLt; omega⟩
          convert this using 2; ext; simp; omega
    by_cases hu : u = u₀
    · obtain ⟨h1, h2⟩ := hiff.mp hu
      subst hu; rw [h1, h2]; simp
    · by_cases h1 : (tupleVal (fun i : Fin 2 => u ⟨i.val, by have := i.isLt; omega⟩) : ℝ) =
          (c : ℝ)
      · have h2 : (tupleVal (fun i : Fin m => u ⟨2 + i.val, by have := i.isLt; omega⟩) : ℝ) ≠
            (j : ℝ) := fun h2 => hu (hiff.mpr ⟨h1, h2⟩)
        simp [hu, h1, h2]
      · simp [hu, h1]
  · simp only [FFP0Term.eval_fpApp, FFP0Env.get_zero]
    change Z (fun i : Fin (2 + m + m) =>
      Fin.append ρ u₀ (pack3 (fpBlock d 2 (by omega)) (fpBlock (d + 2) m (by omega))
        (fun i => Fin.castAdd (2 + m) (vt i)) i)) = some v
    rw [pack3_comp (Fin.append ρ u₀), (hsplit u₀).1, (hsplit u₀).2]
    have h1 : (fun i : Fin 2 => u₀ ⟨i.val, by have := i.isLt; omega⟩) = tupleOfVal hn 2 c := by
      funext i; simp only [u₀, i.isLt, ↓reduceDIte]
    have h2 : (fun i : Fin m => u₀ ⟨2 + i.val, by have := i.isLt; omega⟩) = tupleOfVal hn m j := by
      funext i
      simp only [u₀, show ¬ 2 + i.val < 2 by omega, ↓reduceDIte]
      congr 1; ext; simp
    have h3 : (fun i : Fin m => Fin.append ρ u₀ (Fin.castAdd (2 + m) (vt i))) =
        fun i => ρ (vt i) := by funext i; simp [Fin.append_left]
    rw [h1, h2, h3]; exact hZ

/-- Undefined lookup via `tLookupZ`. -/
theorem eval_tLookupZ_none {m : ℕ} {γ : List ℕ} {d : ℕ} {w : List Bool}
    (hn : 0 < w.length) (Z : (Fin (2 + m + m) → Fin w.length) → Option ℝ)
    (env : FFP0Env w.length γ) (ρ : Fin d → Fin w.length)
    (tagVal idxVal : FFP0Term ((2 + m + m) :: γ) d) (vt : Fin m → Fin d)
    {c j : ℕ} (hc : c < w.length ^ 2) (hj : j < w.length ^ m)
    (hTag : tagVal.eval w (.cons Z env) ρ = some (c : ℝ))
    (hIdx : idxVal.eval w (.cons Z env) ρ = some (j : ℝ))
    (hZ : Z (pack3Fin (tupleOfVal hn 2 c) (tupleOfVal hn m j) (fun i => ρ (vt i))) = none) :
    (tLookupZ tagVal idxVal vt).eval w (.cons Z env) ρ = none := by
  let u₀ : Fin (2 + m) → Fin w.length := fun i =>
    if h : i.val < 2 then tupleOfVal hn 2 c ⟨i.val, h⟩
    else tupleOfVal hn m j ⟨i.val - 2, by have := i.isLt; omega⟩
  have h1 : (fun i : Fin 2 => Fin.append ρ u₀ (fpBlock d 2 (by omega) i)) =
      tupleOfVal hn 2 c := by
    funext i
    have hx : fpBlock (d := d + (2 + m)) d 2 (by omega) i =
        Fin.natAdd d ⟨i.val, by have := i.isLt; omega⟩ := by ext; simp [fpBlock]
    rw [hx, Fin.append_right]; simp only [u₀, i.isLt, ↓reduceDIte]
  have h2 : (fun i : Fin m => Fin.append ρ u₀ (fpBlock (d + 2) m (by omega) i)) =
      tupleOfVal hn m j := by
    funext i
    have hx : fpBlock (d := d + (2 + m)) (d + 2) m (by omega) i =
        Fin.natAdd d ⟨2 + i.val, by have := i.isLt; omega⟩ := by ext; simp [fpBlock]; omega
    rw [hx, Fin.append_right]
    simp only [u₀, show ¬ 2 + i.val < 2 by omega, ↓reduceDIte]
    congr 1; ext; simp
  have h3 : (fun i : Fin m => Fin.append ρ u₀ (Fin.castAdd (2 + m) (vt i))) =
      fun i => ρ (vt i) := by funext i; simp [Fin.append_left]
  unfold tLookupZ
  refine eval_tReadAt_none w (.cons Z env) ρ _ _ u₀ ?_ ?_
  · simp only [FFP0Term.eval_mul]
    have hcomp : Fin.append ρ u₀ ∘ Fin.castAdd (2 + m) = ρ := by
      funext i; simp [Fin.append_left]
    have hTag' : (tagVal.liftVars (Fin.castAdd (2 + m))).eval w (.cons Z env) (Fin.append ρ u₀) =
        some (c : ℝ) := by rw [FFP0Term.eval_liftVars, hcomp]; exact hTag
    have hIdx' : (idxVal.liftVars (Fin.castAdd (2 + m))).eval w (.cons Z env) (Fin.append ρ u₀) =
        some (j : ℝ) := by rw [FFP0Term.eval_liftVars, hcomp]; exact hIdx
    rw [eval_tEqReal w (.cons Z env) (Fin.append ρ u₀) _ _ (eval_tTupleRank hn _ _ _) hTag',
      eval_tEqReal w (.cons Z env) (Fin.append ρ u₀) _ _ (eval_tTupleRank hn _ _ _) hIdx']
    rw [h1, h2, tupleVal_tupleOfVal hn 2 c hc, tupleVal_tupleOfVal hn m j hj]
    simp
  · simp only [FFP0Term.eval_fpApp, FFP0Env.get_zero]
    change Z (fun i : Fin (2 + m + m) =>
      Fin.append ρ u₀ (pack3 (fpBlock d 2 (by omega)) (fpBlock (d + 2) m (by omega))
        (fun i => Fin.castAdd (2 + m) (vt i)) i)) = none
    rw [pack3_comp (Fin.append ρ u₀), h1, h2, h3]; exact hZ

/-! ### Deterministic BSS state encoding and fixed-point step body -/

/-- Encodes `(pc, halted)` of a BSS configuration into `{0, ..., C + 2}`. -/
@[expose] def bssStateCode (C : ℕ) (cfg : BSSConfig) : ℕ :=
  match cfg.halted with
  | some true => C + 1
  | some false => C + 2
  | none => min cfg.pc C

theorem bssStateCode_of_halted_none {C : ℕ} {cfg : BSSConfig} (hh : cfg.halted = none) :
    bssStateCode C cfg = min cfg.pc C := by simp [bssStateCode, hh]

theorem bssStateCode_of_halted_true {C : ℕ} {cfg : BSSConfig} (hh : cfg.halted = some true) :
    bssStateCode C cfg = C + 1 := by simp [bssStateCode, hh]

theorem bssStateCode_of_halted_false {C : ℕ} {cfg : BSSConfig} (hh : cfg.halted = some false) :
    bssStateCode C cfg = C + 2 := by simp [bssStateCode, hh]

theorem bssStateCode_lt (C : ℕ) (cfg : BSSConfig) : bssStateCode C cfg < C + 3 := by
  unfold bssStateCode; cases cfg.halted with
  | none => exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  | some b => cases b <;> (dsimp only; omega)

/-- Real-valued table entry `(tg, ix, k)` of deterministic BSS configuration at step `k`. -/
@[expose] noncomputable def bssCfgVal (M : RationalBSSMachine) (w : List Bool) (k tg ix : ℕ) : ℝ :=
  let cfg := M.toReal.run ∅ (bitsToReals w) [] k
  if tg = 0 then (bssStateCode M.code.length cfg : ℝ)
  else if tg = 1 then (cfg.head : ℝ)
  else if tg = 2 then cfg.regs ix
  else if tg = 3 then cfg.tape ix
  else 0

@[simp] theorem bssCfgVal_zero (M : RationalBSSMachine) (w : List Bool) (k ix : ℕ) :
    bssCfgVal M w k 0 ix =
      (bssStateCode M.code.length (M.toReal.run ∅ (bitsToReals w) [] k) : ℝ) := rfl

@[simp] theorem bssCfgVal_one (M : RationalBSSMachine) (w : List Bool) (k ix : ℕ) :
    bssCfgVal M w k 1 ix = ((M.toReal.run ∅ (bitsToReals w) [] k).head : ℝ) := rfl

@[simp] theorem bssCfgVal_two (M : RationalBSSMachine) (w : List Bool) (k ix : ℕ) :
    bssCfgVal M w k 2 ix = (M.toReal.run ∅ (bitsToReals w) [] k).regs ix := rfl

@[simp] theorem bssCfgVal_three (M : RationalBSSMachine) (w : List Bool) (k ix : ℕ) :
    bssCfgVal M w k 3 ix = (M.toReal.run ∅ (bitsToReals w) [] k).tape ix := rfl

theorem bssCfgVal_of_ge_four (M : RationalBSSMachine) (w : List Bool) (k tg ix : ℕ)
    (htg : 4 ≤ tg) : bssCfgVal M w k tg ix = 0 := by
  unfold bssCfgVal; split_ifs <;> first | rfl | omega

/-- The BSS tape head position after `k` steps is at most `k`. -/
theorem head_le_step (M : RealBSSMachine) (A : Set (List ℝ)) (y z : List ℝ) (k : ℕ) :
    (M.run A y z k).head ≤ k :=
  (M.head_and_qlen_le A y z k).1

/-- Polynomial-to-monomial upper bound exponent for `FFP^0` table indexing. -/
theorem exists_fp_exp_bound (p : Polynomial ℕ) (R : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ n : ℕ, 2 ≤ n →
      p.eval n + 2 ≤ n ^ m ∧ R + 2 ≤ n ^ m ∧ n + 2 ≤ n ^ m := by
  let C := ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k
  refine ⟨p.natDegree + C + R + 4, by omega, fun n hn => ?_⟩
  have hpow_ge : ∀ e : ℕ, e + 2 ≤ 2 ^ (e + 2) := by
    intro e
    induction e with
    | zero => decide
    | succ e ih =>
      have : 2 ^ (e + 1 + 2) = 2 * 2 ^ (e + 2) := by rw [pow_succ']
      omega
  have hpe : p.eval n ≤ C * n ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * n ^ k
        ≤ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * n ^ p.natDegree :=
          Finset.sum_le_sum fun k hk => Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = C * n ^ p.natDegree := (Finset.sum_mul _ _ _).symm
  have h1 : 2 ^ (C + R + 4) ≤ n ^ (C + R + 4) := Nat.pow_le_pow_left hn _
  have h2 : C + R + 4 ≤ 2 ^ (C + R + 4) := by simpa [Nat.add_assoc] using hpow_ge (C + R + 2)
  have h3 : (C + R + 4) * n ^ p.natDegree ≤ n ^ (p.natDegree + C + R + 4) := by
    rw [show p.natDegree + C + R + 4 = (C + R + 4) + p.natDegree by omega, pow_add]
    exact Nat.mul_le_mul_right _ (h2.trans h1)
  have hnp : 1 ≤ n ^ p.natDegree := Nat.one_le_pow _ _ (by omega)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have : n ^ 2 ≤ n ^ (p.natDegree + C + R + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- Fixed-point arity `2 + m + m` encoding `(tag, idx, time)`. -/
abbrev simArity (m : ℕ) : ℕ := 2 + m + m

/-- Initial tape value at `t = 0` for index `ix` (for `tag = 3`). -/
@[expose] def initTapeTerm (m : ℕ) {d : ℕ} (ix : Fin m → Fin d) : FFP0Term [simArity m] d :=
  let vIx := tTupleRank ix
  let bitRead : FFP0Term [simArity m] d :=
    .maxOver 1
      (.mul (tEqReal (.add (.rank (Fin.last d)) (.rat 1)) (vIx.liftVars (Fin.castAdd 1)))
        (.chi (.bit (Fin.last d))))
  .add (.mul (tIsZero vIx) tLen) bitRead

/-- Evaluation of `initTapeTerm`. -/
theorem eval_initTapeTerm (m : ℕ) {d : ℕ} {w : List Bool} (hn : 0 < w.length)
    (Z : (Fin (simArity m) → Fin w.length) → Option ℝ) (ρ : Fin d → Fin w.length)
    (ix : Fin m → Fin d) :
    (initTapeTerm m ix).eval w (.cons Z .nil) ρ =
      some ((BSSConfig.init (bitsToReals w) []).tape (tupleVal fun i => ρ (ix i))) := by
  set h := tupleVal fun i => ρ (ix i)
  have hLen := eval_tLen (γ := [simArity m]) (d := d) hn (.cons Z .nil) ρ
  have hIx : (tTupleRank ix).eval w (.cons Z .nil) ρ = some (h : ℝ) :=
    eval_tTupleRank (γ := [simArity m]) hn (.cons Z .nil) ρ ix
  have hZ0 := eval_tIsZero w (.cons Z .nil) ρ (tTupleRank ix) hIx
  have hcomp : ∀ s : Fin 1 → Fin w.length, Fin.append ρ s ∘ Fin.castAdd 1 = ρ := by
    intro s; funext i; simp [Fin.append_left]
  have happLast : ∀ s : Fin 1 → Fin w.length, Fin.append ρ s (Fin.last d) = s 0 := by
    intro s
    have : Fin.last d = Fin.natAdd d (0 : Fin 1) := by ext; simp
    rw [this, Fin.append_right]
  have hBitTerm (s : Fin 1 → Fin w.length) :
      (FFP0Term.mul (tEqReal (.add (.rank (Fin.last d)) (.rat 1))
          ((tTupleRank ix).liftVars (Fin.castAdd 1)))
        (.chi (.bit (Fin.last d)))).eval w (.cons Z .nil) (Fin.append ρ s) =
      some (if ((s 0).val : ℝ) + 1 = (h : ℝ) then (if w[(s 0).val]'(s 0).isLt then 1 else 0)
        else 0) := by
    simp only [FFP0Term.eval_mul, FFP0Term.eval_chi]
    have hL : (FFP0Term.add (.rank (Fin.last d)) (.rat 1) : FFP0Term [simArity m] (d + 1)).eval w
        (.cons Z .nil) (Fin.append ρ s) = some (((s 0).val : ℝ) + 1) := by
      simp [happLast]
    have hR : ((tTupleRank ix).liftVars (Fin.castAdd 1)).eval w (.cons Z .nil) (Fin.append ρ s) =
        some (h : ℝ) := by
      rw [FFP0Term.eval_liftVars, hcomp]; exact hIx
    rw [eval_tEqReal w (.cons Z .nil) (Fin.append ρ s) _ _ hL hR]
    simp only [DiscreteFO.eval_bit, happLast, optMul_some_some, Option.some.injEq]
    split_ifs <;> ring
  have hEval : (initTapeTerm m ix).eval w (.cons Z .nil) ρ =
      optAdd (optMul ((tIsZero (tTupleRank ix)).eval w (.cons Z .nil) ρ)
        (tLen.eval w (.cons Z .nil) ρ))
        (optMaxList ((enumTuples w.length 1).map fun s =>
          (FFP0Term.mul (tEqReal (.add (.rank (Fin.last d)) (.rat 1))
              ((tTupleRank ix).liftVars (Fin.castAdd 1)))
            (.chi (.bit (Fin.last d)))).eval w (.cons Z .nil) (Fin.append ρ s))) := rfl
  by_cases hh0 : h = 0
  · have hmax : optMaxList ((enumTuples w.length 1).map fun s =>
        (FFP0Term.mul (tEqReal (.add (.rank (Fin.last d)) (.rat 1))
            ((tTupleRank ix).liftVars (Fin.castAdd 1)))
          (.chi (.bit (Fin.last d)))).eval w (.cons Z .nil) (Fin.append ρ s)) = some 0 := by
      rw [optMaxList_some_iff]
      refine ⟨fun x hx => ?_, ?_, fun r hr => ?_⟩
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; rw [hBitTerm s]; rfl
      · refine List.mem_map.mpr ⟨fun _ => ⟨0, hn⟩, mem_enumTuples _, ?_⟩
        rw [hBitTerm]; simp [hh0]
      · obtain ⟨s, _, hs⟩ := List.mem_map.mp hr
        rw [hBitTerm s] at hs
        have hne : ((s 0).val : ℝ) + 1 ≠ (h : ℝ) := by
          rw [hh0, Nat.cast_zero]; exact ne_of_gt (by positivity)
        simp only [hne, ↓reduceIte, Option.some.injEq] at hs; linarith
    rw [hEval, hZ0, hLen, hmax, BSSConfig.init_tape_apply]
    simp only [hh0, Nat.cast_zero, ↓reduceIte, optMul_some_some, optAdd_some_some,
      length_bitsToReals, Option.some.injEq]
    ring
  · by_cases hhLe : h ≤ w.length
    · let s₀ : Fin 1 → Fin w.length := fun _ => ⟨h - 1, by omega⟩
      have hmax : optMaxList ((enumTuples w.length 1).map fun s =>
          (FFP0Term.mul (tEqReal (.add (.rank (Fin.last d)) (.rat 1))
              ((tTupleRank ix).liftVars (Fin.castAdd 1)))
            (.chi (.bit (Fin.last d)))).eval w (.cons Z .nil) (Fin.append ρ s)) =
          some (if w[h - 1]'(by omega) then 1 else 0) := by
        refine optMaxList_enumTuples_unique s₀ (by split_ifs <;> norm_num) ?_ fun s hs => ?_
        · rw [hBitTerm s₀]
          have heq : ((s₀ 0).val : ℝ) + 1 = (h : ℝ) := by
            dsimp only [s₀]; rw [Nat.cast_sub (by omega)]; push_cast; ring
          simp [heq, s₀]
        · rw [hBitTerm s]
          have hne : ((s 0).val : ℝ) + 1 ≠ (h : ℝ) := by
            intro heq
            have hnat : (s 0).val + 1 = h := by exact_mod_cast heq
            have h0 : (s 0).val = h - 1 := by omega
            apply hs; funext i; fin_cases i; exact Fin.ext (by simpa [s₀] using h0)
          simp [hne]
      have hlt : h - 1 < (bitsToReals w).length := by rw [length_bitsToReals]; omega
      rw [hEval, hZ0, hLen, hmax, BSSConfig.init_tape_apply]
      simp only [show (h : ℝ) ≠ 0 by exact_mod_cast hh0, ↓reduceIte, optMul_some_some,
        optAdd_some_some, hh0, hlt, ↓reduceDIte, bitsToReals_getElem w hlt, Option.some.injEq]
      split_ifs <;> ring
    · have hmax : optMaxList ((enumTuples w.length 1).map fun s =>
          (FFP0Term.mul (tEqReal (.add (.rank (Fin.last d)) (.rat 1))
              ((tTupleRank ix).liftVars (Fin.castAdd 1)))
            (.chi (.bit (Fin.last d)))).eval w (.cons Z .nil) (Fin.append ρ s)) = some 0 := by
        rw [optMaxList_some_iff]
        refine ⟨fun x hx => ?_, ?_, fun r hr => ?_⟩
        · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; rw [hBitTerm s]; rfl
        · refine List.mem_map.mpr ⟨fun _ => ⟨0, hn⟩, mem_enumTuples _, ?_⟩
          rw [hBitTerm]
          have hne : (1 : ℝ) ≠ (h : ℝ) := by norm_cast; omega
          simp only [Nat.cast_zero, zero_add, hne, ↓reduceIte]
        · obtain ⟨s, _, hs⟩ := List.mem_map.mp hr
          rw [hBitTerm s] at hs
          have hne : ((s 0).val : ℝ) + 1 ≠ (h : ℝ) := by
            have := (s 0).isLt; norm_cast; omega
          simp only [hne, ↓reduceIte, Option.some.injEq] at hs; linarith
      have hnotlt : ¬ h - 1 < (bitsToReals w).length := by rw [length_bitsToReals]; omega
      rw [hEval, hZ0, hLen, hmax, BSSConfig.init_tape_apply]
      simp only [show (h : ℝ) ≠ 0 by exact_mod_cast hh0, ↓reduceIte, optMul_some_some,
        optAdd_some_some, hh0, hnotlt, ↓reduceDIte, Option.some.injEq]
      ring

/-- Initial value `Z(tg, ix, 0)` at time step `0`. -/
@[expose] def initValTerm (m : ℕ) {d : ℕ} (tg : Fin 2 → Fin d) (ix : Fin m → Fin d) :
    FFP0Term [simArity m] d :=
  .mul (tEqReal (tTupleRank tg) (.rat 3)) (initTapeTerm m ix)

/-- Evaluation of `initValTerm` matches `bssCfgVal` at step `0`. -/
theorem eval_initValTerm (M : RationalBSSMachine) (m : ℕ) {d : ℕ} {w : List Bool}
    (hn : 0 < w.length) (Z : (Fin (simArity m) → Fin w.length) → Option ℝ)
    (ρ : Fin d → Fin w.length) (tg : Fin 2 → Fin d) (ix : Fin m → Fin d) :
    (initValTerm m tg ix).eval w (.cons Z .nil) ρ =
      some (bssCfgVal M w 0 (tupleVal fun i => ρ (tg i)) (tupleVal fun i => ρ (ix i))) := by
  have hTg := eval_tTupleRank (γ := [simArity m]) hn (.cons Z .nil) ρ tg
  have h3 : (FFP0Term.rat 3 : FFP0Term [simArity m] d).eval w (.cons Z .nil) ρ = some (3 : ℝ) := by
    simp
  have hEq := eval_tEqReal w (.cons Z .nil) ρ (tTupleRank tg) (.rat 3) hTg h3
  have hTp := eval_initTapeTerm m hn Z ρ ix
  simp only [initValTerm, FFP0Term.eval_mul, hEq, hTp, optMul_some_some, Option.some.injEq,
    bssCfgVal, BSSMachine.run_zero]
  set t := tupleVal fun i => ρ (tg i)
  by_cases ht3 : t = 3
  · rw [ht3]; simp
  · have h3r : (t : ℝ) ≠ 3 := by exact_mod_cast ht3
    simp only [h3r, ↓reduceIte, zero_mul]
    split_ifs <;> simp [bssStateCode]

/-- Single-instruction transition value for `(tg, ix)` given predecessor time `vs`. -/
@[expose] def instrStepTerm (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (inst : BSSInstr ℚ) : FFP0Term [simArity m] d :=
  let vTg := tTupleRank tg
  let vIx := tTupleRank ix
  let curHd : FFP0Term [simArity m] d := tLookupZ (.rat 1) (.rat 0) vs
  let curReg (r : ℕ) : FFP0Term [simArity m] d := tLookupZ (.rat 2) (.rat (r : ℚ)) vs
  let curRegIx : FFP0Term [simArity m] d := tLookupZ (.rat 2) vIx vs
  let curTapeIx : FFP0Term [simArity m] d := tLookupZ (.rat 3) vIx vs
  let combine (nPC nHd nRg nTp : FFP0Term [simArity m] d) : FFP0Term [simArity m] d :=
    tSum
      [ .mul (tEqReal vTg (.rat 0)) nPC,
        .mul (tEqReal vTg (.rat 1)) nHd,
        .mul (tEqReal vTg (.rat 2)) nRg,
        .mul (tEqReal vTg (.rat 3)) nTp ]
  let updReg (dst : ℕ) (val : FFP0Term [simArity m] d) : FFP0Term [simArity m] d :=
    .add (.mul (tEqReal vIx (.rat (dst : ℚ))) val)
      (.mul (.sub (.rat 1) (tEqReal vIx (.rat (dst : ℚ)))) curRegIx)
  match inst with
  | .const dst c next =>
    combine (.rat (min next C : ℚ)) curHd (updReg dst (.rat c)) curTapeIx
  | .copy dst src next =>
    combine (.rat (min next C : ℚ)) curHd (updReg dst (curReg src)) curTapeIx
  | .add dst a b next =>
    combine (.rat (min next C : ℚ)) curHd (updReg dst (.add (curReg a) (curReg b))) curTapeIx
  | .sub dst a b next =>
    combine (.rat (min next C : ℚ)) curHd (updReg dst (.sub (curReg a) (curReg b))) curTapeIx
  | .mul dst a b next =>
    combine (.rat (min next C : ℚ)) curHd (updReg dst (.mul (curReg a) (curReg b))) curTapeIx
  | .div dst a b next =>
    let zB := tIsZero (curReg b)
    let safeDiv := .div (curReg a) (.add (curReg b) zB)
    let nPC := .add (.mul zB (.rat ((C + 2 : ℕ) : ℚ)))
      (.mul (.sub (.rat 1) zB) (.rat (min next C : ℚ)))
    let nRg := .add (.mul zB curRegIx) (.mul (.sub (.rat 1) zB) (updReg dst safeDiv))
    combine nPC curHd nRg curTapeIx
  | .load dst next =>
    combine (.rat (min next C : ℚ)) curHd (updReg dst (tLookupZ (.rat 3) curHd vs)) curTapeIx
  | .loadWitness dst next =>
    combine (.rat (min next C : ℚ)) curHd (updReg dst (.rat 0)) curTapeIx
  | .store r next =>
    let nTp := .add (.mul (tEqReal vIx curHd) (curReg r))
      (.mul (.sub (.rat 1) (tEqReal vIx curHd)) curTapeIx)
    combine (.rat (min next C : ℚ)) curHd curRegIx nTp
  | .moveLeft next =>
    let nHd := .mul (.sub (.rat 1) (tIsZero curHd)) (.sub curHd (.rat 1))
    combine (.rat (min next C : ℚ)) nHd curRegIx curTapeIx
  | .moveRight next =>
    combine (.rat (min next C : ℚ)) (.add curHd (.rat 1)) curRegIx curTapeIx
  | .branchGe r g l =>
    let sR := .sg (curReg r)
    let nPC := .add (.mul sR (.rat (min g C : ℚ))) (.mul (.sub (.rat 1) sR) (.rat (min l C : ℚ)))
    combine nPC curHd curRegIx curTapeIx
  | .queryClear next | .queryPush _ next =>
    combine (.rat (min next C : ℚ)) curHd curRegIx curTapeIx
  | .queryOracle _ _ =>
    combine (.rat ((C + 2 : ℕ) : ℚ)) curHd curRegIx curTapeIx
  | .accept =>
    combine (.rat ((C + 1 : ℕ) : ℚ)) curHd curRegIx curTapeIx
  | .reject =>
    combine (.rat ((C + 2 : ℕ) : ℚ)) curHd curRegIx curTapeIx

/-- Full step transition value for `(tg, ix)` from predecessor step `vs`, guarded on `PC(vs)`. -/
@[expose] def stepValTerm (M : RationalBSSMachine) (m : ℕ) {d : ℕ} (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) : FFP0Term [simArity m] d :=
  let C := M.code.length
  let vTg := tTupleRank tg
  let vIx := tTupleRank ix
  let curPC : FFP0Term [simArity m] d := tLookupZ (.rat 0) (.rat 0) vs
  let curHd : FFP0Term [simArity m] d := tLookupZ (.rat 1) (.rat 0) vs
  let curRegIx : FFP0Term [simArity m] d := tLookupZ (.rat 2) vIx vs
  let curTapeIx : FFP0Term [simArity m] d := tLookupZ (.rat 3) vIx vs
  let stayWithPC (newPC : ℕ) : FFP0Term [simArity m] d :=
    tSum
      [ .mul (tEqReal vTg (.rat 0)) (.rat (newPC : ℚ)),
        .mul (tEqReal vTg (.rat 1)) curHd,
        .mul (tEqReal vTg (.rat 2)) curRegIx,
        .mul (tEqReal vTg (.rat 3)) curTapeIx ]
  let branches : List (FFP0Term [simArity m] d) :=
    [ .mul (tEqReal curPC (.rat (C : ℚ))) (stayWithPC (C + 2)),
      .mul (tEqReal curPC (.rat ((C + 1 : ℕ) : ℚ))) (stayWithPC (C + 1)),
      .mul (tEqReal curPC (.rat ((C + 2 : ℕ) : ℚ))) (stayWithPC (C + 2)) ] ++
    M.code.zipIdx.map fun entry =>
      .mul (tEqReal curPC (.rat (entry.2 : ℚ))) (instrStepTerm m C tg ix vs entry.1)
  tGuard curPC (tSum branches)

/-- Fixed-point operator body `F(Z, tg, ix, t)` simulating `M`. -/
@[expose] def simFPBody (M : RationalBSSMachine) (m : ℕ) : FFP0Term [simArity m] (0 + simArity m) :=
  let d0 := 0 + simArity m
  let tg0 : Fin 2 → Fin d0 := fpBlock 0 2 (by unfold d0 simArity; omega)
  let ix0 : Fin m → Fin d0 := fpBlock 2 m (by unfold d0 simArity; omega)
  let vt0 : Fin m → Fin d0 := fpBlock (2 + m) m (by unfold d0 simArity; omega)
  let tgS : Fin 2 → Fin (d0 + m) := fun i => Fin.castAdd m (tg0 i)
  let ixS : Fin m → Fin (d0 + m) := fun i => Fin.castAdd m (ix0 i)
  let vtS : Fin m → Fin (d0 + m) := fun i => Fin.castAdd m (vt0 i)
  let vsS : Fin m → Fin (d0 + m) := fpBlock d0 m le_rfl
  .add
    (.mul (.chi (dfoTupleIsMin vt0)) (initValTerm m tg0 ix0))
    (tReadAt m (.chi (dfoTupleSucc vsS vtS)) (stepValTerm M m tgS ixS vsS))

/-! ### Semantic characterization lemmas for `instrStepTerm`, `stepValTerm`, and `simFPBody` -/

theorem instrStepTerm_const (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (dst : ℕ) (c : ℚ) (next : ℕ) :
    instrStepTerm m C tg ix vs (.const dst c next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2))
            (.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ))) (.rat c))
              (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
                (tLookupZ (.rat 2) (tTupleRank ix) vs))),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_copy (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (dst src next : ℕ) :
    instrStepTerm m C tg ix vs (.copy dst src next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2))
            (.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ)))
                (tLookupZ (.rat 2) (.rat (src : ℚ)) vs))
              (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
                (tLookupZ (.rat 2) (tTupleRank ix) vs))),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_add (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (dst a b next : ℕ) :
    instrStepTerm m C tg ix vs (.add dst a b next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2))
            (.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ)))
                (.add (tLookupZ (.rat 2) (.rat (a : ℚ)) vs)
                  (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)))
              (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
                (tLookupZ (.rat 2) (tTupleRank ix) vs))),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_sub (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (dst a b next : ℕ) :
    instrStepTerm m C tg ix vs (.sub dst a b next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2))
            (.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ)))
                (.sub (tLookupZ (.rat 2) (.rat (a : ℚ)) vs)
                  (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)))
              (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
                (tLookupZ (.rat 2) (tTupleRank ix) vs))),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_mul (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (dst a b next : ℕ) :
    instrStepTerm m C tg ix vs (.mul dst a b next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2))
            (.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ)))
                (.mul (tLookupZ (.rat 2) (.rat (a : ℚ)) vs)
                  (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)))
              (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
                (tLookupZ (.rat 2) (tTupleRank ix) vs))),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_div (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (dst a b next : ℕ) :
    let curA := tLookupZ (.rat 2) (.rat (a : ℚ)) vs
    let curB := tLookupZ (.rat 2) (.rat (b : ℚ)) vs
    let zB := tIsZero curB
    let safeDiv := .div curA (.add curB zB)
    let upd := .add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ))) safeDiv)
      (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
        (tLookupZ (.rat 2) (tTupleRank ix) vs))
    instrStepTerm m C tg ix vs (.div dst a b next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0))
            (.add (.mul zB (.rat ((C + 2 : ℕ) : ℚ)))
              (.mul (.sub (.rat 1) zB) (.rat (min next C : ℚ)))),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2))
            (.add (.mul zB (tLookupZ (.rat 2) (tTupleRank ix) vs))
              (.mul (.sub (.rat 1) zB) upd)),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_load (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (dst next : ℕ) :
    instrStepTerm m C tg ix vs (.load dst next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2))
            (.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ)))
                (tLookupZ (.rat 3) (tLookupZ (.rat 1) (.rat 0) vs) vs))
              (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
                (tLookupZ (.rat 2) (tTupleRank ix) vs))),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_loadWitness (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) (dst next : ℕ) :
    instrStepTerm m C tg ix vs (.loadWitness dst next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2))
            (.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ))) (.rat 0))
              (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
                (tLookupZ (.rat 2) (tTupleRank ix) vs))),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_store (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (r next : ℕ) :
    let curHd := tLookupZ (.rat 1) (.rat 0) vs
    instrStepTerm m C tg ix vs (.store r next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) curHd,
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3))
            (.add (.mul (tEqReal (tTupleRank ix) curHd) (tLookupZ (.rat 2) (.rat (r : ℚ)) vs))
              (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) curHd))
                (tLookupZ (.rat 3) (tTupleRank ix) vs))) ] := rfl

theorem instrStepTerm_moveLeft (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) (next : ℕ) :
    let curHd := tLookupZ (.rat 1) (.rat 0) vs
    instrStepTerm m C tg ix vs (.moveLeft next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1))
            (.mul (.sub (.rat 1) (tIsZero curHd)) (.sub curHd (.rat 1))),
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_moveRight (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) (next : ℕ) :
    instrStepTerm m C tg ix vs (.moveRight next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (.add (tLookupZ (.rat 1) (.rat 0) vs) (.rat 1)),
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_branchGe (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) (r g l : ℕ) :
    let sR := FFP0Term.sg (tLookupZ (.rat 2) (.rat (r : ℚ)) vs)
    instrStepTerm m C tg ix vs (.branchGe r g l) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0))
            (.add (.mul sR (.rat (min g C : ℚ)))
              (.mul (.sub (.rat 1) sR) (.rat (min l C : ℚ)))),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_queryClear (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) (next : ℕ) :
    instrStepTerm m C tg ix vs (.queryClear next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_queryPush (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) (r next : ℕ) :
    instrStepTerm m C tg ix vs (.queryPush r next) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (min next C : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_queryOracle (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) (nY nN : ℕ) :
    instrStepTerm m C tg ix vs (.queryOracle nY nN) =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat ((C + 2 : ℕ) : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_accept (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) :
    instrStepTerm m C tg ix vs .accept =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat ((C + 1 : ℕ) : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

theorem instrStepTerm_reject (m : ℕ) {d : ℕ} (C : ℕ) (tg : Fin 2 → Fin d)
    (ix vs : Fin m → Fin d) :
    instrStepTerm m C tg ix vs .reject =
      tSum
        [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat ((C + 2 : ℕ) : ℚ)),
          .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
          .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ] := rfl

/-- Evaluation characterization of `stepValTerm`. -/
theorem eval_stepValTerm (M : RationalBSSMachine) (m : ℕ) {d : ℕ} (w : List Bool)
    (env : FFP0Env w.length [simArity m]) (ρ : Fin d → Fin w.length)
    (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d) :
    let C := M.code.length
    let vTg := tTupleRank tg
    let vIx := tTupleRank ix
    let curPC : FFP0Term [simArity m] d := tLookupZ (.rat 0) (.rat 0) vs
    let stayWithPC (newPC : ℕ) : FFP0Term [simArity m] d :=
      tSum
        [ .mul (tEqReal vTg (.rat 0)) (.rat (newPC : ℚ)),
          .mul (tEqReal vTg (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
          .mul (tEqReal vTg (.rat 2)) (tLookupZ (.rat 2) vIx vs),
          .mul (tEqReal vTg (.rat 3)) (tLookupZ (.rat 3) vIx vs) ]
    (stepValTerm M m tg ix vs).eval w env ρ =
      (tGuard curPC (tSum
        ([ .mul (tEqReal curPC (.rat (C : ℚ))) (stayWithPC (C + 2)),
           .mul (tEqReal curPC (.rat ((C + 1 : ℕ) : ℚ))) (stayWithPC (C + 1)),
           .mul (tEqReal curPC (.rat ((C + 2 : ℕ) : ℚ))) (stayWithPC (C + 2)) ] ++
         M.code.zipIdx.map fun entry =>
           .mul (tEqReal curPC (.rat (entry.2 : ℚ)))
             (instrStepTerm m C tg ix vs entry.1)))).eval w env ρ := rfl

/-- Evaluation characterization of `simFPBody`. -/
theorem eval_simFPBody (M : RationalBSSMachine) (m : ℕ) (w : List Bool)
    (env : FFP0Env w.length [simArity m]) (ρ : Fin (0 + simArity m) → Fin w.length) :
    let d0 := 0 + simArity m
    let tg0 : Fin 2 → Fin d0 := fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega)
    let ix0 : Fin m → Fin d0 := fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega)
    let vt0 : Fin m → Fin d0 := fpBlock (2 + m) m (by change (2 + m) + m ≤ 0 + (2 + m + m); omega)
    let tgS : Fin 2 → Fin (d0 + m) := fun i => Fin.castAdd m (tg0 i)
    let ixS : Fin m → Fin (d0 + m) := fun i => Fin.castAdd m (ix0 i)
    let vtS : Fin m → Fin (d0 + m) := fun i => Fin.castAdd m (vt0 i)
    let vsS : Fin m → Fin (d0 + m) := fpBlock d0 m le_rfl
    (simFPBody M m).eval w env ρ =
      optAdd
        (optMul (some (if (dfoTupleIsMin vt0).eval w ρ then 1 else 0))
          ((initValTerm m tg0 ix0).eval w env ρ))
        ((tReadAt m (.chi (dfoTupleSucc vsS vtS)) (stepValTerm M m tgS ixS vsS)).eval w env ρ) :=
  rfl

end Papers.arxiv_2502_00680
