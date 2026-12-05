module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01194.QueryPrimitives
public import Papers.arxiv_2505_01194.UpperHull

/-!
# Linear-Time Kirkpatrick–Seidel Upper-Bridge Finding (`arXiv:2505.01194`, Section 4.1)

Formalization of the linear-time Kirkpatrick–Seidel pair-pruning upper-bridge decision tree
(`main.tex:430`, `main.tex:460-462`), built on `Cslib.DecisionTree` and `Cslib.Query.select`.

## Main definitions

* `Papers.arxiv_2505_01194.pairSlope`, `Papers.arxiv_2505_01194.slopeLeQuery`,
  `Papers.arxiv_2505_01194.dtSelectSlope`: pair slopes and linear-time median-slope selection.
* `Papers.arxiv_2505_01194.supportVal`, `Papers.arxiv_2505_01194.dtMaxSupport`: supporting-line
  linear functional and extreme maximizer scan.
* `Papers.arxiv_2505_01194.upperBridgeTree`, `Papers.arxiv_2505_01194.findBridgeTree`:
  Kirkpatrick–Seidel pair-pruning bridge-finding decision tree.

## Main results

* `Papers.arxiv_2505_01194.upperBridgeTree_pathLength_le`,
  `Papers.arxiv_2505_01194.findBridgeTree_pathLength_le`: `≤ 140 * cand.length` queries on
  every input array.
* `Papers.arxiv_2505_01194.upperBridgeTree_correct`,
  `Papers.arxiv_2505_01194.findBridgeTree_correct`: returns the unique upper-hull bridge
  `(p_i, p_j)` across any lexicographic split `(L, R)` on a general-position set.
-/

public section

namespace Papers.arxiv_2505_01194

open Cslib Cslib.Query

/-! ### Slope Comparison, Supporting-Line Extrema, and Pair Pruning -/

/-- Slope `(I v 1 - I u 1) / (I v 0 - I u 0)` of a pair `(u, v)`. -/
noncomputable def pairSlope {n : ℕ} (I : PointArray n) (e : Fin n × Fin n) : ℝ :=
  (I e.2 1 - I e.1 1) / (I e.2 0 - I e.1 0)

/-- Total preorder query comparing slopes of two pairs. -/
noncomputable def slopeLeQuery {n : ℕ} (e₁ e₂ : Fin n × Fin n) (I : PointArray n) : Bool := by
  classical
  exact decide (pairSlope I e₁ ≤ pairSlope I e₂)

/-- Linear-time median slope selection via `Cslib.Query.select`. -/
noncomputable def dtSelectSlope {n : ℕ} (k : ℕ) (ps : List (Fin n × Fin n)) :
    DecisionTree (PointArray n → Bool) (Option (Fin n × Fin n)) :=
  leFreeMToTree (fun e₁ e₂ I ↦ slopeLeQuery e₁ e₂ I) (select k ps)

/-- `dtSelectSlope` performs at most `37 * ps.length` slope comparisons. -/
theorem dtSelectSlope_pathLength_le {n : ℕ} (k : ℕ) (ps : List (Fin n × Fin n))
    (I : PointArray n) :
    dtPathLen (dtSelectSlope k ps) (fun q ↦ q I) ≤ 37 * ps.length := by
  rw [dtSelectSlope, dtPathLen_leFreeMToTree]
  exact select_countQueries_le (cmpOracle (fun e₁ e₂ I ↦ slopeLeQuery e₁ e₂ I) I) k ps

/-- `dtSelectSlope` returns an exact `k`-th slope order statistic when `k < ps.length`. -/
theorem dtSelectSlope_correct {n : ℕ} {k : ℕ} {ps : List (Fin n × Fin n)} (hk : k < ps.length)
    (I : PointArray n) :
    ∃ m, (dtSelectSlope k ps).eval (fun q ↦ q I) = some m ∧
      @List.IsOrderStatistic (Fin n × Fin n) (fun a b ↦ pairSlope I a ≤ pairSlope I b)
        (Classical.decRel _) ps k m := by
  classical
  let r : (Fin n × Fin n) → (Fin n × Fin n) → Prop := fun a b ↦ pairSlope I a ≤ pairSlope I b
  have htot : Std.Total r := ⟨fun a b ↦ le_total (pairSlope I a) (pairSlope I b)⟩
  have htr : IsTrans (Fin n × Fin n) r := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
  rw [dtSelectSlope, eval_leFreeMToTree]
  have horacle : ∀ a b,
      cmpOracle (fun e₁ e₂ I ↦ slopeLeQuery e₁ e₂ I) I (.le a b) = decide (r a b) := by
    intro a b
    rw [cmpOracle_le]
    simp only [slopeLeQuery, r]
  exact select_isOrderStatistic r (cmpOracle (fun e₁ e₂ I ↦ slopeLeQuery e₁ e₂ I) I) horacle hk

/-- Supporting-line linear functional $f_K(w) = (b_x - a_x) w_y - (b_y - a_y) w_x$ for pair
`e = (a, b)`. -/
def supportVal {n : ℕ} (I : PointArray n) (e : Fin n × Fin n) (i : Fin n) : ℝ :=
  (I e.2 0 - I e.1 0) * I i 1 - (I e.2 1 - I e.1 1) * I i 0

private def supportMinRel {n : ℕ} (I : PointArray n) (e : Fin n × Fin n) (a b : Fin n) : Prop :=
  supportVal I e b < supportVal I e a ∨
    (supportVal I e a = supportVal I e b ∧ lexLe (I a) (I b))

private def supportMaxRel {n : ℕ} (I : PointArray n) (e : Fin n × Fin n) (a b : Fin n) : Prop :=
  supportVal I e b < supportVal I e a ∨
    (supportVal I e a = supportVal I e b ∧ lexLe (I b) (I a))

private lemma supportMinRel_total {n : ℕ} (I : PointArray n) (e : Fin n × Fin n) (a b : Fin n) :
    supportMinRel I e a b ∨ supportMinRel I e b a := by
  rcases lt_trichotomy (supportVal I e b) (supportVal I e a) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lexLe_total (I a) (I b) with l | l
    · exact Or.inl (Or.inr ⟨h.symm, l⟩)
    · exact Or.inr (Or.inr ⟨h, l⟩)
  · exact Or.inr (Or.inl h)

private lemma supportMinRel_trans {n : ℕ} (I : PointArray n) (e : Fin n × Fin n)
    {a b c : Fin n} (h1 : supportMinRel I e a b) (h2 : supportMinRel I e b c) :
    supportMinRel I e a c := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lexLe_trans l1 l2⟩

private lemma supportMaxRel_total {n : ℕ} (I : PointArray n) (e : Fin n × Fin n) (a b : Fin n) :
    supportMaxRel I e a b ∨ supportMaxRel I e b a := by
  rcases lt_trichotomy (supportVal I e b) (supportVal I e a) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lexLe_total (I b) (I a) with l | l
    · exact Or.inl (Or.inr ⟨h.symm, l⟩)
    · exact Or.inr (Or.inr ⟨h, l⟩)
  · exact Or.inr (Or.inl h)

private lemma supportMaxRel_trans {n : ℕ} (I : PointArray n) (e : Fin n × Fin n)
    {a b c : Fin n} (h1 : supportMaxRel I e a b) (h2 : supportMaxRel I e b c) :
    supportMaxRel I e a c := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lexLe_trans l2 l1⟩

/-- Find the lexicographically smallest maximizer `pk` and largest maximizer `pm` of
`supportVal I e` over `x :: xs`, in `2 * xs.length` queries. -/
noncomputable def dtMaxSupport {n : ℕ} (e : Fin n × Fin n) (x : Fin n) (xs : List (Fin n)) :
    DecisionTree (PointArray n → Bool) (Fin n × Fin n) := by
  classical
  exact dtBind
    (dtBestAux (fun cur cand I ↦ decide (supportMinRel I e cand cur)) x xs) fun pk ↦
    dtBind (dtBestAux (fun cur cand I ↦ decide (supportMaxRel I e cand cur)) x xs) fun pm ↦
    .leaf (pk, pm)

/-- `dtMaxSupport` uses `2 * xs.length` binary queries. -/
theorem dtPathLen_dtMaxSupport {n : ℕ} (e : Fin n × Fin n) (x : Fin n) (xs : List (Fin n))
    (I : PointArray n) :
    dtPathLen (dtMaxSupport e x xs) (fun q ↦ q I) = 2 * xs.length := by
  classical
  simp only [dtMaxSupport, dtPathLen_dtBind, dtPathLen_dtBestAux, dtPathLen_leaf]
  omega

/-- Specification of `dtMaxSupport`: returns lexicographically smallest and largest maximizers of
`supportVal I e` on `x :: xs`. -/
theorem eval_dtMaxSupport_spec {n : ℕ} (e : Fin n × Fin n) (x : Fin n) (xs : List (Fin n))
    (I : PointArray n) :
    let res := (dtMaxSupport e x xs).eval (fun q ↦ q I)
    res.1 ∈ x :: xs ∧ res.2 ∈ x :: xs ∧
    (∀ y ∈ x :: xs, supportVal I e y ≤ supportVal I e res.1) ∧
    (∀ y ∈ x :: xs, supportVal I e y = supportVal I e res.1 → lexLe (I res.1) (I y)) ∧
    supportVal I e res.1 = supportVal I e res.2 ∧
    (∀ y ∈ x :: xs, supportVal I e y = supportVal I e res.2 → lexLe (I y) (I res.2)) := by
  classical
  simp only [dtMaxSupport, eval_dtBind, DecisionTree.eval_leaf]
  set pk := (dtBestAux (fun cur cand I ↦ decide (supportMinRel I e cand cur)) x xs).eval
    (fun q ↦ q I)
  set pm := (dtBestAux (fun cur cand I ↦ decide (supportMaxRel I e cand cur)) x xs).eval
    (fun q ↦ q I)
  have hpk_mem : pk ∈ x :: xs := eval_dtBestAux_mem _ x xs I
  have hpm_mem : pm ∈ x :: xs := eval_dtBestAux_mem _ x xs I
  have hpk_rel : ∀ y ∈ x :: xs, supportMinRel I e pk y :=
    eval_dtBestAux_le (supportMinRel I e) (supportMinRel_total I e)
      (fun _ _ _ h1 h2 ↦ supportMinRel_trans I e h1 h2) _ I
      (fun a b h ↦ by simpa using h)
      (fun a b h ↦ (supportMinRel_total I e a b).resolve_right (by simpa using h)) x xs
  have hpm_rel : ∀ y ∈ x :: xs, supportMaxRel I e pm y :=
    eval_dtBestAux_le (supportMaxRel I e) (supportMaxRel_total I e)
      (fun _ _ _ h1 h2 ↦ supportMaxRel_trans I e h1 h2) _ I
      (fun a b h ↦ by simpa using h)
      (fun a b h ↦ (supportMaxRel_total I e a b).resolve_right (by simpa using h)) x xs
  have hpk_max : ∀ y ∈ x :: xs, supportVal I e y ≤ supportVal I e pk := fun y hy ↦ by
    rcases hpk_rel y hy with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.ge
  have hpm_max : ∀ y ∈ x :: xs, supportVal I e y ≤ supportVal I e pm := fun y hy ↦ by
    rcases hpm_rel y hy with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.ge
  have heq_val : supportVal I e pk = supportVal I e pm :=
    le_antisymm (hpm_max pk hpk_mem) (hpk_max pm hpm_mem)
  refine ⟨hpk_mem, hpm_mem, hpk_max, ?_, heq_val, ?_⟩
  · intro y hy hy_eq
    rcases hpk_rel y hy with hlt | ⟨_, hle⟩
    · linarith
    · exact hle
  · intro y hy hy_eq
    rcases hpm_rel y hy with hlt | ⟨_, hle⟩
    · linarith
    · exact hle

/-- Pair consecutive elements of a list into disjoint pairs plus at most one leftover element. -/
def pairUp {α : Type*} : List α → List (α × α) × List α
  | [] => ([], [])
  | [a] => ([], [a])
  | a :: b :: rest =>
      let (ps, r) := pairUp rest
      ((a, b) :: ps, r)

private lemma pairUp_length {α : Type*} : ∀ xs : List α,
    2 * (pairUp xs).1.length + (pairUp xs).2.length = xs.length ∧ (pairUp xs).2.length ≤ 1
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: rest => by
    have ih := pairUp_length rest
    simp only [pairUp, List.length_cons]
    omega

private lemma mem_pairUp_iff {α : Type*} : ∀ (xs : List α) (x : α),
    x ∈ xs ↔ (∃ e ∈ (pairUp xs).1, x = e.1 ∨ x = e.2) ∨ x ∈ (pairUp xs).2
  | [], _ => by simp [pairUp]
  | [_], _ => by simp [pairUp]
  | a :: b :: rest, x => by
    have ih := mem_pairUp_iff rest x
    simp only [pairUp, List.mem_cons, exists_eq_or_imp, ih, or_assoc]

private lemma pairUp_nodup {α : Type*} : ∀ {xs : List α}, xs.Nodup →
    (∀ e ∈ (pairUp xs).1, e.1 ≠ e.2) ∧
    (∀ e ∈ (pairUp xs).1, e.1 ∈ xs ∧ e.2 ∈ xs) ∧
    (∀ y ∈ (pairUp xs).2, y ∈ xs)
  | [], _ => by simp [pairUp]
  | [_], _ => by simp [pairUp]
  | a :: b :: rest, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_b⟩
    rcases List.nodup_cons.mp hnd_b with ⟨hb_not, hnd_rest⟩
    rcases pairUp_nodup hnd_rest with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · intro h; dsimp only at h; exact ha_not (h ▸ List.mem_cons_self ..)
      · exact h1 e he'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..)⟩
      · rcases h2 e he' with ⟨hm1, hm2⟩
        exact ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b hm1),
          List.mem_cons_of_mem a (List.mem_cons_of_mem b hm2)⟩
    · intro y hy
      exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (h3 y hy))

/-- Orient each pair `(a, b)` lexicographically (`u ≤_lex v`) and split into vertical pairs (keeping
only the upper point `v`) and non-vertical pairs `(u, v)`, in `2 * ps.length` queries. -/
noncomputable def dtOrientSplitPairs {n : ℕ} :
    List (Fin n × Fin n) → DecisionTree (PointArray n → Bool) (List (Fin n) × List (Fin n × Fin n))
  | [] => .leaf ([], [])
  | (a, b) :: ps => by
      classical
      exact dtBind (dtQuery (lexLeQuery a b)) fun hab ↦
        let u := if hab then a else b
        let v := if hab then b else a
        dtBind (dtQuery (fun I ↦ decide (I u 0 = I v 0))) fun hEq ↦
        dtBind (dtOrientSplitPairs ps) fun (kept, nv) ↦
        if hEq then .leaf (v :: kept, nv) else .leaf (kept, (u, v) :: nv)

private lemma dtPathLen_dtOrientSplitPairs {n : ℕ} (ps : List (Fin n × Fin n)) (I : PointArray n) :
    dtPathLen (dtOrientSplitPairs ps) (fun q ↦ q I) = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    classical
    simp only [dtOrientSplitPairs, dtPathLen_dtBind, dtPathLen_dtQuery, ih, List.length_cons]
    split_ifs <;> simp only [dtPathLen_leaf] <;> omega

private lemma eval_dtOrientSplitPairs_spec {n : ℕ} (ps : List (Fin n × Fin n)) (I : PointArray n) :
    let res := (dtOrientSplitPairs ps).eval (fun q ↦ q I)
    res.1.length + res.2.length = ps.length ∧
    (∀ e ∈ res.2, I e.1 0 < I e.2 0 ∧
      ∃ p ∈ ps, (e = p ∨ e = (p.2, p.1))) ∧
    (∀ v ∈ res.1, ∃ p ∈ ps, v = p.1 ∨ v = p.2) ∧
    (∀ p ∈ ps, I p.1 ≠ I p.2 →
      ((I p.1 0 = I p.2 0 ∧
        ((I p.1 1 < I p.2 1 ∧ p.2 ∈ res.1) ∨ (I p.2 1 < I p.1 1 ∧ p.1 ∈ res.1))) ∨
       (I p.1 0 ≠ I p.2 0 ∧ ((p.1, p.2) ∈ res.2 ∨ (p.2, p.1) ∈ res.2)))) := by
  induction ps with
  | nil => simp [dtOrientSplitPairs]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    classical
    simp only [dtOrientSplitPairs, eval_dtBind, eval_dtQuery]
    rcases ih with ⟨hlen, hnv, hkept, hmem⟩
    set res' := (dtOrientSplitPairs ps).eval (fun q ↦ q I)
    set hab := lexLeQuery a b I
    set u := if hab then a else b
    set v := if hab then b else a
    have huv_le : lexLe (I u) (I v) := by
      cases h : hab
      · simp only [u, v, h, Bool.false_eq_true, ↓reduceIte]
        have hnot : ¬ lexLe (I a) (I b) := lexLeQuery_eq_false.mp h
        exact (lexLe_total (I b) (I a)).resolve_right hnot
      · simp only [u, v, h, ↓reduceIte]
        exact lexLeQuery_eq_true.mp h
    have huv_pair : (u, v) = (a, b) ∨ (u, v) = (b, a) := by
      cases h : hab <;> simp [u, v, h]
    by_cases hEq : I u 0 = I v 0
    · simp only [hEq, decide_true, ↓reduceIte, DecisionTree.eval_leaf]
      refine ⟨by simp only [List.length_cons]; omega, fun e he ↦ ?_, fun w hw ↦ ?_,
        fun q hq hqne ↦ ?_⟩
      · rcases hnv e he with ⟨hlt, q, hq, hqeq⟩
        exact ⟨hlt, q, List.mem_cons_of_mem _ hq, hqeq⟩
      · rcases List.mem_cons.mp hw with rfl | hw'
        · refine ⟨(a, b), List.mem_cons_self .., ?_⟩
          rcases huv_pair with h1 | h2
          · exact Or.inr (congrArg Prod.snd h1)
          · exact Or.inl (congrArg Prod.snd h2)
        · rcases hkept w hw' with ⟨q, hq, hqeq⟩
          exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · have hxab : I a 0 = I b 0 := by
            rcases huv_pair with h1 | h2
            · rcases Prod.mk.inj h1 with ⟨hu, hv⟩; rw [← hu, ← hv]; exact hEq
            · rcases Prod.mk.inj h2 with ⟨hu, hv⟩; rw [← hu, ← hv]; exact hEq.symm
          refine Or.inl ⟨hxab, ?_⟩
          have hyuv : I u 1 < I v 1 := by
            rcases huv_le with hlt | ⟨_, hylt⟩
            · linarith
            · exact lt_of_le_of_ne hylt fun heqy ↦ by
                have heqp : I u = I v := by
                  ext k; fin_cases k <;> assumption
                rcases huv_pair with h1 | h2
                · rcases Prod.mk.inj h1 with ⟨hu, hv⟩; rw [hu, hv] at heqp; exact hqne heqp
                · rcases Prod.mk.inj h2 with ⟨hu, hv⟩; rw [hu, hv] at heqp; exact hqne heqp.symm
          rcases huv_pair with h1 | h2
          · rcases Prod.mk.inj h1 with ⟨hu, hv⟩
            rw [hu, hv] at hyuv
            exact Or.inl ⟨hyuv, hv ▸ List.mem_cons_self ..⟩
          · rcases Prod.mk.inj h2 with ⟨hu, hv⟩
            rw [hu, hv] at hyuv
            exact Or.inr ⟨hyuv, hv ▸ List.mem_cons_self ..⟩
        · rcases hmem q hq' hqne with ⟨hx, hv⟩ | ⟨hx, hnvq⟩
          · refine Or.inl ⟨hx, ?_⟩
            rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2⟩
            · exact Or.inr ⟨h1, List.mem_cons_of_mem _ h2⟩
          · exact Or.inr ⟨hx, hnvq⟩
    · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_leaf]
      have hxlt : I u 0 < I v 0 := by
        rcases huv_le with hlt | ⟨heq, _⟩
        · exact hlt
        · exact absurd heq hEq
      refine ⟨by simp only [List.length_cons]; omega, fun e he ↦ ?_, fun w hw ↦ ?_,
        fun q hq hqne ↦ ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨hxlt, (a, b), List.mem_cons_self .., huv_pair⟩
        · rcases hnv e he' with ⟨hlt, q, hq, hqeq⟩
          exact ⟨hlt, q, List.mem_cons_of_mem _ hq, hqeq⟩
      · rcases hkept w hw with ⟨q, hq, hqeq⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · have hxab : I a 0 ≠ I b 0 := by
            rcases huv_pair with h1 | h2
            · rcases Prod.mk.inj h1 with ⟨hu, hv⟩; rw [← hu, ← hv]; exact hEq
            · rcases Prod.mk.inj h2 with ⟨hu, hv⟩; rw [← hu, ← hv]; exact Ne.symm hEq
          refine Or.inr ⟨hxab, ?_⟩
          rcases huv_pair with h1 | h2
          · exact Or.inl (h1 ▸ List.mem_cons_self ..)
          · exact Or.inr (h2 ▸ List.mem_cons_self ..)
        · rcases hmem q hq' hqne with h1 | ⟨hx, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨hx, h2.elim (fun h ↦ Or.inl (List.mem_cons_of_mem _ h))
              (fun h ↦ Or.inr (List.mem_cons_of_mem _ h))⟩

/-- Prune non-vertical pairs in Case B (`slope ≥ K` keeps only `v`, else keeps both `u, v`) or
Case C (`slope ≤ K` keeps only `u`, else keeps both `u, v`), in `nv.length` queries. -/
noncomputable def dtPrunePairs {n : ℕ} (dropLeft : Bool) (med : Fin n × Fin n) :
    List (Fin n × Fin n) → DecisionTree (PointArray n → Bool) (List (Fin n))
  | [] => .leaf []
  | (u, v) :: ps =>
      let q := if dropLeft then slopeLeQuery med (u, v) else slopeLeQuery (u, v) med
      dtBind (dtQuery q) fun drop ↦
      dtBind (dtPrunePairs dropLeft med ps) fun rest ↦
      if drop then .leaf ((if dropLeft then v else u) :: rest) else .leaf (u :: v :: rest)

private lemma dtPathLen_dtPrunePairs {n : ℕ} (dropLeft : Bool) (med : Fin n × Fin n)
    (ps : List (Fin n × Fin n)) (I : PointArray n) :
    dtPathLen (dtPrunePairs dropLeft med ps) (fun q ↦ q I) = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨u, v⟩
    simp only [dtPrunePairs, dtPathLen_dtBind, dtPathLen_dtQuery, ih, List.length_cons]
    split_ifs <;> simp only [dtPathLen_leaf] <;> omega

private lemma eval_dtPrunePairs_spec {n : ℕ} (dropLeft : Bool) (med : Fin n × Fin n)
    (ps : List (Fin n × Fin n)) (I : PointArray n) :
    let out := (dtPrunePairs dropLeft med ps).eval (fun q ↦ q I)
    let dropped :=
      ps.countP (fun p ↦ if dropLeft then slopeLeQuery med p I else slopeLeQuery p med I)
    out.length + dropped = 2 * ps.length ∧
    (∀ w ∈ out, ∃ p ∈ ps, w = p.1 ∨ w = p.2) ∧
    (∀ p ∈ ps,
      (if dropLeft then
        p.2 ∈ out ∧ (¬ pairSlope I med ≤ pairSlope I p → p.1 ∈ out)
      else
        p.1 ∈ out ∧ (¬ pairSlope I p ≤ pairSlope I med → p.2 ∈ out))) := by
  induction ps with
  | nil => simp [dtPrunePairs]
  | cons p ps ih =>
    rcases p with ⟨u, v⟩
    rcases ih with ⟨hlen, hsub, hkeep⟩
    simp only [dtPrunePairs, eval_dtBind, eval_dtQuery, List.countP_cons, List.length_cons]
    cases dropLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hlen hkeep ⊢
      by_cases hdrop : slopeLeQuery (u, v) med I = true
      · simp only [hdrop, ↓reduceIte, DecisionTree.eval_leaf, List.length_cons]
        refine ⟨by omega, fun w hw ↦ ?_, fun q hq ↦ ?_⟩
        · rcases List.mem_cons.mp hw with hw1 | hw'
          · exact ⟨(u, v), List.mem_cons_self .., Or.inl hw1⟩
          · rcases hsub w hw' with ⟨q, hq, hqeq⟩
            exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · refine ⟨List.mem_cons_self .., fun hnot ↦ ?_⟩
            classical
            exact absurd (by simpa [slopeLeQuery] using hdrop) hnot
          · have hk := hkeep q hq'
            exact ⟨List.mem_cons_of_mem _ hk.1, fun h ↦ List.mem_cons_of_mem _ (hk.2 h)⟩
      · have hdropF : slopeLeQuery (u, v) med I = false := Bool.eq_false_iff.mpr hdrop
        simp only [hdropF, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_leaf, List.length_cons]
        refine ⟨by omega, fun w hw ↦ ?_, fun q hq ↦ ?_⟩
        · rcases List.mem_cons.mp hw with hw1 | hw1'
          · exact ⟨(u, v), List.mem_cons_self .., Or.inl hw1⟩
          · rcases List.mem_cons.mp hw1' with hw2 | hw2'
            · exact ⟨(u, v), List.mem_cons_self .., Or.inr hw2⟩
            · rcases hsub w hw2' with ⟨q, hq, hqeq⟩
              exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨List.mem_cons_self .., fun _ ↦ List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
          · have hk := hkeep q hq'
            exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk.1),
              fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hk.2 h))⟩
    · simp only [↓reduceIte] at hlen hkeep ⊢
      by_cases hdrop : slopeLeQuery med (u, v) I = true
      · simp only [hdrop, ↓reduceIte, DecisionTree.eval_leaf, List.length_cons]
        refine ⟨by omega, fun w hw ↦ ?_, fun q hq ↦ ?_⟩
        · rcases List.mem_cons.mp hw with hw1 | hw'
          · exact ⟨(u, v), List.mem_cons_self .., Or.inr hw1⟩
          · rcases hsub w hw' with ⟨q, hq, hqeq⟩
            exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · refine ⟨List.mem_cons_self .., fun hnot ↦ ?_⟩
            classical
            exact absurd (by simpa [slopeLeQuery] using hdrop) hnot
          · have hk := hkeep q hq'
            exact ⟨List.mem_cons_of_mem _ hk.1, fun h ↦ List.mem_cons_of_mem _ (hk.2 h)⟩
      · have hdropF : slopeLeQuery med (u, v) I = false := Bool.eq_false_iff.mpr hdrop
        simp only [hdropF, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_leaf, List.length_cons]
        refine ⟨by omega, fun w hw ↦ ?_, fun q hq ↦ ?_⟩
        · rcases List.mem_cons.mp hw with hw1 | hw1'
          · exact ⟨(u, v), List.mem_cons_self .., Or.inl hw1⟩
          · rcases List.mem_cons.mp hw1' with hw2 | hw2'
            · exact ⟨(u, v), List.mem_cons_self .., Or.inr hw2⟩
            · rcases hsub w hw2' with ⟨q, hq, hqeq⟩
              exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), fun _ ↦ List.mem_cons_self ..⟩
          · have hk := hkeep q hq'
            exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk.1),
              fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hk.2 h))⟩

/-! ### Linear-Time Kirkpatrick–Seidel Upper Bridge Decision Tree -/

/-- One-step recursive Kirkpatrick–Seidel bridge finder on candidate list `cand` across the
lexicographic split defined by `piv`. Guarded by `4 * cand'.length ≤ 3 * cand.length + 2` for
unconditional termination and linear query complexity on all inputs. -/
noncomputable def upperBridgeTree {n : ℕ} (piv : Fin n) (cand : List (Fin n)) :
    DecisionTree (PointArray n → Bool) (Fin n × Fin n) :=
  match cand with
  | [] => .leaf (piv, piv)
  | [a] => .leaf (a, a)
  | [a, b] =>
      dtBind (dtQuery (lexLeQuery a b)) fun hab ↦
      .leaf (if hab then (a, b) else (b, a))
  | a :: b :: c :: rest =>
      let full := a :: b :: c :: rest
      let (pairs, rem) := pairUp full
      dtBind (dtOrientSplitPairs pairs) fun (kept, nv) ↦
      match nv with
      | [] =>
          let next := kept ++ rem
          if _hdec : next.length < full.length ∧ 4 * next.length ≤ 3 * full.length + 2 then
            upperBridgeTree piv next
          else
            .leaf (piv, piv)
      | _ :: _ =>
          dtBind (dtSelectSlope (nv.length / 2) nv) fun medOpt ↦
          match medOpt with
          | none => .leaf (piv, piv)
          | some med =>
              dtBind (dtMaxSupport med a (b :: c :: rest)) fun (pk, pm) ↦
              dtBind (dtQuery (lexLeQuery pk piv)) fun pkL ↦
              dtBind (dtQuery (lexLeQuery pm piv)) fun pmL ↦
              if pkL && !pmL then
                .leaf (pk, pm)
              else
                dtBind (dtPrunePairs pmL med nv) fun fromNv ↦
                let next := kept ++ rem ++ fromNv
                if _hdec : next.length < full.length ∧ 4 * next.length ≤ 3 * full.length + 2 then
                  upperBridgeTree piv next
                else
                  .leaf (piv, piv)
termination_by cand.length
decreasing_by
  all_goals exact _hdec.1

/-- Linear query bound for `upperBridgeTree`: at most `140 * cand.length` binary tests on EVERY
input array `I : PointArray n`. -/
theorem upperBridgeTree_pathLength_le {n : ℕ} (piv : Fin n) (cand : List (Fin n))
    (I : PointArray n) :
    dtPathLen (upperBridgeTree piv cand) (fun q ↦ q I) ≤ 140 * cand.length := by
  generalize hm : cand.length = m
  induction m using Nat.strongRecOn generalizing cand with
  | ind m ih =>
    match cand with
    | [] => simp [upperBridgeTree, dtPathLen_leaf]
    | [a] => simp [upperBridgeTree, dtPathLen_leaf]
    | [a, b] =>
      simp only [upperBridgeTree, dtPathLen_dtBind, dtPathLen_dtQuery, dtPathLen_leaf,
        List.length_cons, List.length_nil] at hm ⊢
      omega
    | a :: b :: c :: rest =>
      have hm3 : 3 ≤ m := by simp only [List.length_cons] at hm; omega
      have hpair := pairUp_length (a :: b :: c :: rest)
      have hp_le : 2 * (pairUp (a :: b :: c :: rest)).1.length ≤ m := by omega
      unfold upperBridgeTree
      dsimp only
      rw [dtPathLen_dtBind, dtPathLen_dtOrientSplitPairs]
      have hor_spec := eval_dtOrientSplitPairs_spec (pairUp (a :: b :: c :: rest)).1 I
      set res := (dtOrientSplitPairs (pairUp (a :: b :: c :: rest)).1).eval (fun q ↦ q I)
      rcases hres : res with ⟨kept, nv⟩
      rw [hres] at hor_spec
      cases hnv : nv with
      | nil =>
        dsimp only
        split_ifs with hdec
        · have hrec := ih (kept ++ (pairUp (a :: b :: c :: rest)).2).length (by omega)
            (kept ++ (pairUp (a :: b :: c :: rest)).2) rfl
          have h65 : 6 * (kept ++ (pairUp (a :: b :: c :: rest)).2).length ≤ 5 * m := by omega
          omega
        · simp only [dtPathLen_leaf]; omega
      | cons p0 ps0 =>
        dsimp only
        rw [dtPathLen_dtBind]
        have hsel := dtSelectSlope_pathLength_le ((p0 :: ps0).length / 2) (p0 :: ps0) I
        have hnv_len : (p0 :: ps0).length ≤ (pairUp (a :: b :: c :: rest)).1.length := by
          have h1 := hor_spec.1
          dsimp only at h1
          rw [hnv] at h1
          omega
        have hbc_len : (b :: c :: rest).length + 1 = m := by
          simpa only [List.length_cons] using hm
        cases hmed : (dtSelectSlope ((p0 :: ps0).length / 2) (p0 :: ps0)).eval (fun q ↦ q I) with
        | none =>
          simp only [dtPathLen_leaf]
          omega
        | some med =>
          dsimp only
          rw [dtPathLen_dtBind, dtPathLen_dtMaxSupport, dtPathLen_dtBind, dtPathLen_dtQuery,
            dtPathLen_dtBind, dtPathLen_dtQuery, eval_dtQuery, eval_dtQuery]
          split_ifs with hdone
          · simp only [dtPathLen_leaf]
            omega
          · rw [dtPathLen_dtBind, dtPathLen_dtPrunePairs]
            set fromNv := (dtPrunePairs
              (lexLeQuery ((dtMaxSupport med a (b :: c :: rest)).eval (fun q ↦ q I)).2 piv I)
              med (p0 :: ps0)).eval (fun q ↦ q I)
            split_ifs with hdec
            · have hrec := ih (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length
                (by omega) (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv) rfl
              have h65 :
                  6 * (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length ≤ 5 * m := by
                omega
              omega
            · simp only [dtPathLen_leaf]
              omega

/-! ### Geometric Correctness Lemmas for `upperBridgeTree` -/

/-- Any upper bridge across `(L, R)` of a general-position set `S` with `2 ≤ L.card` is strictly
non-vertical (`p_i 0 < p_j 0`). -/
private lemma upperBridge_x_lt {S L R : Finset Point2D} {p_i p_j : Point2D}
    (hgen : InGeneralPosition S) (hsplit : IsLexSplit S L R) (hL2 : 2 ≤ L.card)
    (hb : IsUpperBridge S L R p_i p_j) : p_i 0 < p_j 0 := by
  rcases isUpperBridge_iff.mp hb with ⟨hiL, hjR, he⟩
  have hlt : lexLt p_i p_j := he.lex_lt
  rcases hlt with hx | ⟨hx, hy⟩
  · exact hx
  · exfalso
    obtain ⟨w, hwL, hwi⟩ := Finset.exists_mem_ne (by omega : 1 < L.card) p_i
    have hwS : w ∈ S := hsplit.left_subset hwL
    have hw_ge : p_i 0 ≤ w 0 := by
      have hor := he.orient_le hwS
      simp only [orient_eq_det, hx, sub_self, zero_mul, zero_sub] at hor
      nlinarith
    have hw_lt : lexLt w p_j := hsplit.all_lt w hwL p_j hjR
    have hw_le : w 0 ≤ p_j 0 := by rcases hw_lt with h | ⟨h, _⟩ <;> linarith
    have hw0 : w 0 = p_i 0 := le_antisymm (by linarith) hw_ge
    have hor0 : orient w p_i p_j = 0 := by simp [orient_eq_det, hx, hw0]
    exact hgen.orient_ne_zero hwS he.left_mem he.right_mem hwi
      (lexLt_iff_lexLe_and_ne.mp hw_lt).2 (lexLt_iff_lexLe_and_ne.mp he.lex_lt).2 hor0

/-- When `p_i 0 < p_j 0`, the lower endpoint `u` of any vertical pair `u 0 = v 0, u 1 < v 1` in `S`
cannot be either endpoint of the upper-hull edge `(p_i, p_j)`. -/
private lemma vertical_bottom_ne_bridge {S : Finset Point2D} {p_i p_j u v : Point2D}
    (he : IsUpperHullEdge S p_i p_j) (hxlt : p_i 0 < p_j 0)
    (hvS : v ∈ S) (hux : u 0 = v 0) (huy : u 1 < v 1) : u ≠ p_i ∧ u ≠ p_j := by
  have hor_v : orient p_i p_j v ≤ 0 := he.orient_le hvS
  constructor
  · rintro rfl
    have : orient u p_j v = (p_j 0 - u 0) * (v 1 - u 1) := by
      simp only [orient_eq_det, ← hux]; ring
    rw [this] at hor_v
    have hpos := mul_pos (sub_pos.mpr hxlt) (sub_pos.mpr huy)
    linarith
  · rintro rfl
    have : orient p_i u v = (u 0 - p_i 0) * (v 1 - u 1) := by
      simp only [orient_eq_det, ← hux]; ring
    rw [this] at hor_v
    have hpos := mul_pos (sub_pos.mpr hxlt) (sub_pos.mpr huy)
    linarith

/-- Case A uniqueness: if `pk ∈ L ∩ cand` and `pm ∈ R ∩ cand` both maximize `supportVal I med`
(for a non-vertical pair `med`) over `cand` containing `p_i, p_j`, then `I pk = p_i` and
`I pm = p_j`. -/
private lemma bridge_caseA_eq {n : ℕ} {S L R : Finset Point2D} {p_i p_j : Point2D}
    (hgen : InGeneralPosition S) (hsplit : IsLexSplit S L R)
    (hb : IsUpperBridge S L R p_i p_j) (hxlt : p_i 0 < p_j 0)
    {I : PointArray n} {med : Fin n × Fin n} (hmed : I med.1 0 < I med.2 0)
    {pk pm : Fin n} (hpkL : I pk ∈ L) (hpmR : I pm ∈ R)
    (hval_eq : supportVal I med pk = supportVal I med pm)
    {i_p i_q : Fin n} (hip : I i_p = p_i) (hiq : I i_q = p_j)
    (hmi : supportVal I med i_p ≤ supportVal I med pk)
    (hmj : supportVal I med i_q ≤ supportVal I med pk) :
    I pk = p_i ∧ I pm = p_j := by
  rcases isUpperBridge_iff.mp hb with ⟨hiL, hjR, he⟩
  have hdx : 0 < I med.2 0 - I med.1 0 := sub_pos.mpr hmed
  have hpkS : I pk ∈ S := hsplit.left_subset hpkL
  have hpmS : I pm ∈ S := hsplit.right_subset hpmR
  have hpk_lt_pm : lexLt (I pk) (I pm) := hsplit.all_lt _ hpkL _ hpmR
  have hpk_x_lt : I pk 0 < I pm 0 := by
    rcases hpk_lt_pm with h | ⟨hx, hy⟩
    · exact h
    · exfalso
      simp only [supportVal, hx] at hval_eq
      have : (I med.2 0 - I med.1 0) * (I pm 1 - I pk 1) = 0 := by linarith
      have hpos := mul_pos hdx (sub_pos.mpr hy)
      linarith
  -- Every w with supportVal ≤ supportVal pk = supportVal pm satisfies orient (I pk) (I pm) w ≤ 0.
  have hor_km_of_le : ∀ w : Fin n, supportVal I med w ≤ supportVal I med pk →
      orient (I pk) (I pm) (I w) ≤ 0 := by
    intro w hw
    have hid : (I med.2 0 - I med.1 0) * orient (I pk) (I pm) (I w) =
        (I pm 0 - I pk 0) * (supportVal I med w - supportVal I med pk) +
        (I w 0 - I pk 0) * (supportVal I med pk - supportVal I med pm) := by
      simp only [orient_eq_det, supportVal]; ring
    rw [hval_eq, sub_self, mul_zero, add_zero] at hid
    have hrhs : (I pm 0 - I pk 0) * (supportVal I med w - supportVal I med pm) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hpk_x_lt).le (by linarith)
    exact nonpos_of_mul_nonpos_right (hid.symm ▸ hrhs) hdx
  have h1 : orient (I pk) (I pm) p_i ≤ 0 := hip ▸ hor_km_of_le i_p hmi
  have h2 : orient (I pk) (I pm) p_j ≤ 0 := hiq ▸ hor_km_of_le i_q hmj
  have h3 : orient p_i p_j (I pk) ≤ 0 := he.orient_le hpkS
  have h4 : orient p_i p_j (I pm) ≤ 0 := he.orient_le hpmS
  -- Show orient p_i p_j (I pk) = 0 ∧ orient p_i p_j (I pm) = 0 via the split x-coordinate!
  -- Specifically, pick x_mid := max (p_i 0) (I pk 0); notice x_mid ≤ min (p_j 0) (I pm 0)!
  have hx_pi_pm : p_i 0 ≤ I pm 0 := by
    rcases hsplit.all_lt p_i hiL (I pm) hpmR with h | ⟨h, _⟩ <;> linarith
  have hx_pk_pj : I pk 0 ≤ p_j 0 := by
    rcases hsplit.all_lt (I pk) hpkL p_j hjR with h | ⟨h, _⟩ <;> linarith
  -- Compare line y_{pk, pm}(x) vs y_{p_i, p_j}(x) via affine function g(x):
  let dkm : ℝ := I pm 0 - I pk 0
  let dij : ℝ := p_j 0 - p_i 0
  have hdkm : 0 < dkm := sub_pos.mpr hpk_x_lt
  have hdij : 0 < dij := sub_pos.mpr hxlt
  let g : ℝ → ℝ := fun x ↦
    dij * (dkm * I pk 1 + (I pm 1 - I pk 1) * (x - I pk 0)) -
    dkm * (dij * p_i 1 + (p_j 1 - p_i 1) * (x - p_i 0))
  have hg_pk : g (I pk 0) = dkm * orient p_i p_j (I pk) := by
    simp only [g, dkm, dij, orient_eq_det]; ring
  have hg_pm : g (I pm 0) = dkm * orient p_i p_j (I pm) := by
    simp only [g, dkm, dij, orient_eq_det]; ring
  have hg_pi : g (p_i 0) = -dij * orient (I pk) (I pm) p_i := by
    simp only [g, dkm, dij, orient_eq_det]; ring
  have hg_pj : g (p_j 0) = -dij * orient (I pk) (I pm) p_j := by
    simp only [g, dkm, dij, orient_eq_det]; ring
  have hgp_pk : g (I pk 0) ≤ 0 := by rw [hg_pk]; exact mul_nonpos_of_nonneg_of_nonpos hdkm.le h3
  have hgp_pm : g (I pm 0) ≤ 0 := by rw [hg_pm]; exact mul_nonpos_of_nonneg_of_nonpos hdkm.le h4
  have hgp_pi : 0 ≤ g (p_i 0) := by rw [hg_pi]; nlinarith
  have hgp_pj : 0 ≤ g (p_j 0) := by rw [hg_pj]; nlinarith
  -- g is affine: g x = A * x + B!
  let A : ℝ := dij * (I pm 1 - I pk 1) - dkm * (p_j 1 - p_i 1)
  have hg_diff : ∀ x y : ℝ, g x - g y = A * (x - y) := fun x y ↦ by
    simp only [g, A]; ring
  -- Evaluate g at xL = max (p_i 0) (I pk 0) and xR = min (p_j 0) (I pm 0)!
  -- Actually even simpler: compare signs of A directly!
  have hg_zero_all : g (I pk 0) = 0 ∧ g (I pm 0) = 0 := by
    -- Show g (max (p_i 0) (I pk 0)) = 0 and g (min (p_j 0) (I pm 0)) = 0, with max < min!
    let xL := max (p_i 0) (I pk 0)
    let xR := min (p_j 0) (I pm 0)
    have hxLR : xL < xR := by
      simp only [xL, xR, max_lt_iff, lt_min_iff]
      refine ⟨⟨hxlt, ?_⟩, ⟨?_, hpk_x_lt⟩⟩
      · rcases eq_or_lt_of_le hx_pk_pj with heq | hlt
        · have hpk_pj_lt := hsplit.all_lt (I pk) hpkL p_j hjR
          have hy : I pk 1 < p_j 1 := by
            rcases hpk_pj_lt with h | ⟨_, h⟩
            · linarith
            · exact h
          have hneg : g (I pk 0) < 0 := by
            have hgf : g (I pk 0) = -dkm * dij * (p_j 1 - I pk 1) := by
              simp only [g, dkm, dij, ← heq]; ring
            rw [hgf]
            have hpos := mul_pos (mul_pos hdkm hdij) (sub_pos.mpr hy)
            linarith only [hpos]
          rw [heq] at hneg
          linarith only [hneg, hgp_pj]
        · exact hlt
      · rcases eq_or_lt_of_le hx_pi_pm with heq | hlt
        · have hpi_pm_lt := hsplit.all_lt p_i hiL (I pm) hpmR
          have hy : p_i 1 < I pm 1 := by
            rcases hpi_pm_lt with h | ⟨_, h⟩
            · linarith
            · exact h
          have hpos : 0 < g (I pm 0) := by
            have hgf : g (I pm 0) = dkm * dij * (I pm 1 - p_i 1) := by
              simp only [g, dkm, dij, heq]; ring
            rw [hgf]; exact mul_pos (mul_pos hdkm hdij) (sub_pos.mpr hy)
          linarith only [hpos, hgp_pm]
        · exact hlt
    have hg_le_on : ∀ x, I pk 0 ≤ x → x ≤ I pm 0 → g x ≤ 0 := fun x h1' h2' ↦ by
      have hid' : dkm * g x = (I pm 0 - x) * g (I pk 0) + (x - I pk 0) * g (I pm 0) := by
        simp only [g, dkm]; ring
      have t1 : (I pm 0 - x) * g (I pk 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h2') hgp_pk
      have t2 : (x - I pk 0) * g (I pm 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1') hgp_pm
      have hmul : dkm * g x ≤ 0 := by linarith only [hid', t1, t2]
      exact nonpos_of_mul_nonpos_right hmul hdkm
    have hg_ge_on : ∀ x, p_i 0 ≤ x → x ≤ p_j 0 → 0 ≤ g x := fun x h1' h2' ↦ by
      have hid' : dij * g x = (p_j 0 - x) * g (p_i 0) + (x - p_i 0) * g (p_j 0) := by
        simp only [g, dij]; ring
      have t1 : 0 ≤ (p_j 0 - x) * g (p_i 0) := mul_nonneg (sub_nonneg.mpr h2') hgp_pi
      have t2 : 0 ≤ (x - p_i 0) * g (p_j 0) := mul_nonneg (sub_nonneg.mpr h1') hgp_pj
      have hmul : 0 ≤ dij * g x := by linarith only [hid', t1, t2]
      exact nonneg_of_mul_nonneg_right hmul hdij
    have hg_xL : g xL = 0 :=
      le_antisymm (hg_le_on xL (le_max_right ..) (hxLR.le.trans (min_le_right ..)))
        (hg_ge_on xL (le_max_left ..) (hxLR.le.trans (min_le_left ..)))
    have hg_xR : g xR = 0 :=
      le_antisymm (hg_le_on xR ((le_max_right ..).trans hxLR.le) (min_le_right ..))
        (hg_ge_on xR ((le_max_left ..).trans hxLR.le) (min_le_left ..))
    have hA0 : A = 0 := by
      have := hg_diff xR xL
      rw [hg_xR, hg_xL, sub_self] at this
      exact (mul_eq_zero.mp this.symm).resolve_right (sub_pos.mpr hxLR).ne'
    constructor
    · have := hg_diff (I pk 0) xL; rw [hA0, zero_mul, hg_xL, sub_zero] at this; exact this
    · have := hg_diff (I pm 0) xL; rw [hA0, zero_mul, hg_xL, sub_zero] at this; exact this
  have hor_pk0 : orient p_i p_j (I pk) = 0 :=
    (mul_eq_zero.mp (hg_pk ▸ hg_zero_all.1)).resolve_left hdkm.ne'
  have hor_pm0 : orient p_i p_j (I pm) = 0 :=
    (mul_eq_zero.mp (hg_pm ▸ hg_zero_all.2)).resolve_left hdkm.ne'
  have hpij_ne : p_i ≠ p_j := (lexLt_iff_lexLe_and_ne.mp he.lex_lt).2
  have hpk_eq : I pk = p_i := by
    by_contra hne1
    have hne2 : I pk ≠ p_j := (lexLt_iff_lexLe_and_ne.mp (hsplit.all_lt _ hpkL _ hjR)).2
    exact hgen.orient_ne_zero he.left_mem he.right_mem hpkS hpij_ne (Ne.symm hne1) (Ne.symm hne2)
      hor_pk0
  have hpm_eq : I pm = p_j := by
    by_contra hne2
    have hne1 : I pm ≠ p_i := (lexLt_iff_lexLe_and_ne.mp (hsplit.all_lt _ hiL _ hpmR)).2.symm
    exact hgen.orient_ne_zero he.left_mem he.right_mem hpmS hpij_ne (Ne.symm hne1) (Ne.symm hne2)
      hor_pm0
  exact ⟨hpk_eq, hpm_eq⟩

/-- Case B slope exclusion: if every maximizer of `supportVal I med` on `cand` lies in `L` (so
`I pm ∈ L`), then any non-vertical pair `(u, v)` with `pairSlope I med ≤ pairSlope I (u, v)`
cannot have `I u = p_i` or `I u = p_j`. -/
private lemma bridge_caseB_prune {n : ℕ} {S L R : Finset Point2D} {p_i p_j : Point2D}
    (hsplit : IsLexSplit S L R) (hb : IsUpperBridge S L R p_i p_j) (hxlt : p_i 0 < p_j 0)
    {I : PointArray n} {med : Fin n × Fin n} (hmed : I med.1 0 < I med.2 0)
    {pm : Fin n} (hpmL : I pm ∈ L)
    {i_p i_q : Fin n} (hip : I i_p = p_i) (hiq : I i_q = p_j)
    (hstrict_j : supportVal I med i_q < supportVal I med pm)
    {u v : Fin n} (huv : I u 0 < I v 0) (hvS : I v ∈ S)
    (hslope : pairSlope I med ≤ pairSlope I (u, v)) :
    I u ≠ p_i ∧ I u ≠ p_j := by
  rcases isUpperBridge_iff.mp hb with ⟨hiL, hjR, he⟩
  have hdx : 0 < I med.2 0 - I med.1 0 := sub_pos.mpr hmed
  have hpmS : I pm ∈ S := hsplit.left_subset hpmL
  have hpm_le_j : I pm 0 ≤ p_j 0 := by
    rcases hsplit.all_lt (I pm) hpmL p_j hjR with h | ⟨h, _⟩ <;> linarith
  -- First show pairSlope I (i_p, i_q) < pairSlope I med!
  have hbridge_lt : supportVal I med i_q < supportVal I med i_p := by
    by_contra hge
    have hid : (p_j 0 - p_i 0) * (supportVal I med pm - supportVal I med i_q) =
        (I med.2 0 - I med.1 0) * orient p_i p_j (I pm) +
        (p_j 0 - I pm 0) * (supportVal I med i_p - supportVal I med i_q) := by
      simp only [orient_eq_det, supportVal, ← hip, ← hiq]; ring
    have t1 : (I med.2 0 - I med.1 0) * orient p_i p_j (I pm) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdx.le (he.orient_le hpmS)
    have t2 : (p_j 0 - I pm 0) * (supportVal I med i_p - supportVal I med i_q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpm_le_j) (by linarith)
    have hpos : 0 < (p_j 0 - p_i 0) * (supportVal I med pm - supportVal I med i_q) :=
      mul_pos (sub_pos.mpr hxlt) (sub_pos.mpr hstrict_j)
    linarith
  -- Translate to slope inequality: (p_j 1 - p_i 1)/(p_j 0 - p_i 0) < pairSlope I med ≤ pairSlope I
  -- (u, v)!
  have hslope_lt : (p_j 1 - p_i 1) / (p_j 0 - p_i 0) < pairSlope I (u, v) := by
    have h1 : (p_j 1 - p_i 1) / (p_j 0 - p_i 0) < pairSlope I med := by
      unfold pairSlope
      rw [div_lt_div_iff₀ (sub_pos.mpr hxlt) hdx]
      simp only [supportVal, hip, hiq] at hbridge_lt
      linarith
    exact h1.trans_le hslope
  have hcross : (p_j 1 - p_i 1) * (I v 0 - I u 0) < (I v 1 - I u 1) * (p_j 0 - p_i 0) := by
    unfold pairSlope at hslope_lt
    rwa [div_lt_div_iff₀ (sub_pos.mpr hxlt) (sub_pos.mpr huv)] at hslope_lt
  have hor_v : orient p_i p_j (I v) ≤ 0 := he.orient_le hvS
  constructor
  · intro hu
    have : orient p_i p_j (I v) =
        (p_j 0 - p_i 0) * (I v 1 - I u 1) - (p_j 1 - p_i 1) * (I v 0 - I u 0) := by
      simp only [orient_eq_det, hu]
    linarith
  · intro hu
    have : orient p_i p_j (I v) =
        (p_j 0 - p_i 0) * (I v 1 - I u 1) - (p_j 1 - p_i 1) * (I v 0 - I u 0) := by
      simp only [orient_eq_det, hu]; ring
    linarith

/-- Case C slope exclusion (mirror of Case B): if every maximizer of `supportVal I med` on `cand`
lies in `R` (so `I pk ∈ R`), then any non-vertical pair `(u, v)` with
`pairSlope I (u, v) ≤ pairSlope I med` cannot have `I v = p_i` or `I v = p_j`. -/
private lemma bridge_caseC_prune {n : ℕ} {S L R : Finset Point2D} {p_i p_j : Point2D}
    (hsplit : IsLexSplit S L R) (hb : IsUpperBridge S L R p_i p_j) (hxlt : p_i 0 < p_j 0)
    {I : PointArray n} {med : Fin n × Fin n} (hmed : I med.1 0 < I med.2 0)
    {pk : Fin n} (hpkR : I pk ∈ R)
    {i_p i_q : Fin n} (hip : I i_p = p_i) (hiq : I i_q = p_j)
    (hstrict_i : supportVal I med i_p < supportVal I med pk)
    {u v : Fin n} (huv : I u 0 < I v 0) (huS : I u ∈ S)
    (hslope : pairSlope I (u, v) ≤ pairSlope I med) :
    I v ≠ p_i ∧ I v ≠ p_j := by
  rcases isUpperBridge_iff.mp hb with ⟨hiL, hjR, he⟩
  have hdx : 0 < I med.2 0 - I med.1 0 := sub_pos.mpr hmed
  have hpkS : I pk ∈ S := hsplit.right_subset hpkR
  have hi_le_pk : p_i 0 ≤ I pk 0 := by
    rcases hsplit.all_lt p_i hiL (I pk) hpkR with h | ⟨h, _⟩ <;> linarith
  have hbridge_gt : supportVal I med i_p < supportVal I med i_q := by
    by_contra hle
    have hid : (p_j 0 - p_i 0) * (supportVal I med pk - supportVal I med i_p) =
        (I med.2 0 - I med.1 0) * orient p_i p_j (I pk) +
        (I pk 0 - p_i 0) * (supportVal I med i_q - supportVal I med i_p) := by
      simp only [orient_eq_det, supportVal, ← hip, ← hiq]; ring
    have t1 : (I med.2 0 - I med.1 0) * orient p_i p_j (I pk) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdx.le (he.orient_le hpkS)
    have t2 : (I pk 0 - p_i 0) * (supportVal I med i_q - supportVal I med i_p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi_le_pk) (by linarith)
    have hpos : 0 < (p_j 0 - p_i 0) * (supportVal I med pk - supportVal I med i_p) :=
      mul_pos (sub_pos.mpr hxlt) (sub_pos.mpr hstrict_i)
    linarith
  have hslope_gt : pairSlope I (u, v) < (p_j 1 - p_i 1) / (p_j 0 - p_i 0) := by
    have h1 : pairSlope I med < (p_j 1 - p_i 1) / (p_j 0 - p_i 0) := by
      unfold pairSlope
      rw [div_lt_div_iff₀ hdx (sub_pos.mpr hxlt)]
      simp only [supportVal, hip, hiq] at hbridge_gt
      linarith
    exact hslope.trans_lt h1
  have hcross : (I v 1 - I u 1) * (p_j 0 - p_i 0) < (p_j 1 - p_i 1) * (I v 0 - I u 0) := by
    unfold pairSlope at hslope_gt
    rwa [div_lt_div_iff₀ (sub_pos.mpr huv) (sub_pos.mpr hxlt)] at hslope_gt
  have hor_u : orient p_i p_j (I u) ≤ 0 := he.orient_le huS
  constructor
  · intro hv
    have : orient p_i p_j (I u) =
        (p_j 1 - p_i 1) * (I v 0 - I u 0) - (p_j 0 - p_i 0) * (I v 1 - I u 1) := by
      simp only [orient_eq_det, hv]; ring
    linarith
  · intro hv
    have : orient p_i p_j (I u) =
        (p_j 1 - p_i 1) * (I v 0 - I u 0) - (p_j 0 - p_i 0) * (I v 1 - I u 1) := by
      simp only [orient_eq_det, hv]; ring
    linarith

private lemma flattenPairs_pairUp {α : Type*} : ∀ xs : List α,
    (pairUp xs).1.flatMap (fun p ↦ [p.1, p.2]) ++ (pairUp xs).2 = xs
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    have ih := flattenPairs_pairUp rest
    simp only [pairUp, List.flatMap_cons, List.cons_append, List.nil_append, ih]

private lemma list_countP_add_not {α : Type*} (p : α → Bool) (xs : List α) :
    xs.countP p + xs.countP (fun x ↦ !p x) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

private lemma orientSplitPairs_nodup {n : ℕ} (ps : List (Fin n × Fin n)) (I : PointArray n)
    (hnd : (ps.flatMap (fun p ↦ [p.1, p.2])).Nodup) :
    let res := (dtOrientSplitPairs ps).eval (fun q ↦ q I)
    (res.1 ++ res.2.flatMap (fun p ↦ [p.1, p.2])).Nodup := by
  induction ps with
  | nil => simp [dtOrientSplitPairs]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnd
    have hnd_ps : (ps.flatMap (fun p ↦ [p.1, p.2])).Nodup := hnd.of_cons.of_cons
    have ih' := ih hnd_ps
    classical
    simp only [dtOrientSplitPairs, eval_dtBind, eval_dtQuery]
    set res' := (dtOrientSplitPairs ps).eval (fun q ↦ q I)
    set hab := lexLeQuery a b I
    set u := if hab then a else b
    set v := if hab then b else a
    have huv_perm : [u, v].Perm [a, b] := by
      cases h : hab
      · simp only [u, v, h, Bool.false_eq_true, ↓reduceIte]; exact List.Perm.swap a b []
      · simp only [u, v, h, ↓reduceIte]; exact List.Perm.refl _
    have huv_nd : (u :: v :: ps.flatMap (fun p ↦ [p.1, p.2])).Nodup :=
      (List.Perm.append huv_perm (List.Perm.refl _)).nodup_iff.mpr hnd
    have hor_ps := eval_dtOrientSplitPairs_spec ps I
    have hres_sub : ∀ x ∈ res'.1 ++ res'.2.flatMap (fun p ↦ [p.1, p.2]),
        x ∈ ps.flatMap (fun p ↦ [p.1, p.2]) := by
      intro x hx
      rcases List.mem_append.mp hx with hxk | hxnv
      · rcases hor_ps.2.2.1 x hxk with ⟨q, hq, hxq | hxq⟩
        · exact List.mem_flatMap.mpr ⟨q, hq, by simp [hxq]⟩
        · exact List.mem_flatMap.mpr ⟨q, hq, by simp [hxq]⟩
      · rcases List.mem_flatMap.mp hxnv with ⟨e, he', hxe⟩
        rcases hor_ps.2.1 e he' with ⟨_, q, hq, heq | heq⟩
        · rw [heq] at hxe
          exact List.mem_flatMap.mpr ⟨q, hq, hxe⟩
        · rw [heq] at hxe
          exact List.mem_flatMap.mpr ⟨q, hq, by simp at hxe ⊢; tauto⟩
    have huv_ne : u ≠ v := fun h ↦ (List.nodup_cons.mp huv_nd).1 (h ▸ List.mem_cons_self ..)
    have hu_not : u ∉ res'.1 ++ res'.2.flatMap (fun p ↦ [p.1, p.2]) :=
      fun h ↦ (List.nodup_cons.mp huv_nd).1 (List.mem_cons_of_mem v (hres_sub u h))
    have hv_not : v ∉ res'.1 ++ res'.2.flatMap (fun p ↦ [p.1, p.2]) :=
      fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp huv_nd).2).1 (hres_sub v h)
    by_cases hEq : I u 0 = I v 0
    · simp only [hEq, decide_true, ↓reduceIte, DecisionTree.eval_leaf, List.cons_append]
      exact List.nodup_cons.mpr ⟨hv_not, ih'⟩
    · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.eval_leaf,
        List.flatMap_cons, List.cons_append, List.nil_append]
      have hperm : (res'.1 ++ u :: v :: res'.2.flatMap (fun p ↦ [p.1, p.2])).Perm
          (u :: v :: (res'.1 ++ res'.2.flatMap (fun p ↦ [p.1, p.2]))) := by
        have h1 : (res'.1 ++ u :: v :: res'.2.flatMap (fun p ↦ [p.1, p.2])).Perm
            ((u :: v :: res'.2.flatMap (fun p ↦ [p.1, p.2])) ++ res'.1) :=
          List.perm_append_comm
        have h2 : ((u :: v :: res'.2.flatMap (fun p ↦ [p.1, p.2])) ++ res'.1).Perm
            (u :: v :: (res'.1 ++ res'.2.flatMap (fun p ↦ [p.1, p.2]))) := by
          simp only [List.cons_append]
          exact List.Perm.cons u (List.Perm.cons v List.perm_append_comm)
        exact h1.trans h2
      refine hperm.nodup_iff.mpr ?_
      exact List.nodup_cons.mpr ⟨by simp [huv_ne, hu_not], List.nodup_cons.mpr ⟨hv_not, ih'⟩⟩

private lemma prunePairs_sublist {n : ℕ} (dropLeft : Bool) (med : Fin n × Fin n)
    (ps : List (Fin n × Fin n)) (I : PointArray n) :
    List.Sublist ((dtPrunePairs dropLeft med ps).eval (fun q ↦ q I))
      (ps.flatMap (fun p ↦ [p.1, p.2])) := by
  induction ps with
  | nil => exact List.Sublist.slnil
  | cons p ps ih =>
    rcases p with ⟨u, v⟩
    simp only [dtPrunePairs, eval_dtBind, eval_dtQuery, List.flatMap_cons, List.cons_append,
      List.nil_append]
    cases dropLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [DecisionTree.eval_leaf]
        exact List.Sublist.cons_cons u (List.Sublist.cons v ih)
      · simp only [DecisionTree.eval_leaf]
        exact List.Sublist.cons_cons u (List.Sublist.cons_cons v ih)
    · simp only [↓reduceIte]
      split_ifs
      · simp only [DecisionTree.eval_leaf]
        exact List.Sublist.cons u (List.Sublist.cons_cons v ih)
      · simp only [DecisionTree.eval_leaf]
        exact List.Sublist.cons_cons u (List.Sublist.cons_cons v ih)

/-- **Correctness of `upperBridgeTree`**: on any candidate list `cand ⊆ S` containing the unique
upper bridge `(p_i, p_j)` across a pivot split `(L, R)` with `2 ≤ L.card`, `upperBridgeTree`
returns the exact indices `(i_p, i_q)` of `(p_i, p_j)`. -/
theorem upperBridgeTree_correct {n : ℕ} {S L R : Finset Point2D} {p_i p_j : Point2D}
    (hgen : InGeneralPosition S) (hsplit : IsLexSplit S L R) (hL2 : 2 ≤ L.card)
    (hb : IsUpperBridge S L R p_i p_j)
    {I : PointArray n} {piv : Fin n}
    (hL_piv : ∀ z ∈ S, z ∈ L ↔ lexLe z (I piv))
    (hR_piv : ∀ z ∈ S, z ∈ R ↔ ¬ lexLe z (I piv))
    {cand : List (Fin n)} (hnd : cand.Nodup)
    (hinj : ∀ x ∈ cand, ∀ y ∈ cand, I x = I y → x = y)
    (hsub : ∀ x ∈ cand, I x ∈ S)
    {i_p i_q : Fin n} (hip_mem : i_p ∈ cand) (hiq_mem : i_q ∈ cand)
    (hip : I i_p = p_i) (hiq : I i_q = p_j) :
    (upperBridgeTree piv cand).eval (fun q ↦ q I) = (i_p, i_q) := by
  have hxlt : p_i 0 < p_j 0 := upperBridge_x_lt hgen hsplit hL2 hb
  rcases isUpperBridge_iff.mp hb with ⟨hiL, hjR, he⟩
  have hipq_ne : i_p ≠ i_q := fun h ↦
    (lexLt_iff_lexLe_and_ne.mp he.lex_lt).2 (hip ▸ hiq ▸ congrArg I h)
  generalize hm : cand.length = m
  induction m using Nat.strongRecOn generalizing cand with
  | ind m ih =>
    match cand with
    | [] => simp at hip_mem
    | [a] =>
      simp only [List.mem_singleton] at hip_mem hiq_mem
      exact absurd (hip_mem.trans hiq_mem.symm) hipq_ne
    | [a, b] =>
      simp only [upperBridgeTree, eval_dtBind, eval_dtQuery, DecisionTree.eval_leaf]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hip_mem hiq_mem
      rcases hip_mem with ha | hb' <;> rcases hiq_mem with ha' | hb''
      · exact absurd (ha.trans ha'.symm) hipq_ne
      · have hle : lexLe (I a) (I b) :=
          (lexLt_iff_lexLe_and_ne.mp (ha ▸ hb'' ▸ hip ▸ hiq ▸ he.lex_lt)).1
        have hq : lexLeQuery a b I = true := lexLeQuery_eq_true.mpr hle
        simp [hq, ha, hb'']
      · have hnot : ¬ lexLe (I a) (I b) :=
          lexLe_iff_not_lexLt.not.mpr (not_not.mpr (hb' ▸ ha' ▸ hip ▸ hiq ▸ he.lex_lt))
        have hq : lexLeQuery a b I = false := lexLeQuery_eq_false.mpr hnot
        simp [hq, hb', ha']
      · exact absurd (hb'.trans hb''.symm) hipq_ne
    | a :: b :: c :: rest =>
      have hm3 : 3 ≤ m := by simp only [List.length_cons] at hm; omega
      have hpair := pairUp_length (a :: b :: c :: rest)
      have hpair_nd := pairUp_nodup hnd
      have hor_spec := eval_dtOrientSplitPairs_spec (pairUp (a :: b :: c :: rest)).1 I
      unfold upperBridgeTree
      dsimp only
      rw [eval_dtBind]
      set res := (dtOrientSplitPairs (pairUp (a :: b :: c :: rest)).1).eval (fun q ↦ q I)
      rcases hres_eq : res with ⟨kept, nv⟩
      rw [hres_eq] at hor_spec
      have hkept_sub : ∀ w ∈ kept, w ∈ a :: b :: c :: rest := fun w hw ↦ by
        rcases hor_spec.2.2.1 w hw with ⟨p, hp, hwp | hwp⟩
        · exact hwp ▸ (hpair_nd.2.1 p hp).1
        · exact hwp ▸ (hpair_nd.2.1 p hp).2
      have hnv_sub : ∀ e ∈ nv, e.1 ∈ a :: b :: c :: rest ∧ e.2 ∈ a :: b :: c :: rest :=
        fun e he' ↦ by
        rcases hor_spec.2.1 e he' with ⟨_, p, hp, heq | heq⟩
        · rw [heq]; exact hpair_nd.2.1 p hp
        · rw [heq]; exact (hpair_nd.2.1 p hp).symm
      have hbridge_in_split : ∀ z, (z = i_p ∨ z = i_q) →
          z ∈ kept ∨ z ∈ (pairUp (a :: b :: c :: rest)).2 ∨
            ∃ e ∈ nv, z = e.1 ∨ z = e.2 := by
        intro z hz
        have hz_mem : z ∈ a :: b :: c :: rest := hz.elim (· ▸ hip_mem) (· ▸ hiq_mem)
        rcases (mem_pairUp_iff (a :: b :: c :: rest) z).mp hz_mem with ⟨p, hp, hzp⟩ | hz_rem
        · have hpne : I p.1 ≠ I p.2 := fun hEq ↦
            hpair_nd.1 p hp (hinj p.1 (hpair_nd.2.1 p hp).1 p.2 (hpair_nd.2.1 p hp).2 hEq)
          rcases hor_spec.2.2.2 p hp hpne with ⟨hx, hv⟩ | ⟨_, hnvp⟩
          · rcases hv with ⟨hy, hp2⟩ | ⟨hy, hp1⟩
            · have hp1_ne := vertical_bottom_ne_bridge he hxlt (hsub p.2 (hpair_nd.2.1 p hp).2)
                hx hy
              rcases hzp with rfl | rfl
              · rcases hz with rfl | rfl
                · exact absurd hip hp1_ne.1
                · exact absurd hiq hp1_ne.2
              · exact Or.inl hp2
            · have hp2_ne := vertical_bottom_ne_bridge he hxlt (hsub p.1 (hpair_nd.2.1 p hp).1)
                hx.symm hy
              rcases hzp with rfl | rfl
              · exact Or.inl hp1
              · rcases hz with rfl | rfl
                · exact absurd hip hp2_ne.1
                · exact absurd hiq hp2_ne.2
          · rcases hnvp with h1 | h2
            · exact Or.inr (Or.inr ⟨(p.1, p.2), h1, hzp⟩)
            · exact Or.inr (Or.inr ⟨(p.2, p.1), h2, hzp.symm⟩)
        · exact Or.inr (Or.inl hz_rem)
      have hnd_all : (kept ++ nv.flatMap (fun p ↦ [p.1, p.2]) ++
          (pairUp (a :: b :: c :: rest)).2).Nodup := by
        have hfull_nd : ((pairUp (a :: b :: c :: rest)).1.flatMap (fun p ↦ [p.1, p.2]) ++
            (pairUp (a :: b :: c :: rest)).2).Nodup := by
          rw [flattenPairs_pairUp]; exact hnd
        have h1 := orientSplitPairs_nodup (pairUp (a :: b :: c :: rest)).1 I
          (List.nodup_append.mp hfull_nd).1
        dsimp only at h1
        rw [show (dtOrientSplitPairs (pairUp (a :: b :: c :: rest)).1).eval (fun q ↦ q I) =
          (kept, nv) from hres_eq] at h1
        refine List.nodup_append.mpr ⟨h1, (List.nodup_append.mp hfull_nd).2.1, ?_⟩
        intro x hx y hy hxy
        subst hxy
        have hx_flat : x ∈ (pairUp (a :: b :: c :: rest)).1.flatMap (fun p ↦ [p.1, p.2]) := by
          rcases List.mem_append.mp hx with hxk | hxnv
          · rcases hor_spec.2.2.1 x hxk with ⟨p, hp, hxp | hxp⟩
            · exact List.mem_flatMap.mpr ⟨p, hp, by simp [hxp]⟩
            · exact List.mem_flatMap.mpr ⟨p, hp, by simp [hxp]⟩
          · rcases List.mem_flatMap.mp hxnv with ⟨e, he', hxe⟩
            rcases hor_spec.2.1 e he' with ⟨_, p, hp, heq | heq⟩
            · rw [heq] at hxe; exact List.mem_flatMap.mpr ⟨p, hp, hxe⟩
            · rw [heq] at hxe; exact List.mem_flatMap.mpr ⟨p, hp, by simp at hxe ⊢; tauto⟩
        exact (List.nodup_append.mp hfull_nd).2.2 x hx_flat x hy rfl
      cases hnv : nv with
      | nil =>
        dsimp only
        have hlen_next : (kept ++ (pairUp (a :: b :: c :: rest)).2).length =
            (pairUp (a :: b :: c :: rest)).1.length + (pairUp (a :: b :: c :: rest)).2.length := by
          have := hor_spec.1; rw [hnv, List.length_nil, add_zero] at this
          rw [List.length_append, this]
        have hdec : (kept ++ (pairUp (a :: b :: c :: rest)).2).length <
            (a :: b :: c :: rest).length ∧
            4 * (kept ++ (pairUp (a :: b :: c :: rest)).2).length ≤
              3 * (a :: b :: c :: rest).length + 2 := by omega
        rw [dite_eq_left hdec]
        have hnd_next : (kept ++ (pairUp (a :: b :: c :: rest)).2).Nodup := by
          simpa [hnv] using hnd_all
        have hsub_next : ∀ x ∈ kept ++ (pairUp (a :: b :: c :: rest)).2,
            x ∈ a :: b :: c :: rest := fun x hx ↦
          (List.mem_append.mp hx).elim (hkept_sub x) (hpair_nd.2.2 x)
        have hip_next : i_p ∈ kept ++ (pairUp (a :: b :: c :: rest)).2 := by
          rcases hbridge_in_split i_p (Or.inl rfl) with h | h | ⟨e, he', _⟩
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ h
          · rw [hnv] at he'; simp at he'
        have hiq_next : i_q ∈ kept ++ (pairUp (a :: b :: c :: rest)).2 := by
          rcases hbridge_in_split i_q (Or.inr rfl) with h | h | ⟨e, he', _⟩
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ h
          · rw [hnv] at he'; simp at he'
        exact ih (kept ++ (pairUp (a :: b :: c :: rest)).2).length (by omega) hnd_next
          (fun x hx y hy ↦ hinj x (hsub_next x hx) y (hsub_next y hy))
          (fun x hx ↦ hsub x (hsub_next x hx)) hip_next hiq_next rfl
      | cons p0 ps0 =>
        dsimp only
        rw [eval_dtBind]
        have hk_lt : (p0 :: ps0).length / 2 < (p0 :: ps0).length := by simp; omega
        obtain ⟨med, hmed_eval, hmed_os⟩ := dtSelectSlope_correct hk_lt I
        rw [hmed_eval]
        dsimp only
        rw [eval_dtBind]
        have hmed_mem : med ∈ p0 :: ps0 := hmed_os.mem
        have hmed_lt : I med.1 0 < I med.2 0 := (hor_spec.2.1 med (hnv ▸ hmed_mem)).1
        have hmax := eval_dtMaxSupport_spec med a (b :: c :: rest) I
        set supRes := (dtMaxSupport med a (b :: c :: rest)).eval (fun q ↦ q I)
        rcases hsup_eq : supRes with ⟨pk, pm⟩
        rw [hsup_eq] at hmax
        rcases hmax with ⟨hpk_mem, hpm_mem, hmax_le, hpk_min, hval_eq, hpm_max⟩
        rw [eval_dtBind, eval_dtQuery, eval_dtBind, eval_dtQuery]
        have hpkS : I pk ∈ S := hsub pk hpk_mem
        have hpmS : I pm ∈ S := hsub pm hpm_mem
        by_cases hpkL : lexLe (I pk) (I piv)
        · have hpkq : lexLeQuery pk piv I = true := lexLeQuery_eq_true.mpr hpkL
          by_cases hpmL : lexLe (I pm) (I piv)
          · -- Case B: both pk and pm in L!
            have hpmq : lexLeQuery pm piv I = true := lexLeQuery_eq_true.mpr hpmL
            simp only [hpkq, hpmq, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [eval_dtBind]
            have hprune := eval_dtPrunePairs_spec true med (p0 :: ps0) I
            set fromNv := (dtPrunePairs true med (p0 :: ps0)).eval (fun q ↦ q I)
            have hdrop_ge : ((p0 :: ps0).length + 1) / 2 ≤
                (p0 :: ps0).countP (fun p ↦ slopeLeQuery med p I) := by
              classical
              have hlt_le := hmed_os.countP_lt_le
              have htot_c := list_countP_add_not
                (fun p ↦ decide (pairSlope I med ≤ pairSlope I p)) (p0 :: ps0)
              have hceq : (p0 :: ps0).countP (fun p ↦ slopeLeQuery med p I) =
                  (p0 :: ps0).countP (fun p ↦ decide (pairSlope I med ≤ pairSlope I p)) := by
                refine List.countP_congr fun p _ ↦ ?_
                simp only [slopeLeQuery]
              have hneq : (p0 :: ps0).countP (fun p ↦ !decide (pairSlope I med ≤ pairSlope I p)) =
                  (p0 :: ps0).countP (fun p ↦ decide (¬ pairSlope I med ≤ pairSlope I p)) := by
                refine List.countP_congr fun p _ ↦ ?_
                simp
              rw [hceq]; omega
            have hlen_next : (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length =
                kept.length + (pairUp (a :: b :: c :: rest)).2.length + fromNv.length := by
              simp only [List.length_append]
            have hlen_or : kept.length + (p0 :: ps0).length =
                (pairUp (a :: b :: c :: rest)).1.length := by
              have := hor_spec.1; rwa [hnv] at this
            have hprune_len : fromNv.length + (p0 :: ps0).countP (fun p ↦ slopeLeQuery med p I) =
                2 * (p0 :: ps0).length := by
              simpa [fromNv] using hprune.1
            have hdec : (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length <
                (a :: b :: c :: rest).length ∧
                4 * (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length ≤
                  3 * (a :: b :: c :: rest).length + 2 := by
              omega
            rw [dite_eq_left hdec]
            have hsub_fromNv : List.Sublist fromNv ((p0 :: ps0).flatMap (fun p ↦ [p.1, p.2])) :=
              prunePairs_sublist true med (p0 :: ps0) I
            have hnd_next : (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).Nodup := by
              have hsub' : List.Sublist (kept ++ fromNv ++ (pairUp (a :: b :: c :: rest)).2)
                  (kept ++ (p0 :: ps0).flatMap (fun p ↦ [p.1, p.2]) ++
                    (pairUp (a :: b :: c :: rest)).2) :=
                (List.Sublist.append_left hsub_fromNv kept).append_right
                  (pairUp (a :: b :: c :: rest)).2
              have hnd1 : (kept ++ fromNv ++ (pairUp (a :: b :: c :: rest)).2).Nodup :=
                (hnv ▸ hnd_all).sublist hsub'
              have hperm' : (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).Perm
                  (kept ++ fromNv ++ (pairUp (a :: b :: c :: rest)).2) := by
                simp only [List.append_assoc]
                exact List.Perm.append_left kept List.perm_append_comm
              exact hperm'.nodup_iff.mpr hnd1
            have hsub_next : ∀ x ∈ kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv,
                x ∈ a :: b :: c :: rest := by
              intro x hx
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact (List.mem_append.mp hx1).elim (hkept_sub x) (hpair_nd.2.2 x)
              · rcases hprune.2.1 x hx2 with ⟨e, he', hxe | hxe⟩
                · exact hxe ▸ (hnv_sub e (hnv ▸ he')).1
                · exact hxe ▸ (hnv_sub e (hnv ▸ he')).2
            have hpmL' : I pm ∈ L := (hL_piv (I pm) hpmS).mpr hpmL
            have hstrict_j : supportVal I med i_q < supportVal I med pm := by
              have hle_j : supportVal I med i_q ≤ supportVal I med pm :=
                hval_eq ▸ hmax_le i_q hiq_mem
              refine lt_of_le_of_ne hle_j fun hEq ↦ ?_
              have hq_le_pm : lexLe (I i_q) (I pm) := hpm_max i_q hiq_mem hEq
              have hpm_lt_q : lexLt (I pm) (I i_q) := hiq ▸ hsplit.all_lt _ hpmL' _ hjR
              exact lexLe_iff_not_lexLt.mp hq_le_pm hpm_lt_q
            have hkeep_bridge : ∀ z, (z = i_p ∨ z = i_q) →
              z ∈ kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv := by
              intro z hz
              rcases hbridge_in_split z hz with h | h | ⟨e, he', hze⟩
              · exact List.mem_append_left _ (List.mem_append_left _ h)
              · exact List.mem_append_left _ (List.mem_append_right _ h)
              · rw [hnv] at he'
                apply List.mem_append_right
                have hk_e := hprune.2.2 e he'
                simp only [↓reduceIte] at hk_e
                rcases hze with rfl | rfl
                · apply hk_e.2
                  intro hslope
                  have he_lt : I e.1 0 < I e.2 0 := (hor_spec.2.1 e (hnv ▸ he')).1
                  have he2S : I e.2 ∈ S := hsub e.2 (hnv_sub e (hnv ▸ he')).2
                  have hne := bridge_caseB_prune hsplit hb hxlt hmed_lt hpmL' hip hiq hstrict_j
                    he_lt he2S hslope
                  rcases hz with rfl | rfl
                  · exact hne.1 hip
                  · exact hne.2 hiq
                · exact hk_e.1
            exact ih (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length (by omega) hnd_next
              (fun x hx y hy ↦ hinj x (hsub_next x hx) y (hsub_next y hy))
              (fun x hx ↦ hsub x (hsub_next x hx))
              (hkeep_bridge i_p (Or.inl rfl)) (hkeep_bridge i_q (Or.inr rfl)) rfl
          · -- Case A: pk ∈ L and pm ∈ R! Return (pk, pm)!
            have hpmq : lexLeQuery pm piv I = false := lexLeQuery_eq_false.mpr hpmL
            simp only [hpkq, hpmq, Bool.not_false, Bool.and_true, ↓reduceIte,
              DecisionTree.eval_leaf]
            have hpkL' : I pk ∈ L := (hL_piv (I pk) hpkS).mpr hpkL
            have hpmR' : I pm ∈ R := (hR_piv (I pm) hpmS).mpr hpmL
            have ⟨heq1, heq2⟩ := bridge_caseA_eq hgen hsplit hb hxlt hmed_lt hpkL' hpmR' hval_eq
              hip hiq (hmax_le i_p hip_mem) (hmax_le i_q hiq_mem)
            exact Prod.ext (hinj pk hpk_mem i_p hip_mem (heq1.trans hip.symm))
              (hinj pm hpm_mem i_q hiq_mem (heq2.trans hiq.symm))
        · -- Case C: pk ∈ R (so pm ∈ R too since lexLe (I pk) (I pm)!)
          have hpkq : lexLeQuery pk piv I = false := lexLeQuery_eq_false.mpr hpkL
          have hpk_le_pm : lexLe (I pk) (I pm) := hpk_min pm hpm_mem hval_eq.symm
          have hpmL : ¬ lexLe (I pm) (I piv) := fun h ↦ hpkL (lexLe_trans hpk_le_pm h)
          have hpmq : lexLeQuery pm piv I = false := lexLeQuery_eq_false.mpr hpmL
          simp only [hpkq, hpmq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [eval_dtBind]
          have hprune := eval_dtPrunePairs_spec false med (p0 :: ps0) I
          set fromNv := (dtPrunePairs false med (p0 :: ps0)).eval (fun q ↦ q I)
          have hdrop_ge : ((p0 :: ps0).length + 1) / 2 ≤
              (p0 :: ps0).countP (fun p ↦ slopeLeQuery p med I) := by
            classical
            have hgt := hmed_os.lt_countP_le
            have hceq : (p0 :: ps0).countP (fun p ↦ slopeLeQuery p med I) =
                (p0 :: ps0).countP (fun p ↦ decide (pairSlope I p ≤ pairSlope I med)) := by
              refine List.countP_congr fun p _ ↦ ?_
              simp only [slopeLeQuery]
            rw [hceq]; omega
          have hlen_next : (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length =
              kept.length + (pairUp (a :: b :: c :: rest)).2.length + fromNv.length := by
            simp only [List.length_append]
          have hlen_or : kept.length + (p0 :: ps0).length =
              (pairUp (a :: b :: c :: rest)).1.length := by
            have := hor_spec.1; rwa [hnv] at this
          have hprune_len : fromNv.length + (p0 :: ps0).countP (fun p ↦ slopeLeQuery p med I) =
              2 * (p0 :: ps0).length := by
            simpa [fromNv] using hprune.1
          have hdec : (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length <
              (a :: b :: c :: rest).length ∧
              4 * (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length ≤
                3 * (a :: b :: c :: rest).length + 2 := by
            omega
          rw [dite_eq_left hdec]
          have hsub_fromNv : List.Sublist fromNv ((p0 :: ps0).flatMap (fun p ↦ [p.1, p.2])) :=
            prunePairs_sublist false med (p0 :: ps0) I
          have hnd_next : (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).Nodup := by
            have hsub' : List.Sublist (kept ++ fromNv ++ (pairUp (a :: b :: c :: rest)).2)
                (kept ++ (p0 :: ps0).flatMap (fun p ↦ [p.1, p.2]) ++
                  (pairUp (a :: b :: c :: rest)).2) :=
              (List.Sublist.append_left hsub_fromNv kept).append_right
                (pairUp (a :: b :: c :: rest)).2
            have hnd1 : (kept ++ fromNv ++ (pairUp (a :: b :: c :: rest)).2).Nodup :=
              (hnv ▸ hnd_all).sublist hsub'
            have hperm' : (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).Perm
                (kept ++ fromNv ++ (pairUp (a :: b :: c :: rest)).2) := by
              simp only [List.append_assoc]
              exact List.Perm.append_left kept List.perm_append_comm
            exact hperm'.nodup_iff.mpr hnd1
          have hsub_next : ∀ x ∈ kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv,
              x ∈ a :: b :: c :: rest := by
            intro x hx
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact (List.mem_append.mp hx1).elim (hkept_sub x) (hpair_nd.2.2 x)
            · rcases hprune.2.1 x hx2 with ⟨e, he', hxe | hxe⟩
              · exact hxe ▸ (hnv_sub e (hnv ▸ he')).1
              · exact hxe ▸ (hnv_sub e (hnv ▸ he')).2
          have hpkR' : I pk ∈ R := (hR_piv (I pk) hpkS).mpr hpkL
          have hstrict_i : supportVal I med i_p < supportVal I med pk := by
            have hle_i : supportVal I med i_p ≤ supportVal I med pk := hmax_le i_p hip_mem
            refine lt_of_le_of_ne hle_i fun hEq ↦ ?_
            have hpk_le_i : lexLe (I pk) (I i_p) := hpk_min i_p hip_mem hEq
            have hi_lt_pk : lexLt (I i_p) (I pk) := hip ▸ hsplit.all_lt _ hiL _ hpkR'
            exact lexLe_iff_not_lexLt.mp hpk_le_i hi_lt_pk
          have hkeep_bridge : ∀ z, (z = i_p ∨ z = i_q) →
              z ∈ kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv := by
            intro z hz
            rcases hbridge_in_split z hz with h | h | ⟨e, he', hze⟩
            · exact List.mem_append_left _ (List.mem_append_left _ h)
            · exact List.mem_append_left _ (List.mem_append_right _ h)
            · rw [hnv] at he'
              apply List.mem_append_right
              have hk_e := hprune.2.2 e he'
              simp only [Bool.false_eq_true, ↓reduceIte] at hk_e
              rcases hze with rfl | rfl
              · exact hk_e.1
              · apply hk_e.2
                intro hslope
                have he_lt : I e.1 0 < I e.2 0 := (hor_spec.2.1 e (hnv ▸ he')).1
                have he1S : I e.1 ∈ S := hsub e.1 (hnv_sub e (hnv ▸ he')).1
                have hne := bridge_caseC_prune hsplit hb hxlt hmed_lt hpkR' hip hiq hstrict_i
                  he_lt he1S hslope
                rcases hz with rfl | rfl
                · exact hne.1 hip
                · exact hne.2 hiq
          exact ih (kept ++ (pairUp (a :: b :: c :: rest)).2 ++ fromNv).length (by omega) hnd_next
            (fun x hx y hy ↦ hinj x (hsub_next x hx) y (hsub_next y hy))
            (fun x hx ↦ hsub x (hsub_next x hx))
            (hkeep_bridge i_p (Or.inl rfl)) (hkeep_bridge i_q (Or.inr rfl)) rfl

/-- Wrapper handling `2 ≤ cand.length` (both `|S| = 2` and `|S| ≥ 3`) uniformly. -/
noncomputable def findBridgeTree {n : ℕ} (piv : Fin n) (cand : List (Fin n)) :
    DecisionTree (PointArray n → Bool) (Fin n × Fin n) :=
  upperBridgeTree piv cand

/-- `findBridgeTree` performs at most `140 * cand.length` queries on every input array. -/
theorem findBridgeTree_pathLength_le {n : ℕ} (piv : Fin n) (cand : List (Fin n))
    (I : PointArray n) :
    dtPathLen (findBridgeTree piv cand) (fun q ↦ q I) ≤ 140 * cand.length :=
  upperBridgeTree_pathLength_le piv cand I

/-- Full correctness of `findBridgeTree` for any `|S| ≥ 2` (including `|S| = 2`, where `|L| = 1`,
and `|S| ≥ 3` with `2 ≤ |L|`). -/
theorem findBridgeTree_correct {n : ℕ} {S L R : Finset Point2D} {p_i p_j : Point2D}
    (hgen : InGeneralPosition S) (hsplit : IsLexSplit S L R)
    (hL_or : S.card = 2 ∨ 2 ≤ L.card)
    (hb : IsUpperBridge S L R p_i p_j)
    {I : PointArray n} {piv : Fin n}
    (hL_piv : ∀ z ∈ S, z ∈ L ↔ lexLe z (I piv))
    (hR_piv : ∀ z ∈ S, z ∈ R ↔ ¬ lexLe z (I piv))
    {cand : List (Fin n)} (hnd : cand.Nodup)
    (hinj : ∀ x ∈ cand, ∀ y ∈ cand, I x = I y → x = y)
    (hsub : ∀ x ∈ cand, I x ∈ S)
    (hlen : cand.length = S.card)
    {i_p i_q : Fin n} (hip_mem : i_p ∈ cand) (hiq_mem : i_q ∈ cand)
    (hip : I i_p = p_i) (hiq : I i_q = p_j) :
    (findBridgeTree piv cand).eval (fun q ↦ q I) = (i_p, i_q) := by
  rcases hL_or with h2 | hL2
  · have hlen2 : cand.length = 2 := hlen.trans h2
    match cand with
    | [a, b] =>
      rcases isUpperBridge_iff.mp hb with ⟨_, _, he⟩
      have hipq_ne : i_p ≠ i_q := fun h ↦
        (lexLt_iff_lexLe_and_ne.mp he.lex_lt).2 (hip ▸ hiq ▸ congrArg I h)
      simp only [findBridgeTree, upperBridgeTree, eval_dtBind, eval_dtQuery, DecisionTree.eval_leaf]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hip_mem hiq_mem
      rcases hip_mem with ha | hb' <;> rcases hiq_mem with ha' | hb''
      · exact absurd (ha.trans ha'.symm) hipq_ne
      · have hle : lexLe (I a) (I b) :=
          (lexLt_iff_lexLe_and_ne.mp (ha ▸ hb'' ▸ hip ▸ hiq ▸ he.lex_lt)).1
        have hq : lexLeQuery a b I = true := lexLeQuery_eq_true.mpr hle
        simp [hq, ha, hb'']
      · have hnot : ¬ lexLe (I a) (I b) :=
          lexLe_iff_not_lexLt.not.mpr (not_not.mpr (hb' ▸ ha' ▸ hip ▸ hiq ▸ he.lex_lt))
        have hq : lexLeQuery a b I = false := lexLeQuery_eq_false.mpr hnot
        simp [hq, hb', ha']
      · exact absurd (hb'.trans hb''.symm) hipq_ne
  · exact upperBridgeTree_correct hgen hsplit hL2 hb hL_piv hR_piv hnd hinj hsub
      hip_mem hiq_mem hip hiq

end Papers.arxiv_2505_01194
