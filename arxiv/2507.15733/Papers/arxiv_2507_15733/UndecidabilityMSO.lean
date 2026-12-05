module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.MSOGrid
public import Papers.arxiv_2507_15733.MSOSyntax
public import Mathlib.Computability.RE
public import CslibFrontier.Computability.WangTile.Basic
import CslibFrontier.Computability.WangTile.SeededUndecidable

/-!
# Undecidability of the Monadic Second-Order Theory of `msoTPDS` (`E-MSO`)

This module completes **Example `E-MSO`** (`main.tex`, lines
599–614) by giving a primitive-recursive reduction from `Cslib.WangTile.TilesQuadrant` to the MSO
theories of both `ConfGraph(msoTPDS)` and `𝒮(msoTPDS)`, proving unconditional undecidability
(`¬ ComputablePred`) via `Cslib.WangTile.not_computablePred_tilesQuadrant`.
-/

public section

namespace Papers.arxiv_2507_15733

open Cslib.WangTile

/-! ### Reduction from `Cslib.WangTile.TilesQuadrant` to MSO over `ConfGraph` and `𝒮(msoTPDS)` -/

namespace FinConfMSOFormula

/-- Boolean truth `⊤ = ⊥ → ⊥` in `FinConfMSOFormula`. -/
@[expose] def top : FinConfMSOFormula := .imp .falsum .falsum
/-- Negation `¬ φ = φ → ⊥` in `FinConfMSOFormula`. -/
@[expose] def not (φ : FinConfMSOFormula) : FinConfMSOFormula := .imp φ .falsum
/-- Conjunction `φ ∧ ψ` in `FinConfMSOFormula`. -/
@[expose] def and (φ ψ : FinConfMSOFormula) : FinConfMSOFormula := (φ.imp ψ.not).not
/-- Disjunction `φ ∨ ψ` in `FinConfMSOFormula`. -/
@[expose] def or (φ ψ : FinConfMSOFormula) : FinConfMSOFormula := φ.not.imp ψ
/-- First-order existential quantifier `∃ x, φ` in `FinConfMSOFormula`. -/
@[expose] def exFO (φ : FinConfMSOFormula) : FinConfMSOFormula :=
  (FinConfMSOFormula.allFO φ.not).not
/-- Monadic second-order existential quantifier `∃ X, φ` in `FinConfMSOFormula`. -/
@[expose] def exSO (φ : FinConfMSOFormula) : FinConfMSOFormula :=
  (FinConfMSOFormula.allSO φ.not).not

/-- Bind `k` monadic second-order existential quantifiers in `FinConfMSOFormula`. -/
@[expose] def exSON : ℕ → FinConfMSOFormula → FinConfMSOFormula
  | 0, φ => φ
  | k + 1, φ => exSON k φ.exSO

/-- Finite disjunction of a list of `FinConfMSOFormula`s. -/
@[expose] def bigOr (fs : List FinConfMSOFormula) : FinConfMSOFormula :=
  fs.foldr or .falsum

/-- Finite conjunction of a list of `FinConfMSOFormula`s. -/
@[expose] def bigAnd (fs : List FinConfMSOFormula) : FinConfMSOFormula :=
  fs.foldr and top

/-- Grid origin constant `(0, [a, b])`. -/
@[expose] def gridOrigin : ConfFOTerm := .const 0 [0, 1]
/-- Grid unit horizontal neighbor `(0, [a, a, b])`. -/
@[expose] def gridEx : ConfFOTerm := .const 0 [0, 0, 1]
/-- Grid unit vertical neighbor `(0, [a, b, b])`. -/
@[expose] def gridEy : ConfFOTerm := .const 0 [0, 1, 1]

/-- FO formula asserting that variable `0` lies in the positive grid `{c | (0, [ab]) ⊢* c}`. -/
@[expose] def gridPred0 : FinConfMSOFormula := .reach gridOrigin (.var 0)

/-- FO formula asserting that variable `1` lies in the positive grid. -/
@[expose] def gridPred1 : FinConfMSOFormula := .reach gridOrigin (.var 1)

/-- FO formula asserting that `(var 0, var 1)` is a horizontal grid edge `(x, y) → (x + 1, y)`. -/
@[expose] def rightEdge : FinConfMSOFormula :=
  and (.step (.var 0) (.var 1))
    (exFO (and (.reach gridOrigin (.var 2))
      (and (not (.reach gridEy (.var 2)))
        (and (.reach (.var 2) (.var 1)) (not (.reach (.var 2) (.var 0)))))))

/-- FO formula asserting that `(var 0, var 1)` is a vertical grid edge `(x, y) → (x, y + 1)`. -/
@[expose] def upEdge : FinConfMSOFormula :=
  and (.step (.var 0) (.var 1))
    (exFO (and (.reach gridOrigin (.var 2))
      (and (not (.reach gridEx (.var 2)))
        (and (.reach (.var 2) (.var 1)) (not (.reach (.var 2) (.var 0)))))))

/-- MSO sentence over `ConfGraph(msoTPDS)` expressing `Cslib.WangTile.TilesQuadrant I`. -/
@[expose] def wangSentence (I : SeededInstance) : FinConfMSOFormula :=
  let k := I.tiles.length
  let idxTiles := I.tiles.zipIdx
  let seedClause := bigOr (idxTiles.filterMap fun p =>
    if p.1 == I.seed then some (.mem gridOrigin p.2) else none)
  let coverClause := bigOr ((List.range k).map fun i => .mem (.var 0) i)
  let disjClause := bigAnd ((List.range k).flatMap fun i =>
    (List.range k).filterMap fun j =>
      if i < j then some (not (and (.mem (.var 0) i) (.mem (.var 0) j))) else none)
  let uniqueClause := allFO (imp gridPred0 (and coverClause disjClause))
  let horizClause := allFO (allFO (imp (and gridPred0 (and gridPred1 rightEdge))
    (bigAnd (idxTiles.flatMap fun p =>
      idxTiles.filterMap fun q =>
        if p.1.right != q.1.left then some (not (and (.mem (.var 0) p.2) (.mem (.var 1) q.2)))
        else none))))
  let vertClause := allFO (allFO (imp (and gridPred0 (and gridPred1 upEdge))
    (bigAnd (idxTiles.flatMap fun p =>
      idxTiles.filterMap fun q =>
        if p.1.top != q.1.bottom then some (not (and (.mem (.var 0) p.2) (.mem (.var 1) q.2)))
        else none))))
  exSON k (and seedClause (and uniqueClause (and horizClause vertClause)))

end FinConfMSOFormula

private theorem FinConfMSOFormula.valid_not {NQ S n m : ℕ} {φ : FinConfMSOFormula}
    (h : φ.Valid NQ S n m) : φ.not.Valid NQ S n m := ⟨h, trivial⟩

private theorem FinConfMSOFormula.valid_and {NQ S n m : ℕ} {φ ψ : FinConfMSOFormula}
    (h1 : φ.Valid NQ S n m) (h2 : ψ.Valid NQ S n m) : (φ.and ψ).Valid NQ S n m :=
  ⟨⟨h1, ⟨h2, trivial⟩⟩, trivial⟩

private theorem FinConfMSOFormula.valid_or {NQ S n m : ℕ} {φ ψ : FinConfMSOFormula}
    (h1 : φ.Valid NQ S n m) (h2 : ψ.Valid NQ S n m) : (φ.or ψ).Valid NQ S n m :=
  ⟨⟨h1, trivial⟩, h2⟩

private theorem FinConfMSOFormula.valid_bigOr_iff {NQ S n m : ℕ} {fs : List FinConfMSOFormula} :
    (FinConfMSOFormula.bigOr fs).Valid NQ S n m ↔ ∀ φ ∈ fs, φ.Valid NQ S n m := by
  induction fs with
  | nil => simp [FinConfMSOFormula.bigOr, FinConfMSOFormula.valid_falsum]
  | cons φ rest ih =>
    simp only [FinConfMSOFormula.bigOr, List.foldr_cons, FinConfMSOFormula.or,
      FinConfMSOFormula.not, FinConfMSOFormula.valid_imp, FinConfMSOFormula.valid_falsum,
      List.mem_cons, forall_eq_or_imp, and_true]
    exact and_congr_right fun _ => ih

private theorem FinConfMSOFormula.valid_bigOr {NQ S n m : ℕ} {fs : List FinConfMSOFormula}
    (h : ∀ φ ∈ fs, φ.Valid NQ S n m) : (FinConfMSOFormula.bigOr fs).Valid NQ S n m :=
  FinConfMSOFormula.valid_bigOr_iff.mpr h

private theorem FinConfMSOFormula.valid_bigAnd_iff {NQ S n m : ℕ} {fs : List FinConfMSOFormula} :
    (FinConfMSOFormula.bigAnd fs).Valid NQ S n m ↔ ∀ φ ∈ fs, φ.Valid NQ S n m := by
  induction fs with
  | nil =>
    simp [FinConfMSOFormula.bigAnd, FinConfMSOFormula.top, FinConfMSOFormula.valid_imp,
      FinConfMSOFormula.valid_falsum]
  | cons φ rest ih =>
    simp only [FinConfMSOFormula.bigAnd, List.foldr_cons, FinConfMSOFormula.and,
      FinConfMSOFormula.not, FinConfMSOFormula.valid_imp, FinConfMSOFormula.valid_falsum,
      List.mem_cons, forall_eq_or_imp, and_true]
    exact and_congr_right fun _ => ih

private theorem FinConfMSOFormula.valid_bigAnd {NQ S n m : ℕ} {fs : List FinConfMSOFormula}
    (h : ∀ φ ∈ fs, φ.Valid NQ S n m) : (FinConfMSOFormula.bigAnd fs).Valid NQ S n m :=
  FinConfMSOFormula.valid_bigAnd_iff.mpr h

private theorem FinConfMSOFormula.valid_exSON_iff {NQ S n : ℕ} :
    ∀ {m k : ℕ} {φ : FinConfMSOFormula},
      (FinConfMSOFormula.exSON k φ).Valid NQ S n m ↔ φ.Valid NQ S n (m + k)
  | _, 0, _ => Iff.rfl
  | m, k + 1, φ =>
    (valid_exSON_iff (m := m) (k := k) (φ := φ.exSO)).trans
      ⟨fun h => h.1.1, fun h => ⟨⟨h, trivial⟩, trivial⟩⟩

private theorem FinConfMSOFormula.valid_exSON {NQ S n : ℕ} {m k : ℕ} {φ : FinConfMSOFormula}
    (h : φ.Valid NQ S n (m + k)) : (FinConfMSOFormula.exSON k φ).Valid NQ S n m :=
  FinConfMSOFormula.valid_exSON_iff.mpr h

theorem FinConfMSOFormula.wangSentence_valid (I : SeededInstance) :
    (FinConfMSOFormula.wangSentence I).Valid msoTPDS.numStates msoTPDS.numAlpha 0 0 := by
  unfold wangSentence
  apply FinConfMSOFormula.valid_exSON (m := 0) (k := I.tiles.length)
  simp only [Nat.zero_add]
  have hOrigin : ∀ n, FinConfMSOFormula.gridOrigin.Valid 1 2 n := fun _ =>
    ⟨by decide, fun a ha => by simp at ha; omega⟩
  have hEx : ∀ n, FinConfMSOFormula.gridEx.Valid 1 2 n := fun _ =>
    ⟨by decide, fun a ha => by simp at ha; omega⟩
  have hEy : ∀ n, FinConfMSOFormula.gridEy.Valid 1 2 n := fun _ =>
    ⟨by decide, fun a ha => by simp at ha; omega⟩
  have hzip_lt : ∀ p ∈ I.tiles.zipIdx, p.2 < I.tiles.length := by
    intro p hp
    have := List.mem_zipIdx hp
    omega
  have hVar : ∀ (k n : ℕ), k < n → (ConfFOTerm.var k).Valid 1 2 n := fun _ _ h => h
  have hG0 : ∀ n m, 1 ≤ n → FinConfMSOFormula.gridPred0.Valid 1 2 n m := fun n _ hn =>
    ⟨hOrigin n, hVar 0 n (by omega)⟩
  have hG1 : ∀ n m, 2 ≤ n → FinConfMSOFormula.gridPred1.Valid 1 2 n m := fun n _ hn =>
    ⟨hOrigin n, hVar 1 n (by omega)⟩
  have hRight : ∀ m, FinConfMSOFormula.rightEdge.Valid 1 2 2 m := fun m =>
    FinConfMSOFormula.valid_and ⟨hVar 0 2 (by omega), hVar 1 2 (by omega)⟩
      ⟨⟨FinConfMSOFormula.valid_and ⟨hOrigin 3, hVar 2 3 (by omega)⟩
        (FinConfMSOFormula.valid_and
          (FinConfMSOFormula.valid_not ⟨hEy 3, hVar 2 3 (by omega)⟩)
          (FinConfMSOFormula.valid_and ⟨hVar 2 3 (by omega), hVar 1 3 (by omega)⟩
            (FinConfMSOFormula.valid_not ⟨hVar 2 3 (by omega), hVar 0 3 (by omega)⟩))),
        trivial⟩, trivial⟩
  have hUp : ∀ m, FinConfMSOFormula.upEdge.Valid 1 2 2 m := fun m =>
    FinConfMSOFormula.valid_and ⟨hVar 0 2 (by omega), hVar 1 2 (by omega)⟩
      ⟨⟨FinConfMSOFormula.valid_and ⟨hOrigin 3, hVar 2 3 (by omega)⟩
        (FinConfMSOFormula.valid_and
          (FinConfMSOFormula.valid_not ⟨hEx 3, hVar 2 3 (by omega)⟩)
          (FinConfMSOFormula.valid_and ⟨hVar 2 3 (by omega), hVar 1 3 (by omega)⟩
            (FinConfMSOFormula.valid_not ⟨hVar 2 3 (by omega), hVar 0 3 (by omega)⟩))),
        trivial⟩, trivial⟩
  refine FinConfMSOFormula.valid_and ?_ (FinConfMSOFormula.valid_and ?_
    (FinConfMSOFormula.valid_and ?_ ?_))
  · apply FinConfMSOFormula.valid_bigOr
    intro φ hφ
    rw [List.mem_filterMap] at hφ
    obtain ⟨p, hp, hsome⟩ := hφ
    split_ifs at hsome
    injection hsome with h1
    rw [← h1]
    exact ⟨hOrigin 0, hzip_lt p hp⟩
  · refine ⟨hG0 1 _ (by omega), FinConfMSOFormula.valid_and ?_ ?_⟩
    · apply FinConfMSOFormula.valid_bigOr
      intro φ hφ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
      exact ⟨hVar 0 1 (by omega), List.mem_range.mp hi⟩
    · apply FinConfMSOFormula.valid_bigAnd
      intro φ hφ
      obtain ⟨i, hi, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨j, hj, hsome⟩ := List.mem_filterMap.mp hφ
      split_ifs at hsome
      injection hsome with h1
      rw [← h1]
      exact FinConfMSOFormula.valid_not (FinConfMSOFormula.valid_and
        ⟨hVar 0 1 (by omega), List.mem_range.mp hi⟩ ⟨hVar 0 1 (by omega), List.mem_range.mp hj⟩)
  · refine ⟨FinConfMSOFormula.valid_and (hG0 2 _ (by omega))
        (FinConfMSOFormula.valid_and (hG1 2 _ (by omega)) (hRight _)), ?_⟩
    apply FinConfMSOFormula.valid_bigAnd
    intro φ hφ
    obtain ⟨p, hp, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨q, hq, hsome⟩ := List.mem_filterMap.mp hφ
    split_ifs at hsome
    injection hsome with h1
    rw [← h1]
    exact FinConfMSOFormula.valid_not (FinConfMSOFormula.valid_and
      ⟨hVar 0 2 (by omega), hzip_lt p hp⟩ ⟨hVar 1 2 (by omega), hzip_lt q hq⟩)
  · refine ⟨FinConfMSOFormula.valid_and (hG0 2 _ (by omega))
        (FinConfMSOFormula.valid_and (hG1 2 _ (by omega)) (hUp _)), ?_⟩
    apply FinConfMSOFormula.valid_bigAnd
    intro φ hφ
    obtain ⟨p, hp, hφ⟩ := List.mem_flatMap.mp hφ
    obtain ⟨q, hq, hsome⟩ := List.mem_filterMap.mp hφ
    split_ifs at hsome
    injection hsome with h1
    rw [← h1]
    exact FinConfMSOFormula.valid_not (FinConfMSOFormula.valid_and
      ⟨hVar 0 2 (by omega), hzip_lt p hp⟩ ⟨hVar 1 2 (by omega), hzip_lt q hq⟩)

private theorem realize_exSON_conf {P : FinTPDS} {n : ℕ} :
    ∀ {m k : ℕ} (φ : FinConfMSOFormula)
      (h : (FinConfMSOFormula.exSON k φ).Valid P.numStates P.numAlpha n m)
      (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf),
      ((FinConfMSOFormula.exSON k φ).toConfMSOFormula P h).Realize xs Xs ↔
        ∃ Ys : Fin k → Set P.toPushdownSystem.Conf,
          (φ.toConfMSOFormula P (FinConfMSOFormula.valid_exSON_iff.mp h)).Realize xs
            (Fin.append Xs Ys)
  | m, 0, φ, h, xs, Xs => by
    simp only [FinConfMSOFormula.exSON]
    constructor
    · intro hr
      refine ⟨Fin.elim0, ?_⟩
      have heq : Fin.append Xs Fin.elim0 = Xs := funext fun i => Fin.append_left Xs Fin.elim0 i
      simpa [heq] using hr
    · rintro ⟨Ys, hr⟩
      have heq : Fin.append Xs Ys = Xs := funext fun i => Fin.append_left Xs Ys i
      simpa [heq] using hr
  | m, k + 1, φ, h, xs, Xs => by
    simp only [FinConfMSOFormula.exSON]
    rw [realize_exSON_conf (m := m) (k := k) φ.exSO h xs Xs]
    have hsnoc_app : ∀ (Ys : Fin k → Set P.toPushdownSystem.Conf) (S : Set P.toPushdownSystem.Conf),
        Fin.snoc (Fin.append Xs Ys) S = Fin.append Xs (Fin.snoc Ys S) := by
      intro Ys S; funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]
        have hlast : (Fin.last (m + k) : Fin (m + (k + 1))) = Fin.natAdd m (Fin.last k) :=
          Fin.ext rfl
        change S = Fin.append Xs (Fin.snoc Ys S) (Fin.last (m + k))
        rw [hlast, Fin.append_right, Fin.snoc_last]
      · intro j
        rw [Fin.snoc_castSucc]
        by_cases hj : j.val < m
        · have h1 : j = Fin.castAdd k ⟨j.val, hj⟩ := Fin.ext rfl
          have h2 : (j.castSucc : Fin (m + (k + 1))) = Fin.castAdd (k + 1) ⟨j.val, hj⟩ :=
            Fin.ext rfl
          rw [h2, Fin.append_left]
          exact (congrArg (Fin.append Xs Ys) h1).trans (Fin.append_left Xs Ys _)
        · have hjlt : j.val < m + k := j.isLt
          have hlt : j.val - m < k := by omega
          have h1 : j = Fin.natAdd m ⟨j.val - m, hlt⟩ := Fin.ext (by simp; omega)
          have h2 : (j.castSucc : Fin (m + (k + 1))) =
              Fin.natAdd m (Fin.castSucc ⟨j.val - m, hlt⟩) := Fin.ext (by simp; omega)
          rw [h2, Fin.append_right, Fin.snoc_castSucc]
          exact (congrArg (Fin.append Xs Ys) h1).trans (Fin.append_right Xs Ys _)
    simp only [FinConfMSOFormula.exSO, FinConfMSOFormula.not,
      FinConfMSOFormula.realize_toConfMSOFormula_imp,
      FinConfMSOFormula.realize_toConfMSOFormula_falsum,
      FinConfMSOFormula.realize_toConfMSOFormula_allSO]
    constructor
    · rintro ⟨Ys, h⟩
      exact Classical.byContradiction fun hne => h fun S hS =>
        hne ⟨Fin.snoc Ys S, hsnoc_app Ys S ▸ hS⟩
    · rintro ⟨Ys, hr⟩
      refine ⟨Fin.init Ys, fun hall => hall (Ys (Fin.last k)) ?_⟩
      rw [hsnoc_app, Fin.snoc_init_self]
      exact hr

private theorem realize_bigOr_conf {P : FinTPDS} {n m : ℕ} {fs : List FinConfMSOFormula}
    (h : (FinConfMSOFormula.bigOr fs).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.bigOr fs).toConfMSOFormula P h).Realize xs Xs ↔
      ∃ φ, ∃ hφ : φ ∈ fs,
        (φ.toConfMSOFormula P (FinConfMSOFormula.valid_bigOr_iff.mp h φ hφ)).Realize xs Xs := by
  induction fs with
  | nil => simp [FinConfMSOFormula.bigOr, FinConfMSOFormula.realize_toConfMSOFormula_falsum]
  | cons φ rest ih =>
    simp only [FinConfMSOFormula.bigOr, List.foldr_cons, FinConfMSOFormula.or,
      FinConfMSOFormula.not, FinConfMSOFormula.realize_toConfMSOFormula_imp,
      FinConfMSOFormula.realize_toConfMSOFormula_falsum]
    have hrest := ih h.2
    simp only [FinConfMSOFormula.bigOr] at hrest
    rw [hrest]
    constructor
    · intro h1
      by_cases hp : (φ.toConfMSOFormula P h.1.1).Realize xs Xs
      · exact ⟨φ, List.mem_cons_self, hp⟩
      · obtain ⟨ψ, hψ, hr⟩ := h1 hp
        exact ⟨ψ, List.mem_cons_of_mem φ hψ, hr⟩
    · rintro ⟨ψ, hψ, hr⟩ hnot
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact False.elim (hnot hr)
      · exact ⟨ψ, hψ', hr⟩

private theorem realize_bigAnd_conf {P : FinTPDS} {n m : ℕ} {fs : List FinConfMSOFormula}
    (h : (FinConfMSOFormula.bigAnd fs).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((FinConfMSOFormula.bigAnd fs).toConfMSOFormula P h).Realize xs Xs ↔
      ∀ φ, ∀ hφ : φ ∈ fs,
        (φ.toConfMSOFormula P (FinConfMSOFormula.valid_bigAnd_iff.mp h φ hφ)).Realize xs Xs := by
  induction fs with
  | nil => simp [FinConfMSOFormula.bigAnd, FinConfMSOFormula.top,
      FinConfMSOFormula.realize_toConfMSOFormula_imp,
      FinConfMSOFormula.realize_toConfMSOFormula_falsum]
  | cons φ rest ih =>
    simp only [FinConfMSOFormula.bigAnd, List.foldr_cons, FinConfMSOFormula.and,
      FinConfMSOFormula.not, FinConfMSOFormula.realize_toConfMSOFormula_imp,
      FinConfMSOFormula.realize_toConfMSOFormula_falsum]
    have hrest := ih h.1.2.1
    simp only [FinConfMSOFormula.bigAnd] at hrest
    constructor
    · intro h1 ψ hψ
      have hpair : (φ.toConfMSOFormula P h.1.1).Realize xs Xs ∧
          ((rest.foldr FinConfMSOFormula.and FinConfMSOFormula.top).toConfMSOFormula P
            h.1.2.1).Realize xs Xs := by tauto
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact hpair.1
      · exact hrest.mp hpair.2 ψ hψ'
    · intro hall
      have h1 := hall φ (List.mem_cons_self)
      have h2 := hrest.mpr (fun ψ hψ => hall ψ (List.mem_cons_of_mem φ hψ))
      tauto

private theorem eval_gridOrigin {n : ℕ}
    (h : FinConfMSOFormula.gridOrigin.Valid msoTPDS.numStates msoTPDS.numAlpha n)
    (xs : Fin n → msoTPDS.toPushdownSystem.Conf) :
    (FinConfMSOFormula.gridOrigin.toConfMSOTerm msoTPDS h).eval xs = msoGridNode 0 0 := rfl

private theorem eval_gridEx {n : ℕ}
    (h : FinConfMSOFormula.gridEx.Valid msoTPDS.numStates msoTPDS.numAlpha n)
    (xs : Fin n → msoTPDS.toPushdownSystem.Conf) :
    (FinConfMSOFormula.gridEx.toConfMSOTerm msoTPDS h).eval xs = msoGridNode 1 0 := rfl

private theorem eval_gridEy {n : ℕ}
    (h : FinConfMSOFormula.gridEy.Valid msoTPDS.numStates msoTPDS.numAlpha n)
    (xs : Fin n → msoTPDS.toPushdownSystem.Conf) :
    (FinConfMSOFormula.gridEy.toConfMSOTerm msoTPDS h).eval xs = msoGridNode 0 1 := rfl

private theorem eval_var0_snoc1
    (h : (ConfFOTerm.var 0).Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1))
    (c : msoTPDS.toPushdownSystem.Conf) :
    ((ConfFOTerm.var 0).toConfMSOTerm msoTPDS h).eval (Fin.snoc Fin.elim0 c) = c := rfl

private theorem eval_var0_snoc2
    (h : (ConfFOTerm.var 0).Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1))
    (c₁ c₂ : msoTPDS.toPushdownSystem.Conf) :
    ((ConfFOTerm.var 0).toConfMSOTerm msoTPDS h).eval
      (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) = c₁ := rfl

private theorem eval_var1_snoc2
    (h : (ConfFOTerm.var 1).Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1))
    (c₁ c₂ : msoTPDS.toPushdownSystem.Conf) :
    ((ConfFOTerm.var 1).toConfMSOTerm msoTPDS h).eval
      (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) = c₂ := rfl

private theorem eval_var0_snoc3
    (h : (ConfFOTerm.var 0).Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1 + 1))
    (c₁ c₂ c₃ : msoTPDS.toPushdownSystem.Conf) :
    ((ConfFOTerm.var 0).toConfMSOTerm msoTPDS h).eval
      (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) c₃) = c₁ := rfl

private theorem eval_var1_snoc3
    (h : (ConfFOTerm.var 1).Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1 + 1))
    (c₁ c₂ c₃ : msoTPDS.toPushdownSystem.Conf) :
    ((ConfFOTerm.var 1).toConfMSOTerm msoTPDS h).eval
      (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) c₃) = c₂ := rfl

private theorem eval_var2_snoc3
    (h : (ConfFOTerm.var 2).Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1 + 1))
    (c₁ c₂ c₃ : msoTPDS.toPushdownSystem.Conf) :
    ((ConfFOTerm.var 2).toConfMSOTerm msoTPDS h).eval
      (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) c₃) = c₃ := rfl

private theorem valid_not_body {NQ S n m : ℕ} {φ : FinConfMSOFormula}
    (h : φ.not.Valid NQ S n m) : φ.Valid NQ S n m := h.1

private theorem valid_and_left {NQ S n m : ℕ} {φ ψ : FinConfMSOFormula}
    (h : (φ.and ψ).Valid NQ S n m) : φ.Valid NQ S n m := h.1.1

private theorem valid_and_right {NQ S n m : ℕ} {φ ψ : FinConfMSOFormula}
    (h : (φ.and ψ).Valid NQ S n m) : ψ.Valid NQ S n m := h.1.2.1

private theorem valid_exFO_body {NQ S n m : ℕ} {φ : FinConfMSOFormula}
    (h : φ.exFO.Valid NQ S n m) : φ.Valid NQ S (n + 1) m := h.1.1

private theorem realize_not_conf {P : FinTPDS} {n m : ℕ} {φ : FinConfMSOFormula}
    (h : φ.not.Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    (φ.not.toConfMSOFormula P h).Realize xs Xs ↔
      ¬ (φ.toConfMSOFormula P (valid_not_body h)).Realize xs Xs :=
  Iff.rfl

private theorem realize_and_conf {P : FinTPDS} {n m : ℕ} {φ ψ : FinConfMSOFormula}
    (h : (φ.and ψ).Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    ((φ.and ψ).toConfMSOFormula P h).Realize xs Xs ↔
      (φ.toConfMSOFormula P (valid_and_left h)).Realize xs Xs ∧
        (ψ.toConfMSOFormula P (valid_and_right h)).Realize xs Xs := by
  simp only [FinConfMSOFormula.and, FinConfMSOFormula.not,
    FinConfMSOFormula.realize_toConfMSOFormula_imp,
    FinConfMSOFormula.realize_toConfMSOFormula_falsum]
  tauto

private theorem realize_exFO_conf {P : FinTPDS} {n m : ℕ} {φ : FinConfMSOFormula}
    (h : φ.exFO.Valid P.numStates P.numAlpha n m)
    (xs : Fin n → P.toPushdownSystem.Conf) (Xs : Fin m → Set P.toPushdownSystem.Conf) :
    (φ.exFO.toConfMSOFormula P h).Realize xs Xs ↔
      ∃ c : P.toPushdownSystem.Conf,
        (φ.toConfMSOFormula P (valid_exFO_body h)).Realize (Fin.snoc xs c) Xs := by
  simp only [FinConfMSOFormula.exFO, FinConfMSOFormula.not,
    FinConfMSOFormula.realize_toConfMSOFormula_imp,
    FinConfMSOFormula.realize_toConfMSOFormula_falsum,
    FinConfMSOFormula.realize_toConfMSOFormula_allFO]
  exact ⟨fun h => Classical.byContradiction fun hne => h fun c hc => hne ⟨c, hc⟩,
    fun ⟨c, hc⟩ hall => hall c hc⟩

private theorem valid_gridPred0_1 (m : ℕ) :
    FinConfMSOFormula.gridPred0.Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1) m := by
  simp [FinConfMSOFormula.gridPred0, FinConfMSOFormula.gridOrigin,
    FinConfMSOFormula.valid_reach, ConfFOTerm.valid_const, ConfFOTerm.valid_var,
    msoTPDS_numStates, msoTPDS_numAlpha]

private theorem realize_gridPred0_snoc1 {m : ℕ}
    (h : FinConfMSOFormula.gridPred0.Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1) m)
    (c : msoTPDS.toPushdownSystem.Conf) (Xs : Fin m → Set msoTPDS.toPushdownSystem.Conf) :
    (FinConfMSOFormula.gridPred0.toConfMSOFormula msoTPDS h).Realize (Fin.snoc Fin.elim0 c) Xs ↔
      msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) c := by
  simp only [FinConfMSOFormula.gridPred0, FinConfMSOFormula.realize_toConfMSOFormula_reach,
    eval_gridOrigin, eval_var0_snoc1]

private theorem realize_gridPred0_snoc2 {m : ℕ}
    (h : FinConfMSOFormula.gridPred0.Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1) m)
    (c₁ c₂ : msoTPDS.toPushdownSystem.Conf) (Xs : Fin m → Set msoTPDS.toPushdownSystem.Conf) :
    (FinConfMSOFormula.gridPred0.toConfMSOFormula msoTPDS h).Realize
        (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) Xs ↔
      msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) c₁ := by
  simp only [FinConfMSOFormula.gridPred0, FinConfMSOFormula.realize_toConfMSOFormula_reach,
    eval_gridOrigin, eval_var0_snoc2]

private theorem realize_gridPred1_snoc2 {m : ℕ}
    (h : FinConfMSOFormula.gridPred1.Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1) m)
    (c₁ c₂ : msoTPDS.toPushdownSystem.Conf) (Xs : Fin m → Set msoTPDS.toPushdownSystem.Conf) :
    (FinConfMSOFormula.gridPred1.toConfMSOFormula msoTPDS h).Realize
        (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) Xs ↔
      msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) c₂ := by
  simp only [FinConfMSOFormula.gridPred1, FinConfMSOFormula.realize_toConfMSOFormula_reach,
    eval_gridOrigin, eval_var1_snoc2]

private theorem realize_rightEdge_snoc2 {m : ℕ}
    (h : FinConfMSOFormula.rightEdge.Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1) m)
    (c₁ c₂ : msoTPDS.toPushdownSystem.Conf) (Xs : Fin m → Set msoTPDS.toPushdownSystem.Conf) :
    (FinConfMSOFormula.rightEdge.toConfMSOFormula msoTPDS h).Realize
        (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) Xs ↔
      msoTPDS.toPushdownSystem.Step c₁ c₂ ∧
        ∃ u : msoTPDS.toPushdownSystem.Conf,
          msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) u ∧
          ¬ msoTPDS.toPushdownSystem.Reach (msoGridNode 0 1) u ∧
          msoTPDS.toPushdownSystem.Reach u c₂ ∧
          ¬ msoTPDS.toPushdownSystem.Reach u c₁ := by
  simp only [FinConfMSOFormula.rightEdge, realize_and_conf, realize_exFO_conf, realize_not_conf,
    FinConfMSOFormula.realize_toConfMSOFormula_step,
    FinConfMSOFormula.realize_toConfMSOFormula_reach,
    eval_gridOrigin, eval_gridEy, eval_var0_snoc2, eval_var1_snoc2,
    eval_var0_snoc3, eval_var1_snoc3, eval_var2_snoc3]

private theorem realize_upEdge_snoc2 {m : ℕ}
    (h : FinConfMSOFormula.upEdge.Valid msoTPDS.numStates msoTPDS.numAlpha (0 + 1 + 1) m)
    (c₁ c₂ : msoTPDS.toPushdownSystem.Conf) (Xs : Fin m → Set msoTPDS.toPushdownSystem.Conf) :
    (FinConfMSOFormula.upEdge.toConfMSOFormula msoTPDS h).Realize
        (Fin.snoc (Fin.snoc Fin.elim0 c₁) c₂) Xs ↔
      msoTPDS.toPushdownSystem.Step c₁ c₂ ∧
        ∃ u : msoTPDS.toPushdownSystem.Conf,
          msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) u ∧
          ¬ msoTPDS.toPushdownSystem.Reach (msoGridNode 1 0) u ∧
          msoTPDS.toPushdownSystem.Reach u c₂ ∧
          ¬ msoTPDS.toPushdownSystem.Reach u c₁ := by
  simp only [FinConfMSOFormula.upEdge, realize_and_conf, realize_exFO_conf, realize_not_conf,
    FinConfMSOFormula.realize_toConfMSOFormula_step,
    FinConfMSOFormula.realize_toConfMSOFormula_reach,
    eval_gridOrigin, eval_gridEx, eval_var0_snoc2, eval_var1_snoc2,
    eval_var0_snoc3, eval_var1_snoc3, eval_var2_snoc3]

/-- Exact semantic equivalence: `wangSentence I` holds in `ConfGraph(msoTPDS)` if and only if
`Cslib.WangTile.TilesQuadrant I`. -/
theorem realize_wangSentence_conf_iff (I : SeededInstance) :
    ((FinConfMSOFormula.wangSentence I).toConfMSOFormula msoTPDS
      (FinConfMSOFormula.wangSentence_valid I)).Realize Fin.elim0 Fin.elim0 ↔
      TilesQuadrant I := by
  have hzip_get : ∀ p ∈ I.tiles.zipIdx, ∃ h : p.2 < I.tiles.length, I.tiles[p.2]'h = p.1 := by
    intro p hp
    have h1 := List.mem_zipIdx hp
    exact ⟨by simpa using h1.2.1, h1.2.2.symm⟩
  have hzip_mem : ∀ (i : ℕ) (hi : i < I.tiles.length), (I.tiles[i]'hi, i) ∈ I.tiles.zipIdx := by
    intro i hi
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp⟩
  simp only [FinConfMSOFormula.wangSentence]
  rw [realize_exSON_conf]
  have happ : ∀ (Ys : Fin I.tiles.length → Set msoTPDS.toPushdownSystem.Conf),
      Fin.append (Fin.elim0 : Fin 0 → Set msoTPDS.toPushdownSystem.Conf) Ys =
        fun i : Fin (0 + I.tiles.length) => Ys ⟨i.val, by simpa using i.isLt⟩ := by
    intro Ys; funext i
    have hi : i = Fin.natAdd 0 ⟨i.val, by simpa using i.isLt⟩ := Fin.ext (by simp)
    rw [hi, Fin.append_right]
    simp
  constructor
  · rintro ⟨Ys, hY⟩
    simp only [realize_and_conf] at hY
    rcases hY with ⟨hs, hu, hh, hv⟩
    have hSeed : ∃ i : Fin I.tiles.length, I.tiles[i.val] = I.seed ∧ msoGridNode 0 0 ∈ Ys i := by
      rw [realize_bigOr_conf] at hs
      obtain ⟨φ, hφ, hr⟩ := hs
      obtain ⟨p, hp, hsome⟩ := List.mem_filterMap.mp hφ
      split_ifs at hsome with hpeq
      injection hsome with h1
      subst h1
      obtain ⟨hlt, hget⟩ := hzip_get p hp
      have hpeq' : p.1 = I.seed := by simpa using hpeq
      refine ⟨⟨p.2, hlt⟩, hget.trans hpeq', ?_⟩
      simpa [FinConfMSOFormula.realize_toConfMSOFormula_mem, eval_gridOrigin, happ] using hr
    simp only [FinConfMSOFormula.realize_toConfMSOFormula_allFO,
      FinConfMSOFormula.realize_toConfMSOFormula_imp, realize_and_conf] at hu hh hv
    have hCover : ∀ x y : ℕ, ∃ i : Fin I.tiles.length, msoGridNode x y ∈ Ys i := by
      intro x y
      have hgr : (FinConfMSOFormula.gridPred0.toConfMSOFormula msoTPDS
          (valid_gridPred0_1 (0 + I.tiles.length))).Realize
          (Fin.snoc Fin.elim0 (msoGridNode x y)) (Fin.append Fin.elim0 Ys) :=
        (realize_gridPred0_snoc1 _ _ _).mpr
          ((msoTPDS_mem_grid_iff (msoGridNode x y)).mpr ⟨x, y, rfl⟩)
      have hxy := (hu (msoGridNode x y) hgr).1
      rw [realize_bigOr_conf] at hxy
      obtain ⟨φ, hφ, hr⟩ := hxy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
      refine ⟨⟨i, List.mem_range.mp hi⟩, ?_⟩
      simpa [FinConfMSOFormula.realize_toConfMSOFormula_mem, eval_var0_snoc1, happ] using hr
    have hDisj : ∀ (x y : ℕ) (i j : Fin I.tiles.length),
        msoGridNode x y ∈ Ys i → msoGridNode x y ∈ Ys j → i = j := by
      intro x y i j hi hj
      by_contra hne
      have hgr : (FinConfMSOFormula.gridPred0.toConfMSOFormula msoTPDS
          (valid_gridPred0_1 (0 + I.tiles.length))).Realize
          (Fin.snoc Fin.elim0 (msoGridNode x y)) (Fin.append Fin.elim0 Ys) :=
        (realize_gridPred0_snoc1 _ _ _).mpr
          ((msoTPDS_mem_grid_iff (msoGridNode x y)).mpr ⟨x, y, rfl⟩)
      have hxy := (hu (msoGridNode x y) hgr).2
      rw [realize_bigAnd_conf] at hxy
      have hlt_cases : i.val < j.val ∨ j.val < i.val := by omega
      rcases hlt_cases with hij | hji
      · have hnot := hxy (((FinConfMSOFormula.mem (.var 0) i.val).and
            (.mem (.var 0) j.val)).not)
          (List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt,
            List.mem_filterMap.mpr ⟨j.val, List.mem_range.mpr j.isLt, by simp [hij]⟩⟩)
        simp only [realize_not_conf, realize_and_conf,
          FinConfMSOFormula.realize_toConfMSOFormula_mem, eval_var0_snoc1, happ] at hnot
        exact hnot ⟨hi, hj⟩
      · have hnot := hxy (((FinConfMSOFormula.mem (.var 0) j.val).and
            (.mem (.var 0) i.val)).not)
          (List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt,
            List.mem_filterMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, by simp [hji]⟩⟩)
        simp only [realize_not_conf, realize_and_conf,
          FinConfMSOFormula.realize_toConfMSOFormula_mem, eval_var0_snoc1, happ] at hnot
        exact hnot ⟨hj, hi⟩
    have hHoriz : ∀ (x y : ℕ) (i j : Fin I.tiles.length),
        msoGridNode x y ∈ Ys i → msoGridNode (x + 1) y ∈ Ys j →
          I.tiles[i.val].right = I.tiles[j.val].left := by
      intro x y i j hi hj
      by_contra hne
      have h1 : msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) (msoGridNode x y) :=
        (msoTPDS_mem_grid_iff _).mpr ⟨x, y, rfl⟩
      have h2 : msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) (msoGridNode (x + 1) y) :=
        (msoTPDS_mem_grid_iff _).mpr ⟨x + 1, y, rfl⟩
      have h3 := (msoTPDS_right_iff x y (x + 1) y).mpr ⟨rfl, rfl⟩
      have hbad := hh (msoGridNode x y) (msoGridNode (x + 1) y) (by
        rw [realize_gridPred0_snoc2, realize_gridPred1_snoc2, realize_rightEdge_snoc2]
        exact ⟨h1, h2, h3⟩)
      rw [realize_bigAnd_conf] at hbad
      have hne_b : (I.tiles[i.val].right != I.tiles[j.val].left) = true := bne_iff_ne.mpr hne
      have hnot := hbad (((FinConfMSOFormula.mem (.var 0) i.val).and
          (.mem (.var 1) j.val)).not)
        (List.mem_flatMap.mpr ⟨(I.tiles[i.val], i.val), hzip_mem i.val i.isLt,
          List.mem_filterMap.mpr ⟨(I.tiles[j.val], j.val), hzip_mem j.val j.isLt,
            by simp [hne_b]⟩⟩)
      simp only [realize_not_conf, realize_and_conf,
        FinConfMSOFormula.realize_toConfMSOFormula_mem,
        eval_var0_snoc2, eval_var1_snoc2, happ] at hnot
      exact hnot ⟨hi, hj⟩
    have hVert : ∀ (x y : ℕ) (i j : Fin I.tiles.length),
        msoGridNode x y ∈ Ys i → msoGridNode x (y + 1) ∈ Ys j →
          I.tiles[i.val].top = I.tiles[j.val].bottom := by
      intro x y i j hi hj
      by_contra hne
      have h1 : msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) (msoGridNode x y) :=
        (msoTPDS_mem_grid_iff _).mpr ⟨x, y, rfl⟩
      have h2 : msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) (msoGridNode x (y + 1)) :=
        (msoTPDS_mem_grid_iff _).mpr ⟨x, y + 1, rfl⟩
      have h3 := (msoTPDS_up_iff x y x (y + 1)).mpr ⟨rfl, rfl⟩
      have hbad := hv (msoGridNode x y) (msoGridNode x (y + 1)) (by
        rw [realize_gridPred0_snoc2, realize_gridPred1_snoc2, realize_upEdge_snoc2]
        exact ⟨h1, h2, h3⟩)
      rw [realize_bigAnd_conf] at hbad
      have hne_b : (I.tiles[i.val].top != I.tiles[j.val].bottom) = true := bne_iff_ne.mpr hne
      have hnot := hbad (((FinConfMSOFormula.mem (.var 0) i.val).and
          (.mem (.var 1) j.val)).not)
        (List.mem_flatMap.mpr ⟨(I.tiles[i.val], i.val), hzip_mem i.val i.isLt,
          List.mem_filterMap.mpr ⟨(I.tiles[j.val], j.val), hzip_mem j.val j.isLt,
            by simp [hne_b]⟩⟩)
      simp only [realize_not_conf, realize_and_conf,
        FinConfMSOFormula.realize_toConfMSOFormula_mem,
        eval_var0_snoc2, eval_var1_snoc2, happ] at hnot
      exact hnot ⟨hi, hj⟩
    choose idx hidx using hCover
    refine ⟨fun x y => I.tiles[(idx x y).val], ?_, fun x y => ⟨List.getElem_mem _, ?_, ?_⟩⟩
    · obtain ⟨i₀, hi₀_seed, hi₀_mem⟩ := hSeed
      have heq := hDisj 0 0 (idx 0 0) i₀ (hidx 0 0) hi₀_mem
      exact (congrArg (fun k : Fin I.tiles.length => I.tiles[k.val]) heq).trans hi₀_seed
    · exact hHoriz x y (idx x y) (idx (x + 1) y) (hidx x y) (hidx (x + 1) y)
    · exact hVert x y (idx x y) (idx x (y + 1)) (hidx x y) (hidx x (y + 1))
  · rintro ⟨f, hf0, hft⟩
    let Ys : Fin I.tiles.length → Set msoTPDS.toPushdownSystem.Conf := fun i =>
      { c | ∃ x y : ℕ, c = msoGridNode x y ∧ I.tiles.idxOf (f x y) = i.val }
    refine ⟨Ys, ?_⟩
    simp only [realize_and_conf, FinConfMSOFormula.realize_toConfMSOFormula_allFO,
      FinConfMSOFormula.realize_toConfMSOFormula_imp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [realize_bigOr_conf]
      have h0mem : f 0 0 ∈ I.tiles := (hft 0 0).1
      have hlt : I.tiles.idxOf (f 0 0) < I.tiles.length := List.idxOf_lt_length_iff.mpr h0mem
      have hget : I.tiles[I.tiles.idxOf (f 0 0)]'hlt = I.seed := by
        rw [List.getElem_idxOf hlt, hf0]
      refine ⟨.mem FinConfMSOFormula.gridOrigin (I.tiles.idxOf (f 0 0)),
        List.mem_filterMap.mpr ⟨(I.seed, I.tiles.idxOf (f 0 0)),
          hget ▸ hzip_mem _ hlt, by simp⟩, ?_⟩
      simp only [FinConfMSOFormula.realize_toConfMSOFormula_mem,
        eval_gridOrigin, happ, Ys, Set.mem_ofPred_eq]
      exact ⟨0, 0, rfl, rfl⟩
    · intro c hgr
      have hc : msoTPDS.toPushdownSystem.Reach (msoGridNode 0 0) c :=
        (realize_gridPred0_snoc1 _ _ _).mp hgr
      obtain ⟨x, y, rfl⟩ := (msoTPDS_mem_grid_iff c).mp hc
      constructor
      · rw [realize_bigOr_conf]
        have hlt : I.tiles.idxOf (f x y) < I.tiles.length :=
          List.idxOf_lt_length_iff.mpr (hft x y).1
        refine ⟨.mem (.var 0) (I.tiles.idxOf (f x y)),
          List.mem_map.mpr ⟨I.tiles.idxOf (f x y), List.mem_range.mpr hlt, rfl⟩, ?_⟩
        simp only [FinConfMSOFormula.realize_toConfMSOFormula_mem,
          eval_var0_snoc1, happ, Ys, Set.mem_ofPred_eq]
        exact ⟨x, y, rfl, rfl⟩
      · rw [realize_bigAnd_conf]
        intro φ hφ
        obtain ⟨i, hi, hφ⟩ := List.mem_flatMap.mp hφ
        obtain ⟨j, hj, hsome⟩ := List.mem_filterMap.mp hφ
        split_ifs at hsome with hij
        injection hsome with h1
        subst h1
        simp only [realize_not_conf, realize_and_conf,
          FinConfMSOFormula.realize_toConfMSOFormula_mem,
          eval_var0_snoc1, happ, Ys, Set.mem_ofPred_eq]
        rintro ⟨⟨x₁, y₁, h1, hi1⟩, ⟨x₂, y₂, h2, hj2⟩⟩
        obtain ⟨rfl, rfl⟩ := msoGridNode_injective h1
        obtain ⟨rfl, rfl⟩ := msoGridNode_injective h2
        omega
    · intro c₁ c₂ hprem
      rw [realize_gridPred0_snoc2, realize_gridPred1_snoc2, realize_rightEdge_snoc2] at hprem
      rcases hprem with ⟨hc1, hc2, hright⟩
      obtain ⟨x, y, rfl⟩ := (msoTPDS_mem_grid_iff c₁).mp hc1
      obtain ⟨x', y', rfl⟩ := (msoTPDS_mem_grid_iff c₂).mp hc2
      obtain ⟨hx, hy⟩ := (msoTPDS_right_iff x y x' y').mp hright
      rw [hx, hy]
      rw [realize_bigAnd_conf]
      intro φ hφ
      obtain ⟨p, hp, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨q, hq, hsome⟩ := List.mem_filterMap.mp hφ
      split_ifs at hsome with hne
      injection hsome with h1
      subst h1
      simp only [realize_not_conf, realize_and_conf,
        FinConfMSOFormula.realize_toConfMSOFormula_mem,
        eval_var0_snoc2, eval_var1_snoc2, happ, Ys, Set.mem_ofPred_eq]
      rintro ⟨⟨x₁, y₁, h1, hp1⟩, ⟨x₂, y₂, h2, hq2⟩⟩
      obtain ⟨rfl, rfl⟩ := msoGridNode_injective h1
      obtain ⟨rfl, rfl⟩ := msoGridNode_injective h2
      obtain ⟨hltp, hgetp⟩ := hzip_get p hp
      obtain ⟨hltq, hgetq⟩ := hzip_get q hq
      have hp_eq : p.1 = f x y := by
        rw [← hgetp]; simpa [hp1] using List.getElem_idxOf (xs := I.tiles) (x := f x y) (by omega)
      have hq_eq : q.1 = f (x + 1) y := by
        rw [← hgetq]
        simpa [hq2] using List.getElem_idxOf (xs := I.tiles) (x := f (x + 1) y) (by omega)
      have hmatch := (hft x y).2.1
      rw [← hp_eq, ← hq_eq] at hmatch
      simp [hmatch] at hne
    · intro c₁ c₂ hprem
      rw [realize_gridPred0_snoc2, realize_gridPred1_snoc2, realize_upEdge_snoc2] at hprem
      rcases hprem with ⟨hc1, hc2, hup⟩
      obtain ⟨x, y, rfl⟩ := (msoTPDS_mem_grid_iff c₁).mp hc1
      obtain ⟨x', y', rfl⟩ := (msoTPDS_mem_grid_iff c₂).mp hc2
      obtain ⟨hx, hy⟩ := (msoTPDS_up_iff x y x' y').mp hup
      rw [hx, hy]
      rw [realize_bigAnd_conf]
      intro φ hφ
      obtain ⟨p, hp, hφ⟩ := List.mem_flatMap.mp hφ
      obtain ⟨q, hq, hsome⟩ := List.mem_filterMap.mp hφ
      split_ifs at hsome with hne
      injection hsome with h1
      subst h1
      simp only [realize_not_conf, realize_and_conf,
        FinConfMSOFormula.realize_toConfMSOFormula_mem,
        eval_var0_snoc2, eval_var1_snoc2, happ, Ys, Set.mem_ofPred_eq]
      rintro ⟨⟨x₁, y₁, h1, hp1⟩, ⟨x₂, y₂, h2, hq2⟩⟩
      obtain ⟨rfl, rfl⟩ := msoGridNode_injective h1
      obtain ⟨rfl, rfl⟩ := msoGridNode_injective h2
      obtain ⟨hltp, hgetp⟩ := hzip_get p hp
      obtain ⟨hltq, hgetq⟩ := hzip_get q hq
      have hp_eq : p.1 = f x y := by
        rw [← hgetp]; simpa [hp1] using List.getElem_idxOf (xs := I.tiles) (x := f x y) (by omega)
      have hq_eq : q.1 = f x (y + 1) := by
        rw [← hgetq]
        simpa [hq2] using List.getElem_idxOf (xs := I.tiles) (x := f x (y + 1)) (by omega)
      have hmatch := (hft x y).2.2
      rw [← hp_eq, ← hq_eq] at hmatch
      simp [hmatch] at hne

/-! ### Primitive Recursiveness of `wangSentence` and Undecidability of MSO Theory (`E-MSO`) -/

private theorem primrec_conf_not : Primrec FinConfMSOFormula.not :=
  FinConfMSOFormula.primrec_imp.comp Primrec.id (Primrec.const FinConfMSOFormula.falsum)

private theorem primrec_conf_and : Primrec₂ FinConfMSOFormula.and :=
  (primrec_conf_not.comp
    (FinConfMSOFormula.primrec_imp.comp Primrec.fst (primrec_conf_not.comp Primrec.snd))).to₂

private theorem primrec_conf_or : Primrec₂ FinConfMSOFormula.or :=
  (FinConfMSOFormula.primrec_imp.comp (primrec_conf_not.comp Primrec.fst) Primrec.snd).to₂

private theorem primrec_conf_exSO : Primrec FinConfMSOFormula.exSO :=
  primrec_conf_not.comp (FinConfMSOFormula.primrec_allSO.comp primrec_conf_not)

private theorem primrec_conf_exSON : Primrec₂ FinConfMSOFormula.exSON := by
  have hrev : Primrec₂ fun (φ : FinConfMSOFormula) (k : ℕ) => FinConfMSOFormula.exSON k φ := by
    refine (Primrec.nat_rec (Primrec.id (α := FinConfMSOFormula))
      (primrec_conf_exSO.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
    intro φ k
    induction k generalizing φ with
    | zero => rfl
    | succ k ih =>
      have hstep : ∀ n (ψ : FinConfMSOFormula),
          FinConfMSOFormula.exSON n ψ.exSO = (FinConfMSOFormula.exSON n ψ).exSO := by
        intro n
        induction n with
        | zero => intro ψ; rfl
        | succ m ihm => intro ψ; exact ihm ψ.exSO
      simpa [FinConfMSOFormula.exSON, hstep] using congrArg FinConfMSOFormula.exSO (ih φ)
  exact (hrev.comp Primrec.snd Primrec.fst).to₂

private theorem primrec_conf_bigOr : Primrec FinConfMSOFormula.bigOr := by
  have h : Primrec fun l : List FinConfMSOFormula =>
      l.reverse.foldl (fun acc φ => φ.or acc) .falsum :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const .falsum)
      (primrec_conf_or.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  exact h.of_eq fun l => by
    simp [FinConfMSOFormula.bigOr, List.foldl_reverse]

private theorem primrec_conf_bigAnd : Primrec FinConfMSOFormula.bigAnd := by
  have h : Primrec fun l : List FinConfMSOFormula =>
      l.reverse.foldl (fun acc φ => φ.and acc) FinConfMSOFormula.top :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const FinConfMSOFormula.top)
      (primrec_conf_and.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  exact h.of_eq fun l => by
    simp [FinConfMSOFormula.bigAnd, List.foldl_reverse]

private theorem primrec_list_flatMap_mso {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → List γ} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun a => (l a).flatMap (f a) := by
  have h : Primrec fun a =>
      (l a).foldr (fun b acc => f a b ++ acc) ([] : List γ) :=
    Primrec.list_foldr hl (Primrec.const [])
      (Primrec.list_append.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, ih]

private theorem primrec_list_filterMap_gen {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → Option γ} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun a => (l a).filterMap (f a) :=
  Primrec.listFilterMap hl hf

theorem primrec_wangSentence_conf : Primrec FinConfMSOFormula.wangSentence := by
  have htiles : Primrec SeededInstance.tiles := SeededInstance.primrec_tiles
  have hseed : Primrec SeededInstance.seed := SeededInstance.primrec_seed
  have hk : Primrec fun I : SeededInstance => I.tiles.length := Primrec.list_length.comp htiles
  have hzip : Primrec fun I : SeededInstance => I.tiles.zipIdx := primrec_list_zipIdx htiles
  have hSeed : Primrec fun I : SeededInstance =>
      FinConfMSOFormula.bigOr (I.tiles.zipIdx.filterMap fun p =>
        if p.1 == I.seed then some (.mem FinConfMSOFormula.gridOrigin p.2) else none) := by
    refine primrec_conf_bigOr.comp (primrec_list_filterMap_gen hzip ?_)
    unfold Primrec₂
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (hseed.comp Primrec.fst))
      (Primrec.option_some.comp
        (FinConfMSOFormula.primrec_mem.comp (Primrec.const FinConfMSOFormula.gridOrigin)
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.const none) |>.of_eq fun ⟨I, p⟩ => by simp
  have hCover : Primrec fun I : SeededInstance =>
      FinConfMSOFormula.bigOr ((List.range I.tiles.length).map fun i => .mem (.var 0) i) :=
    primrec_conf_bigOr.comp
      (Primrec.list_map (Primrec.list_range.comp hk)
        (FinConfMSOFormula.primrec_mem.comp (Primrec.const (.var 0)) Primrec.snd).to₂)
  have hDisj : Primrec fun I : SeededInstance =>
      FinConfMSOFormula.bigAnd ((List.range I.tiles.length).flatMap fun i =>
        (List.range I.tiles.length).filterMap fun j =>
          if i < j then some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) i)
            (.mem (.var 0) j))) else none) := by
    refine primrec_conf_bigAnd.comp (primrec_list_flatMap_mso (Primrec.list_range.comp hk) ?_)
    unfold Primrec₂
    refine primrec_list_filterMap_gen (Primrec.list_range.comp (hk.comp Primrec.fst)) ?_
    unfold Primrec₂
    exact Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.option_some.comp
        (primrec_conf_not.comp
          (primrec_conf_and.comp
            (FinConfMSOFormula.primrec_mem.comp (Primrec.const (ConfFOTerm.var 0))
              (Primrec.snd.comp Primrec.fst))
            (FinConfMSOFormula.primrec_mem.comp (Primrec.const (ConfFOTerm.var 0)) Primrec.snd))))
      (Primrec.const none)
  have hUniq : Primrec fun I : SeededInstance =>
      FinConfMSOFormula.allFO (FinConfMSOFormula.imp FinConfMSOFormula.gridPred0
        (FinConfMSOFormula.and
          (FinConfMSOFormula.bigOr ((List.range I.tiles.length).map fun i => .mem (.var 0) i))
          (FinConfMSOFormula.bigAnd ((List.range I.tiles.length).flatMap fun i =>
            (List.range I.tiles.length).filterMap fun j =>
              if i < j then some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) i)
                (.mem (.var 0) j))) else none)))) :=
    FinConfMSOFormula.primrec_allFO.comp
      (FinConfMSOFormula.primrec_imp.comp (Primrec.const FinConfMSOFormula.gridPred0)
        (primrec_conf_and.comp hCover hDisj))
  have hHorizInner : Primrec fun I : SeededInstance =>
      FinConfMSOFormula.bigAnd (I.tiles.zipIdx.flatMap fun p =>
        I.tiles.zipIdx.filterMap fun q =>
          if p.1.right != q.1.left then
            some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) p.2)
              (.mem (.var 1) q.2)))
          else none) := by
    refine primrec_conf_bigAnd.comp (primrec_list_flatMap_mso hzip ?_)
    unfold Primrec₂
    refine primrec_list_filterMap_gen (hzip.comp Primrec.fst) ?_
    unfold Primrec₂
    exact Primrec.ite
      (Primrec.eq.comp
        (Cslib.WangTile.primrec_right.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Cslib.WangTile.primrec_left.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const none)
      (Primrec.option_some.comp
        (primrec_conf_not.comp
          (primrec_conf_and.comp
            (FinConfMSOFormula.primrec_mem.comp (Primrec.const (ConfFOTerm.var 0))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (FinConfMSOFormula.primrec_mem.comp (Primrec.const (ConfFOTerm.var 1))
              (Primrec.snd.comp Primrec.snd))))) |>.of_eq fun ⟨⟨I, p⟩, q⟩ => by
      by_cases h : p.1.right = q.1.left <;> simp [h]
  have hVertInner : Primrec fun I : SeededInstance =>
      FinConfMSOFormula.bigAnd (I.tiles.zipIdx.flatMap fun p =>
        I.tiles.zipIdx.filterMap fun q =>
          if p.1.top != q.1.bottom then
            some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) p.2)
              (.mem (.var 1) q.2)))
          else none) := by
    refine primrec_conf_bigAnd.comp (primrec_list_flatMap_mso hzip ?_)
    unfold Primrec₂
    refine primrec_list_filterMap_gen (hzip.comp Primrec.fst) ?_
    unfold Primrec₂
    exact Primrec.ite
      (Primrec.eq.comp
        (Cslib.WangTile.primrec_top.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Cslib.WangTile.primrec_bottom.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const none)
      (Primrec.option_some.comp
        (primrec_conf_not.comp
          (primrec_conf_and.comp
            (FinConfMSOFormula.primrec_mem.comp (Primrec.const (ConfFOTerm.var 0))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (FinConfMSOFormula.primrec_mem.comp (Primrec.const (ConfFOTerm.var 1))
              (Primrec.snd.comp Primrec.snd))))) |>.of_eq fun ⟨⟨I, p⟩, q⟩ => by
      by_cases h : p.1.top = q.1.bottom <;> simp [h]
  have hHoriz : Primrec fun I : SeededInstance =>
      FinConfMSOFormula.allFO (FinConfMSOFormula.allFO
        (FinConfMSOFormula.imp
          (FinConfMSOFormula.and FinConfMSOFormula.gridPred0
            (FinConfMSOFormula.and FinConfMSOFormula.gridPred1 FinConfMSOFormula.rightEdge))
          (FinConfMSOFormula.bigAnd (I.tiles.zipIdx.flatMap fun p =>
            I.tiles.zipIdx.filterMap fun q =>
              if p.1.right != q.1.left then
                some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) p.2)
                  (.mem (.var 1) q.2)))
              else none)))) :=
    FinConfMSOFormula.primrec_allFO.comp (FinConfMSOFormula.primrec_allFO.comp
      (FinConfMSOFormula.primrec_imp.comp
        (Primrec.const (FinConfMSOFormula.and FinConfMSOFormula.gridPred0
          (FinConfMSOFormula.and FinConfMSOFormula.gridPred1 FinConfMSOFormula.rightEdge)))
        hHorizInner))
  have hVert : Primrec fun I : SeededInstance =>
      FinConfMSOFormula.allFO (FinConfMSOFormula.allFO
        (FinConfMSOFormula.imp
          (FinConfMSOFormula.and FinConfMSOFormula.gridPred0
            (FinConfMSOFormula.and FinConfMSOFormula.gridPred1 FinConfMSOFormula.upEdge))
          (FinConfMSOFormula.bigAnd (I.tiles.zipIdx.flatMap fun p =>
            I.tiles.zipIdx.filterMap fun q =>
              if p.1.top != q.1.bottom then
                some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) p.2)
                  (.mem (.var 1) q.2)))
              else none)))) :=
    FinConfMSOFormula.primrec_allFO.comp (FinConfMSOFormula.primrec_allFO.comp
      (FinConfMSOFormula.primrec_imp.comp
        (Primrec.const (FinConfMSOFormula.and FinConfMSOFormula.gridPred0
          (FinConfMSOFormula.and FinConfMSOFormula.gridPred1 FinConfMSOFormula.upEdge)))
        hVertInner))
  exact primrec_conf_exSON.comp hk
    (primrec_conf_and.comp hSeed (primrec_conf_and.comp hUniq (primrec_conf_and.comp hHoriz hVert)))

/-- **Example `E-MSO` (`main.tex` lines 599–614)**: the monadic second-order theory of
`ConfGraph(msoTPDS)` is undecidable (`¬ ComputablePred`), even though `msoTPDS` is a 1-state,
2-letter saturated loop-connected tPDS. -/
theorem example_MSO_not_computablePred_confMSOTheory :
    ¬ ComputablePred fun φ : FinConfMSOFormula =>
      ∃ hφ : φ.Valid msoTPDS.numStates msoTPDS.numAlpha 0 0,
        (φ.toConfMSOFormula msoTPDS hφ).Realize Fin.elim0 Fin.elim0 := by
  intro hdec
  apply not_computablePred_tilesQuadrant
  obtain ⟨inst, hcomp⟩ := hdec
  have hred : ComputablePred fun I : SeededInstance =>
      ∃ hφ : (FinConfMSOFormula.wangSentence I).Valid msoTPDS.numStates msoTPDS.numAlpha 0 0,
        ((FinConfMSOFormula.wangSentence I).toConfMSOFormula msoTPDS hφ).Realize
          Fin.elim0 Fin.elim0 :=
    ⟨fun I => inst (FinConfMSOFormula.wangSentence I), hcomp.comp primrec_wangSentence_conf.to_comp⟩
  refine hred.of_eq fun I => ?_
  rw [← realize_wangSentence_conf_iff I]
  exact ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨FinConfMSOFormula.wangSentence_valid I, hr⟩⟩

/-! ### Undecidability of the MSO Theory of `𝒮(msoTPDS)` -/

/-- Direct translation from `FinConfMSOFormula` to `FinTraceMSOFormula` for any 1-state tPDS
(`Q = Fin 1`), matching `PushdownSystem.translateMSOFormula (Equiv.refl (Fin 1))`. -/
@[expose] def FinConfMSOFormula.toTraceMSO1 : FinConfMSOFormula → FinTraceMSOFormula
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal t₁.toTraceTerm t₂.toTraceTerm
  | .mem t X => .mem t.toTraceTerm X
  | .state p _ => if p == 0 then .imp .falsum .falsum else .falsum
  | .step t₁ t₂ => .step 0 0 t₁.toTraceTerm t₂.toTraceTerm
  | .reach t₁ t₂ => .reach 0 0 t₁.toTraceTerm t₂.toTraceTerm
  | .imp φ ψ => .imp φ.toTraceMSO1 ψ.toTraceMSO1
  | .allFO φ => .allFO φ.toTraceMSO1
  | .allSO φ => .allSO φ.toTraceMSO1

theorem FinConfMSOFormula.valid_toTraceMSO1 {n m : ℕ} {φ : FinConfMSOFormula}
    (h : φ.Valid msoTPDS.numStates msoTPDS.numAlpha n m) :
    φ.toTraceMSO1.Valid msoTPDS.numStates msoTPDS.numAlpha n m := by
  induction φ generalizing n m with
  | falsum => trivial
  | equal t₁ t₂ => exact ⟨ConfFOTerm.valid_toTraceTerm h.1, ConfFOTerm.valid_toTraceTerm h.2⟩
  | mem t X => exact ⟨ConfFOTerm.valid_toTraceTerm h.1, h.2⟩
  | state p t =>
    simp only [toTraceMSO1]
    split_ifs
    · exact ⟨trivial, trivial⟩
    · trivial
  | step t₁ t₂ =>
    exact ⟨by decide, by decide, ConfFOTerm.valid_toTraceTerm h.1, ConfFOTerm.valid_toTraceTerm h.2⟩
  | reach t₁ t₂ =>
    exact ⟨by decide, by decide, ConfFOTerm.valid_toTraceTerm h.1, ConfFOTerm.valid_toTraceTerm h.2⟩
  | imp φ ψ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | allFO φ ih => exact ih h
  | allSO φ ih => exact ih h

private theorem realize_toTraceMSO1 :
    ∀ {n m : ℕ} (φ : FinConfMSOFormula) (hφ : φ.Valid msoTPDS.numStates msoTPDS.numAlpha n m)
      (xs : Fin n → msoTPDS.toPushdownSystem.D.TraceMonoid)
      (Xs : Fin m → Set msoTPDS.toPushdownSystem.Conf),
      (φ.toConfMSOFormula msoTPDS hφ).Realize (fun i => (msoQ, xs i)) Xs ↔
        (φ.toTraceMSO1.toTraceMSOFormula msoTPDS
          (FinConfMSOFormula.valid_toTraceMSO1 hφ)).Realize xs
            (fun j => {t | (msoQ, t) ∈ Xs j}) := by
  have heval : ∀ {n : ℕ} (t : ConfFOTerm) (ht : t.Valid msoTPDS.numStates msoTPDS.numAlpha n)
      (xs : Fin n → msoTPDS.toPushdownSystem.D.TraceMonoid),
      (t.toConfMSOTerm msoTPDS ht).eval (fun i => (msoQ, xs i)) =
        (msoQ, (t.toTraceTerm.toTraceMSOTerm msoTPDS
          (ConfFOTerm.valid_toTraceTerm ht)).eval xs) := by
    intro n t ht xs
    cases t with
    | var i => rfl
    | const p w =>
      have hp : (⟨p, ht.1⟩ : Fin msoTPDS.numStates) = msoQ := eq_msoQ ⟨p, ht.1⟩
      simp only [ConfFOTerm.eval_toConfMSOTerm_const, ConfFOTerm.toTraceTerm_const,
        TraceFOTerm.eval_toTraceMSOTerm_const, hp]
      rfl
  intro n m φ
  induction φ generalizing n m with
  | falsum => intro _ _ _; rfl
  | equal t₁ t₂ =>
    intro h xs Xs
    simp [FinConfMSOFormula.toTraceMSO1, FinConfMSOFormula.realize_toConfMSOFormula_equal,
      FinTraceMSOFormula.realize_toTraceMSOFormula_equal, heval t₁ h.1 xs, heval t₂ h.2 xs]
  | mem t X =>
    intro h xs Xs
    simp [FinConfMSOFormula.toTraceMSO1, FinConfMSOFormula.realize_toConfMSOFormula_mem,
      FinTraceMSOFormula.realize_toTraceMSOFormula_mem, heval t h.1 xs]
  | state p t =>
    intro h xs Xs
    have hp0 : p = 0 := by have := h.1; change p < 1 at this; omega
    subst hp0
    simp only [FinConfMSOFormula.toTraceMSO1, FinConfMSOFormula.realize_toConfMSOFormula_state,
      FinTraceMSOFormula.realize_toTraceMSOFormula_imp,
      FinTraceMSOFormula.realize_toTraceMSOFormula_falsum, beq_self_eq_true, ↓reduceIte]
    rw [heval t h.2 xs]
    have h0 : (⟨0, h.1⟩ : Fin msoTPDS.numStates) = msoQ := eq_msoQ ⟨0, h.1⟩
    simp [h0]
  | step t₁ t₂ =>
    intro h xs Xs
    simp only [FinConfMSOFormula.toTraceMSO1, FinConfMSOFormula.realize_toConfMSOFormula_step,
      FinTraceMSOFormula.realize_toTraceMSOFormula_step, PushdownSystem.mem_stepRel]
    rw [heval t₁ h.1 xs, heval t₂ h.2 xs]
    rfl
  | reach t₁ t₂ =>
    intro h xs Xs
    simp only [FinConfMSOFormula.toTraceMSO1, FinConfMSOFormula.realize_toConfMSOFormula_reach,
      FinTraceMSOFormula.realize_toTraceMSOFormula_reach, PushdownSystem.mem_reachRel]
    rw [heval t₁ h.1 xs, heval t₂ h.2 xs]
    rfl
  | imp φ ψ ih1 ih2 =>
    intro h xs Xs
    simp [FinConfMSOFormula.toTraceMSO1, FinConfMSOFormula.realize_toConfMSOFormula_imp,
      FinTraceMSOFormula.realize_toTraceMSOFormula_imp, ih1 h.1 xs Xs, ih2 h.2 xs Xs]
  | allFO φ ih =>
    intro h xs Xs
    simp only [FinConfMSOFormula.toTraceMSO1, FinConfMSOFormula.realize_toConfMSOFormula_allFO,
      FinTraceMSOFormula.realize_toTraceMSOFormula_allFO]
    constructor
    · intro hall t
      have hsnoc : Fin.snoc (α := fun _ => msoTPDS.toPushdownSystem.Conf)
            (fun i => (msoQ, xs i)) (msoQ, t) =
          fun i => (msoQ, Fin.snoc
            (α := fun _ => msoTPDS.toPushdownSystem.D.TraceMonoid) xs t i) := by
        funext i; refine Fin.lastCases ?_ ?_ i <;> simp
      exact (ih h (Fin.snoc (α := fun _ => msoTPDS.toPushdownSystem.D.TraceMonoid) xs t) Xs).mp
        (hsnoc ▸ hall (msoQ, t))
    · intro hall ⟨p, t⟩
      have hp : p = msoQ := eq_msoQ p
      subst hp
      have hsnoc : Fin.snoc (α := fun _ => msoTPDS.toPushdownSystem.Conf)
            (fun i => (msoQ, xs i)) (msoQ, t) =
          fun i => (msoQ, Fin.snoc
            (α := fun _ => msoTPDS.toPushdownSystem.D.TraceMonoid) xs t i) := by
        funext i; refine Fin.lastCases ?_ ?_ i <;> simp
      exact hsnoc ▸
        (ih h (Fin.snoc (α := fun _ => msoTPDS.toPushdownSystem.D.TraceMonoid) xs t) Xs).mpr
          (hall t)
  | allSO φ ih =>
    intro h xs Xs
    simp only [FinConfMSOFormula.toTraceMSO1, FinConfMSOFormula.realize_toConfMSOFormula_allSO,
      FinTraceMSOFormula.realize_toTraceMSOFormula_allSO]
    constructor
    · intro hall S
      let Sc : Set msoTPDS.toPushdownSystem.Conf := {c | c.2 ∈ S}
      have hS : (fun j => {t | (msoQ, t) ∈
            Fin.snoc (α := fun _ => Set msoTPDS.toPushdownSystem.Conf) Xs Sc j}) =
          Fin.snoc (α := fun _ => Set msoTPDS.toPushdownSystem.D.TraceMonoid)
            (fun j => {t | (msoQ, t) ∈ Xs j}) S := by
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp [Sc]
      exact hS ▸ (ih h xs (Fin.snoc (α := fun _ => Set msoTPDS.toPushdownSystem.Conf) Xs Sc)).mp
        (hall Sc)
    · intro hall Sc
      have hS : (fun j => {t | (msoQ, t) ∈
            Fin.snoc (α := fun _ => Set msoTPDS.toPushdownSystem.Conf) Xs Sc j}) =
          Fin.snoc (α := fun _ => Set msoTPDS.toPushdownSystem.D.TraceMonoid)
            (fun j => {t | (msoQ, t) ∈ Xs j}) {t | (msoQ, t) ∈ Sc} := by
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp
      exact (ih h xs (Fin.snoc (α := fun _ => Set msoTPDS.toPushdownSystem.Conf) Xs Sc)).mpr
        (hS ▸ hall {t | (msoQ, t) ∈ Sc})

private theorem primrec_trace_not : Primrec fun φ : FinTraceMSOFormula =>
    FinTraceMSOFormula.imp φ .falsum :=
  FinTraceMSOFormula.primrec_imp.comp Primrec.id (Primrec.const FinTraceMSOFormula.falsum)

private theorem primrec_trace_and : Primrec₂ fun φ ψ : FinTraceMSOFormula =>
    FinTraceMSOFormula.imp (FinTraceMSOFormula.imp φ (FinTraceMSOFormula.imp ψ .falsum)) .falsum :=
  (primrec_trace_not.comp
    (FinTraceMSOFormula.primrec_imp.comp Primrec.fst (primrec_trace_not.comp Primrec.snd))).to₂

private theorem primrec_trace_or : Primrec₂ fun φ ψ : FinTraceMSOFormula =>
    FinTraceMSOFormula.imp (FinTraceMSOFormula.imp φ .falsum) ψ :=
  (FinTraceMSOFormula.primrec_imp.comp (primrec_trace_not.comp Primrec.fst) Primrec.snd).to₂

private theorem primrec_trace_exSO : Primrec fun φ : FinTraceMSOFormula =>
    FinTraceMSOFormula.imp (FinTraceMSOFormula.allSO (FinTraceMSOFormula.imp φ .falsum)) .falsum :=
  primrec_trace_not.comp (FinTraceMSOFormula.primrec_allSO.comp primrec_trace_not)

private theorem primrec_wangSentence_trace :
    Primrec fun I : SeededInstance => (FinConfMSOFormula.wangSentence I).toTraceMSO1 := by
  let trOr (fs : List FinTraceMSOFormula) : FinTraceMSOFormula :=
    fs.foldr (fun φ ψ => .imp (.imp φ .falsum) ψ) .falsum
  let trAnd (fs : List FinTraceMSOFormula) : FinTraceMSOFormula :=
    fs.foldr (fun φ ψ => .imp (.imp φ (.imp ψ .falsum)) .falsum) (.imp .falsum .falsum)
  let trExSON : ℕ → FinTraceMSOFormula → FinTraceMSOFormula :=
    fun k φ => Nat.rec φ (fun _ acc => .imp (.allSO (.imp acc .falsum)) .falsum) k
  have htrExSON_eq : ∀ k φ,
      (FinConfMSOFormula.exSON k φ).toTraceMSO1 = trExSON k φ.toTraceMSO1 := by
    intro k
    induction k with
    | zero => intro φ; rfl
    | succ k ih =>
      intro φ
      have hstep : ∀ n ψ,
          trExSON n (.imp (.allSO (.imp ψ .falsum)) .falsum) =
            .imp (.allSO (.imp (trExSON n ψ) .falsum)) .falsum := by
        intro n; induction n with
        | zero => intro ψ; rfl
        | succ m ihm =>
          intro ψ
          exact congrArg
            (fun x : FinTraceMSOFormula => FinTraceMSOFormula.imp (.allSO (.imp x .falsum)) .falsum)
            (ihm ψ)
      change (FinConfMSOFormula.exSON k φ.exSO).toTraceMSO1 = _
      rw [ih φ.exSO]
      exact hstep k φ.toTraceMSO1
  have htrOr_eq : ∀ fs : List FinConfMSOFormula,
      (FinConfMSOFormula.bigOr fs).toTraceMSO1 = trOr (fs.map FinConfMSOFormula.toTraceMSO1) := by
    intro fs; induction fs with
    | nil => rfl
    | cons φ rest ih =>
      simp only [FinConfMSOFormula.bigOr, FinConfMSOFormula.or, FinConfMSOFormula.not,
        FinConfMSOFormula.toTraceMSO1, trOr, List.foldr_cons, List.map_cons]
      exact congrArg (fun x => FinTraceMSOFormula.imp (.imp φ.toTraceMSO1 .falsum) x) ih
  have htrAnd_eq : ∀ fs : List FinConfMSOFormula,
      (FinConfMSOFormula.bigAnd fs).toTraceMSO1 = trAnd (fs.map FinConfMSOFormula.toTraceMSO1) := by
    intro fs; induction fs with
    | nil => rfl
    | cons φ rest ih =>
      simp only [FinConfMSOFormula.bigAnd, FinConfMSOFormula.and, FinConfMSOFormula.not,
        FinConfMSOFormula.toTraceMSO1, trAnd, List.foldr_cons, List.map_cons]
      exact congrArg
        (fun x => FinTraceMSOFormula.imp (.imp φ.toTraceMSO1 (.imp x .falsum)) .falsum) ih
  have htrOr_prim : Primrec trOr := by
    have h : Primrec fun l : List FinTraceMSOFormula =>
        l.reverse.foldl (fun acc φ => FinTraceMSOFormula.imp (.imp φ .falsum) acc)
          FinTraceMSOFormula.falsum :=
      Primrec.list_foldl Primrec.list_reverse (Primrec.const FinTraceMSOFormula.falsum)
        (primrec_trace_or.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
    exact h.of_eq fun l => by simp [trOr, List.foldl_reverse]
  have htrAnd_prim : Primrec trAnd := by
    have h : Primrec fun l : List FinTraceMSOFormula =>
        l.reverse.foldl
          (fun acc φ => FinTraceMSOFormula.imp (.imp φ (.imp acc .falsum)) .falsum)
          (FinTraceMSOFormula.imp .falsum .falsum) :=
      Primrec.list_foldl Primrec.list_reverse
        (Primrec.const (FinTraceMSOFormula.imp .falsum .falsum))
        (primrec_trace_and.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
    exact h.of_eq fun l => by simp [trAnd, List.foldl_reverse]
  have htrExSON_prim : Primrec₂ trExSON := by
    have hrev : Primrec₂ fun (φ : FinTraceMSOFormula) (k : ℕ) => trExSON k φ :=
      Primrec.nat_rec (Primrec.id (α := FinTraceMSOFormula))
        (primrec_trace_exSO.comp (Primrec.snd.comp Primrec.snd)).to₂
    exact (hrev.comp Primrec.snd Primrec.fst).to₂
  have htiles : Primrec SeededInstance.tiles := SeededInstance.primrec_tiles
  have hseed : Primrec SeededInstance.seed := SeededInstance.primrec_seed
  have hk : Primrec fun I : SeededInstance => I.tiles.length := Primrec.list_length.comp htiles
  have hzip : Primrec fun I : SeededInstance => I.tiles.zipIdx := primrec_list_zipIdx htiles
  have hSeed : Primrec fun I : SeededInstance =>
      trOr (I.tiles.zipIdx.filterMap fun p =>
        if p.1 == I.seed then some (.mem (.const [0, 1]) p.2) else none) := by
    refine htrOr_prim.comp (primrec_list_filterMap_gen hzip ?_)
    unfold Primrec₂
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (hseed.comp Primrec.fst))
      (Primrec.option_some.comp
        (FinTraceMSOFormula.primrec_mem.comp (Primrec.const (TraceFOTerm.const [0, 1]))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.const none) |>.of_eq fun ⟨I, p⟩ => by simp
  have hCover : Primrec fun I : SeededInstance =>
      trOr ((List.range I.tiles.length).map fun i => .mem (.var 0) i) :=
    htrOr_prim.comp
      (Primrec.list_map (Primrec.list_range.comp hk)
        (FinTraceMSOFormula.primrec_mem.comp (Primrec.const (TraceFOTerm.var 0)) Primrec.snd).to₂)
  have hDisj : Primrec fun I : SeededInstance =>
      trAnd ((List.range I.tiles.length).flatMap fun i =>
        (List.range I.tiles.length).filterMap fun j =>
          if i < j then some (.imp (.imp (.imp (.mem (.var 0) i)
            (.imp (.mem (.var 0) j) .falsum)) .falsum) .falsum) else none) := by
    refine htrAnd_prim.comp (primrec_list_flatMap_mso (Primrec.list_range.comp hk) ?_)
    unfold Primrec₂
    refine primrec_list_filterMap_gen (Primrec.list_range.comp (hk.comp Primrec.fst)) ?_
    unfold Primrec₂
    exact Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.option_some.comp
        (primrec_trace_not.comp
          (primrec_trace_and.comp
            (FinTraceMSOFormula.primrec_mem.comp (Primrec.const (TraceFOTerm.var 0))
              (Primrec.snd.comp Primrec.fst))
            (FinTraceMSOFormula.primrec_mem.comp (Primrec.const (TraceFOTerm.var 0))
              Primrec.snd))))
      (Primrec.const none)
  have hUniq : Primrec fun I : SeededInstance =>
      FinTraceMSOFormula.allFO (FinTraceMSOFormula.imp FinConfMSOFormula.gridPred0.toTraceMSO1
        (.imp (.imp (trOr ((List.range I.tiles.length).map fun i => .mem (.var 0) i))
          (.imp (trAnd ((List.range I.tiles.length).flatMap fun i =>
            (List.range I.tiles.length).filterMap fun j =>
              if i < j then some (.imp (.imp (.imp (.mem (.var 0) i)
                (.imp (.mem (.var 0) j) .falsum)) .falsum) .falsum) else none)) .falsum))
          .falsum)) :=
    FinTraceMSOFormula.primrec_allFO.comp
      (FinTraceMSOFormula.primrec_imp.comp
        (Primrec.const FinConfMSOFormula.gridPred0.toTraceMSO1)
        (primrec_trace_and.comp hCover hDisj))
  have hHorizInner : Primrec fun I : SeededInstance =>
      trAnd (I.tiles.zipIdx.flatMap fun p =>
        I.tiles.zipIdx.filterMap fun q =>
          if p.1.right != q.1.left then
            some (.imp (.imp (.imp (.mem (.var 0) p.2)
              (.imp (.mem (.var 1) q.2) .falsum)) .falsum) .falsum)
          else none) := by
    refine htrAnd_prim.comp (primrec_list_flatMap_mso hzip ?_)
    unfold Primrec₂
    refine primrec_list_filterMap_gen (hzip.comp Primrec.fst) ?_
    unfold Primrec₂
    exact Primrec.ite
      (Primrec.eq.comp
        (Cslib.WangTile.primrec_right.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Cslib.WangTile.primrec_left.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const none)
      (Primrec.option_some.comp
        (primrec_trace_not.comp
          (primrec_trace_and.comp
            (FinTraceMSOFormula.primrec_mem.comp (Primrec.const (TraceFOTerm.var 0))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (FinTraceMSOFormula.primrec_mem.comp (Primrec.const (TraceFOTerm.var 1))
              (Primrec.snd.comp Primrec.snd))))) |>.of_eq fun ⟨⟨I, p⟩, q⟩ => by
      by_cases h : p.1.right = q.1.left <;> simp [h]
  have hVertInner : Primrec fun I : SeededInstance =>
      trAnd (I.tiles.zipIdx.flatMap fun p =>
        I.tiles.zipIdx.filterMap fun q =>
          if p.1.top != q.1.bottom then
            some (.imp (.imp (.imp (.mem (.var 0) p.2)
              (.imp (.mem (.var 1) q.2) .falsum)) .falsum) .falsum)
          else none) := by
    refine htrAnd_prim.comp (primrec_list_flatMap_mso hzip ?_)
    unfold Primrec₂
    refine primrec_list_filterMap_gen (hzip.comp Primrec.fst) ?_
    unfold Primrec₂
    exact Primrec.ite
      (Primrec.eq.comp
        (Cslib.WangTile.primrec_top.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Cslib.WangTile.primrec_bottom.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const none)
      (Primrec.option_some.comp
        (primrec_trace_not.comp
          (primrec_trace_and.comp
            (FinTraceMSOFormula.primrec_mem.comp (Primrec.const (TraceFOTerm.var 0))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (FinTraceMSOFormula.primrec_mem.comp (Primrec.const (TraceFOTerm.var 1))
              (Primrec.snd.comp Primrec.snd))))) |>.of_eq fun ⟨⟨I, p⟩, q⟩ => by
      by_cases h : p.1.top = q.1.bottom <;> simp [h]
  have hHoriz : Primrec fun I : SeededInstance =>
      FinTraceMSOFormula.allFO (FinTraceMSOFormula.allFO
        (FinTraceMSOFormula.imp
          (FinConfMSOFormula.and FinConfMSOFormula.gridPred0
            (FinConfMSOFormula.and FinConfMSOFormula.gridPred1
              FinConfMSOFormula.rightEdge)).toTraceMSO1
          (trAnd (I.tiles.zipIdx.flatMap fun p =>
            I.tiles.zipIdx.filterMap fun q =>
              if p.1.right != q.1.left then
                some (.imp (.imp (.imp (.mem (.var 0) p.2)
                  (.imp (.mem (.var 1) q.2) .falsum)) .falsum) .falsum)
              else none)))) :=
    FinTraceMSOFormula.primrec_allFO.comp (FinTraceMSOFormula.primrec_allFO.comp
      (FinTraceMSOFormula.primrec_imp.comp (Primrec.const _) hHorizInner))
  have hVert : Primrec fun I : SeededInstance =>
      FinTraceMSOFormula.allFO (FinTraceMSOFormula.allFO
        (FinTraceMSOFormula.imp
          (FinConfMSOFormula.and FinConfMSOFormula.gridPred0
            (FinConfMSOFormula.and FinConfMSOFormula.gridPred1
              FinConfMSOFormula.upEdge)).toTraceMSO1
          (trAnd (I.tiles.zipIdx.flatMap fun p =>
            I.tiles.zipIdx.filterMap fun q =>
              if p.1.top != q.1.bottom then
                some (.imp (.imp (.imp (.mem (.var 0) p.2)
                  (.imp (.mem (.var 1) q.2) .falsum)) .falsum) .falsum)
              else none)))) :=
    FinTraceMSOFormula.primrec_allFO.comp (FinTraceMSOFormula.primrec_allFO.comp
      (FinTraceMSOFormula.primrec_imp.comp (Primrec.const _) hVertInner))
  have hmain := htrExSON_prim.comp hk
    (primrec_trace_and.comp hSeed
      (primrec_trace_and.comp hUniq (primrec_trace_and.comp hHoriz hVert)))
  refine hmain.of_eq fun I => ?_
  have hEqSeed :
      trOr (I.tiles.zipIdx.filterMap fun p =>
          if p.1 == I.seed then some (.mem (.const [0, 1]) p.2) else none) =
        (FinConfMSOFormula.bigOr (I.tiles.zipIdx.filterMap fun p =>
          if p.1 == I.seed then some (.mem FinConfMSOFormula.gridOrigin p.2)
          else none)).toTraceMSO1 := by
    rw [htrOr_eq, List.map_filterMap]
    congr 1
    apply List.filterMap_congr
    intro p _
    split_ifs <;> rfl
  have hEqUniq :
      trAnd ((List.range I.tiles.length).flatMap fun i =>
          (List.range I.tiles.length).filterMap fun j =>
            if i < j then some (.imp (.imp (.imp (.mem (.var 0) i)
              (.imp (.mem (.var 0) j) .falsum)) .falsum) .falsum) else none) =
        (FinConfMSOFormula.bigAnd ((List.range I.tiles.length).flatMap fun i =>
          (List.range I.tiles.length).filterMap fun j =>
            if i < j then some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) i)
              (.mem (.var 0) j))) else none)).toTraceMSO1 := by
    rw [htrAnd_eq, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro i _
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro j _
    split_ifs <;> rfl
  have hEqHoriz :
      trAnd (I.tiles.zipIdx.flatMap fun p =>
          I.tiles.zipIdx.filterMap fun q =>
            if p.1.right != q.1.left then
              some (.imp (.imp (.imp (.mem (.var 0) p.2)
                (.imp (.mem (.var 1) q.2) .falsum)) .falsum) .falsum)
            else none) =
        (FinConfMSOFormula.bigAnd (I.tiles.zipIdx.flatMap fun p =>
          I.tiles.zipIdx.filterMap fun q =>
            if p.1.right != q.1.left then
              some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) p.2)
                (.mem (.var 1) q.2)))
            else none)).toTraceMSO1 := by
    rw [htrAnd_eq, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro p _
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro q _
    split_ifs <;> rfl
  have hEqVert :
      trAnd (I.tiles.zipIdx.flatMap fun p =>
          I.tiles.zipIdx.filterMap fun q =>
            if p.1.top != q.1.bottom then
              some (.imp (.imp (.imp (.mem (.var 0) p.2)
                (.imp (.mem (.var 1) q.2) .falsum)) .falsum) .falsum)
            else none) =
        (FinConfMSOFormula.bigAnd (I.tiles.zipIdx.flatMap fun p =>
          I.tiles.zipIdx.filterMap fun q =>
            if p.1.top != q.1.bottom then
              some (FinConfMSOFormula.not (FinConfMSOFormula.and (.mem (.var 0) p.2)
                (.mem (.var 1) q.2)))
            else none)).toTraceMSO1 := by
    rw [htrAnd_eq, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro p _
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro q _
    split_ifs <;> rfl
  have hEqCover :
      trOr ((List.range I.tiles.length).map fun i => .mem (.var 0) i) =
        (FinConfMSOFormula.bigOr ((List.range I.tiles.length).map fun i =>
          .mem (.var 0) i)).toTraceMSO1 := by
    rw [htrOr_eq, List.map_map]; rfl
  rw [FinConfMSOFormula.wangSentence, htrExSON_eq, hEqSeed, hEqCover, hEqUniq, hEqHoriz, hEqVert]
  rfl

/-- **Example `E-MSO` for `𝒮(msoTPDS)` (`main.tex` lines 599–614 & lines 685–694)**: the monadic
second-order theory of `𝒮(msoTPDS)` is also undecidable (`¬ ComputablePred`). -/
theorem example_MSO_not_computablePred_traceMSOTheory :
    ¬ ComputablePred fun φ : FinTraceMSOFormula =>
      ∃ hφ : φ.Valid msoTPDS.numStates msoTPDS.numAlpha 0 0,
        (φ.toTraceMSOFormula msoTPDS hφ).Realize Fin.elim0 Fin.elim0 := by
  intro hdec
  apply not_computablePred_tilesQuadrant
  obtain ⟨inst, hcomp⟩ := hdec
  have hred : ComputablePred fun I : SeededInstance =>
      ∃ hφ : (FinConfMSOFormula.wangSentence I).toTraceMSO1.Valid
          msoTPDS.numStates msoTPDS.numAlpha 0 0,
        ((FinConfMSOFormula.wangSentence I).toTraceMSO1.toTraceMSOFormula msoTPDS hφ).Realize
          Fin.elim0 Fin.elim0 :=
    ⟨fun I => inst (FinConfMSOFormula.wangSentence I).toTraceMSO1,
      hcomp.comp primrec_wangSentence_trace.to_comp⟩
  refine hred.of_eq fun I => ?_
  rw [← realize_wangSentence_conf_iff I]
  have hvalid := FinConfMSOFormula.wangSentence_valid I
  have htr := realize_toTraceMSO1 (FinConfMSOFormula.wangSentence I) hvalid Fin.elim0 Fin.elim0
  have hfn1 : (fun i : Fin 0 => (msoQ,
      (Fin.elim0 : Fin 0 → msoTPDS.toPushdownSystem.D.TraceMonoid) i)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hfn2 : (fun j : Fin 0 => {t | (msoQ, t) ∈
      (Fin.elim0 : Fin 0 → Set msoTPDS.toPushdownSystem.Conf) j}) = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  rw [hfn1, hfn2] at htr
  exact ⟨fun ⟨_, hr⟩ => htr.mpr hr,
    fun hr => ⟨FinConfMSOFormula.valid_toTraceMSO1 hvalid, htr.mp hr⟩⟩

end Papers.arxiv_2507_15733
