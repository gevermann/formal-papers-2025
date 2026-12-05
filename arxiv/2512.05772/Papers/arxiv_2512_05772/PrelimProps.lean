module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Semantics
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Containment Relations Between Prototypical First-Order Gödel Logics

This module formalizes Proposition 2 (`p - 1.2`, `main.tex:612-643`) and Remark `r - 1.2`
(`main.tex:644-648`), together with the separating formulas `Fin_m`, `C_↑`, and `C_↓`.

## Main definitions

* `finChainDisj`, `finUnaryFormula`: finite-chain separating formulas `Fin_m` (also in the
  Bernays–Schönfinkel class).
* `cUpFormula`, `cDownFormula`: `C_↑ = ∃ x, (P(x) ⊃ ∀ y, P(y))` and
  `C_↓ = ∃ x, (∃ y, P(y) ⊃ P(x))`.

## Main results

* `exists_orderIso_VFin`, `goedelLogic_subset_VFin_of_infinite`: finite-subset comparison via
  order isomorphisms.
* `valid_finUnaryFormula_VFin`, `not_valid_finUnaryFormula_VFin_succ`: separation of `G_m`
  from `G_{m+1}` inside the BS class.
* `goedelLogic_VFin_ssuperset_succ`, `goedelLogic_VFin_ssuperset_VUp`,
  `goedelLogic_VUp_ssuperset_VStd`, `goedelLogic_VFin_ssuperset_VDown`,
  `goedelLogic_VDown_ssuperset_VStd`, `goedelLogic_VStd_eq_iInter`: all four parts of
  Proposition 2 (`p - 1.2`).
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

universe u v

variable {L : Language.{u, v}}

/-! ### Finite Gödel sets and infinite-logic comparison -/

/-- Any finite Gödel set of cardinality `m ≥ 2` is order-isomorphic to `VFin m`. -/
theorem exists_orderIso_VFin {V : GoedelSet} {m : ℕ} (hm : 2 ≤ m)
    (hfin : V.carrier.Finite) (hcard : V.carrier.ncard = m) :
    Nonempty (V ≃o VFin m hm) := by
  classical
  have _ : Fintype V := hfin.fintype
  have _ : Fintype (VFin m hm) := (VFin_finite m hm).fintype
  have hc1 : Fintype.card V = m := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (V.carrier : Type _) = m
    rw [Nat.card_coe_set_eq]
    exact hcard
  have hc2 : Fintype.card (VFin m hm) = m := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ((VFin m hm).carrier : Type _) = m
    rw [Nat.card_coe_set_eq]
    exact VFin_ncard m hm
  exact ⟨(Fintype.orderIsoFinOfCardEq V hc1).symm.trans
    (Fintype.orderIsoFinOfCardEq (VFin m hm) hc2)⟩

/-- Every infinite Gödel set contains an `m`-element Gödel subset order-isomorphic to `VFin m`,
hence `G_V ⊆ G_m`. -/
theorem goedelLogic_subset_VFin_of_infinite {V : GoedelSet} (hinf : V.carrier.Infinite)
    (m : ℕ) (hm : 2 ≤ m) : GoedelLogic L V ⊆ GoedelLogic L (VFin m hm) := by
  classical
  have hmid_inf : (V.carrier \ {0, 1}).Infinite :=
    hinf.sdiff ((Set.finite_singleton 0).union (Set.finite_singleton 1))
  obtain ⟨S, hSsub, hSfin, hScard⟩ := hmid_inf.exists_subset_ncard_eq (m - 2)
  let W : GoedelSet :=
    { carrier := {0, 1} ∪ S
      isClosed := (((Set.finite_singleton 0).union (Set.finite_singleton 1)).union hSfin).isClosed
      subset_Icc := Set.union_subset
        (Set.insert_subset (V.subset_Icc V.zero_mem)
          (Set.singleton_subset_iff.mpr (V.subset_Icc V.one_mem)))
        (hSsub.trans (Set.sdiff_subset.trans V.subset_Icc))
      zero_mem := Or.inl (Set.mem_insert 0 {1})
      one_mem := Or.inl (Or.inr rfl) }
  have hWsub : (W : Set ℝ) ⊆ V :=
    Set.union_subset (Set.insert_subset V.zero_mem (Set.singleton_subset_iff.mpr V.one_mem))
      (hSsub.trans Set.sdiff_subset)
  have hWfin : W.carrier.Finite :=
    ((Set.finite_singleton 0).union (Set.finite_singleton 1)).union hSfin
  have hdisj : Disjoint ({0, 1} : Set ℝ) S :=
    Set.disjoint_left.mpr (fun x hx hxs ↦ (hSsub hxs).2 hx)
  have hWcard : W.carrier.ncard = m := by
    change ({0, 1} ∪ S).ncard = m
    rw [Set.ncard_union_eq hdisj ((Set.finite_singleton 0).union (Set.finite_singleton 1)) hSfin,
      Set.ncard_pair (zero_ne_one (α := ℝ)), hScard]
    omega
  obtain ⟨e⟩ := exists_orderIso_VFin hm hWfin hWcard
  rw [← goedelLogic_eq_of_orderIso e]
  exact goedelLogic_anti hWsub

/-! ### Separating formulas `Fin_m`, `C_↑`, `C_↓` -/

/-- The finite-chain axiom `Fin_m` on a list of formulas `[A_1, ..., A_{m-1}]`:
`(⊤ ⊃ A_1) ∨ (A_1 ⊃ A_2) ∨ … ∨ (A_{m-2} ⊃ A_{m-1}) ∨ (A_{m-1} ⊃ ⊥)` (`main.tex:624`). -/
def finChainDisj {n : ℕ} : List (GFormula L Empty n) → GFormula L Empty n
  | [] => GFormula.top
  | [a] => (GFormula.top.imp a).or (a.imp .bot)
  | a :: b :: rest => (GFormula.top.imp a).or (finChainAux a (b :: rest))
where
  /-- Helper building `(a ⊃ b) ∨ … ∨ (last ⊃ ⊥)`. -/
  finChainAux {n : ℕ} : GFormula L Empty n → List (GFormula L Empty n) → GFormula L Empty n
  | a, [] => a.imp .bot
  | a, b :: rest => (a.imp b).or (finChainAux b rest)

/-- BS-class universal finite-chain formula `∀ x_0 … ∀ x_{m-2}, Fin_m(P(x_0), …, P(x_{m-2}))`
using a single unary predicate `P : L.Relations 1`, separating `G_m` from `G_{m+1}` and all
infinite Gödel logics inside the BS class (`main.tex:624`, `1028-1035`). -/
def finUnaryFormula (P : L.Relations 1) (m : ℕ) : GSentence L :=
  let atoms : List (GFormula L Empty (m - 1)) :=
    (List.finRange (m - 1)).map fun i ↦ GFormula.rel P (fun _ ↦ Term.var (.inr i))
  GFormula.alls (m - 1) (GFormula.castBound (Nat.zero_add _).symm (finChainDisj atoms))

/-- The formula `C_↑ = ∃ x, (P(x) ⊃ ∀ y, P(y))` (`main.tex:627`), expressing that every infimum
is a minimum (Remark `r - 1.2`). -/
def cUpFormula (P : L.Relations 1) : GSentence L :=
  GFormula.ex (GFormula.imp
    (GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1))))
    (GFormula.all (GFormula.rel P (fun _ ↦ Term.var (.inr (1 : Fin 2))))))

/-- The formula `C_↓ = ∃ x, (∃ y, P(y) ⊃ P(x))` (`main.tex:628`), expressing that every supremum
strictly below `1` is a maximum (Remark `r - 1.2`). -/
def cDownFormula (P : L.Relations 1) : GSentence L :=
  GFormula.ex (GFormula.imp
    (GFormula.ex (GFormula.rel P (fun _ ↦ Term.var (.inr (1 : Fin 2)))))
    (GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1)))))

theorem isBSValid_finUnaryFormula (P : L.Relations 1) (m : ℕ) :
    (finUnaryFormula P m).IsBSValid := by
  have hqf_aux : ∀ {n : ℕ} (a : GFormula L Empty n) (l : List (GFormula L Empty n)),
      a.IsQF → (∀ φ ∈ l, φ.IsQF) → (finChainDisj.finChainAux a l).IsQF := by
    intro n a l ha hl
    induction l generalizing a with
    | nil => exact GFormula.isQF_imp_iff.mpr ⟨ha, GFormula.isQF_bot⟩
    | cons b rest ih =>
      exact GFormula.isQF_or_iff.mpr ⟨GFormula.isQF_imp_iff.mpr ⟨ha, hl b (by simp)⟩,
        ih b (hl b (by simp)) (fun φ hφ ↦ hl φ (by simp [hφ]))⟩
  have hqf_disj : ∀ {n : ℕ} (l : List (GFormula L Empty n)),
      (∀ φ ∈ l, φ.IsQF) → (finChainDisj l).IsQF := by
    intro n l hl
    cases l with
    | nil => exact GFormula.isQF_imp_iff.mpr ⟨GFormula.isQF_bot, GFormula.isQF_bot⟩
    | cons a rest =>
      cases rest with
      | nil =>
        exact GFormula.isQF_or_iff.mpr
          ⟨GFormula.isQF_imp_iff.mpr
            ⟨GFormula.isQF_imp_iff.mpr ⟨GFormula.isQF_bot, GFormula.isQF_bot⟩,
              hl a (by simp)⟩,
           GFormula.isQF_imp_iff.mpr ⟨hl a (by simp), GFormula.isQF_bot⟩⟩
      | cons b tail =>
        exact GFormula.isQF_or_iff.mpr
          ⟨GFormula.isQF_imp_iff.mpr
            ⟨GFormula.isQF_imp_iff.mpr ⟨GFormula.isQF_bot, GFormula.isQF_bot⟩,
              hl a (by simp)⟩,
           hqf_aux a (b :: tail) (hl a (by simp)) (fun φ hφ ↦ hl φ (by simp [hφ]))⟩
  have hff_aux : ∀ {n : ℕ} (a : GFormula L Empty n) (l : List (GFormula L Empty n)),
      a.IsFuncFree → (∀ φ ∈ l, φ.IsFuncFree) → (finChainDisj.finChainAux a l).IsFuncFree := by
    intro n a l ha hl
    induction l generalizing a with
    | nil => exact GFormula.isFuncFree_imp_iff.mpr ⟨ha, GFormula.isFuncFree_bot⟩
    | cons b rest ih =>
      exact GFormula.isFuncFree_or_iff.mpr ⟨GFormula.isFuncFree_imp_iff.mpr ⟨ha, hl b (by simp)⟩,
        ih b (hl b (by simp)) (fun φ hφ ↦ hl φ (by simp [hφ]))⟩
  have hff_disj : ∀ {n : ℕ} (l : List (GFormula L Empty n)),
      (∀ φ ∈ l, φ.IsFuncFree) → (finChainDisj l).IsFuncFree := by
    intro n l hl
    cases l with
    | nil =>
      exact GFormula.isFuncFree_imp_iff.mpr ⟨GFormula.isFuncFree_bot, GFormula.isFuncFree_bot⟩
    | cons a rest =>
      cases rest with
      | nil =>
        exact GFormula.isFuncFree_or_iff.mpr
          ⟨GFormula.isFuncFree_imp_iff.mpr
            ⟨GFormula.isFuncFree_imp_iff.mpr ⟨GFormula.isFuncFree_bot, GFormula.isFuncFree_bot⟩,
              hl a (by simp)⟩,
           GFormula.isFuncFree_imp_iff.mpr ⟨hl a (by simp), GFormula.isFuncFree_bot⟩⟩
      | cons b tail =>
        exact GFormula.isFuncFree_or_iff.mpr
          ⟨GFormula.isFuncFree_imp_iff.mpr
            ⟨GFormula.isFuncFree_imp_iff.mpr ⟨GFormula.isFuncFree_bot, GFormula.isFuncFree_bot⟩,
              hl a (by simp)⟩,
           hff_aux a (b :: tail) (hl a (by simp)) (fun φ hφ ↦ hl φ (by simp [hφ]))⟩
  have hff_alls : ∀ {n : ℕ} (k : ℕ) {φ : GFormula L Empty (n + k)},
      φ.IsFuncFree → (GFormula.alls k φ).IsFuncFree := by
    intro n k
    induction k with
    | zero => intro _ h; simpa using h
    | succ k ih => intro φ h; simpa using ih (GFormula.isFuncFree_all_iff.mpr h)
  rw [GFormula.isBSValid_iff]
  constructor
  · have hqf : (GFormula.castBound (Nat.zero_add (m - 1)).symm (finChainDisj
        ((List.finRange (m - 1)).map fun i ↦
          GFormula.rel P (fun _ ↦ Term.var (.inr i))))).IsQF :=
      GFormula.isQF_castBound _ (hqf_disj _ (by
        intro φ hφ
        simp only [List.mem_map] at hφ
        rcases hφ with ⟨_, _, rfl⟩
        exact GFormula.isQF_rel _ _))
    simpa [finUnaryFormula] using
      GFormula.isAllExPrenex_alls_exs (k := m - 1) (m := 0) hqf
  · exact hff_alls (m - 1) (GFormula.isFuncFree_castBound _ (hff_disj _ (by
      intro φ hφ
      simp only [List.mem_map] at hφ
      rcases hφ with ⟨_, _, rfl⟩
      exact GFormula.isFuncFree_rel_iff.mpr fun _ ↦ GFormula.termIsFuncFree_var _)))

private theorem eval_finChainAux_lt_one {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) {n : ℕ} (xs : Fin n → M) :
    ∀ (a : GFormula L Empty n) (l : List (GFormula L Empty n)),
      I.eval Empty.elim xs (finChainDisj.finChainAux a l) < 1 ↔
        ((a :: l).IsChain (fun φ ψ ↦ I.eval Empty.elim xs ψ < I.eval Empty.elim xs φ) ∧
          0 < I.eval Empty.elim xs ((a :: l).getLast (List.cons_ne_nil a l)))
  | a, [] => by
    simp only [finChainDisj.finChainAux, GInterp.eval_imp, GInterp.eval_bot,
      List.isChain_singleton, List.getLast_singleton, true_and]
    have hnn := I.eval_nonneg Empty.elim xs a
    rw [goedelImp_zero_right hnn]
    split_ifs with h0
    · simp [h0]
    · exact ⟨fun _ ↦ lt_of_le_of_ne hnn (Ne.symm h0), fun _ ↦ zero_lt_one⟩
  | a, b :: rest => by
    simp only [finChainDisj.finChainAux, GInterp.eval_or, max_lt_iff, GInterp.eval_imp]
    rw [eval_finChainAux_lt_one I xs b rest]
    have himp : goedelImp (I.eval Empty.elim xs a) (I.eval Empty.elim xs b) < 1 ↔
        I.eval Empty.elim xs b < I.eval Empty.elim xs a := by
      have ha := I.eval_le_one Empty.elim xs a
      by_cases h : I.eval Empty.elim xs a ≤ I.eval Empty.elim xs b
      · rw [goedelImp_of_le h]; simp [not_lt.mpr h]
      · have hgt : I.eval Empty.elim xs b < I.eval Empty.elim xs a := lt_of_not_ge h
        rw [goedelImp_of_gt hgt]
        exact ⟨fun _ ↦ hgt, fun _ ↦ lt_of_lt_of_le hgt ha⟩
    rw [himp, List.isChain_cons_cons]
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil _ _) =
        (b :: rest).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast]
    tauto

private theorem eval_finChainDisj_lt_one {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) {n : ℕ} (xs : Fin n → M) (a : GFormula L Empty n)
    (l : List (GFormula L Empty n)) :
    I.eval Empty.elim xs (finChainDisj (a :: l)) < 1 ↔
      I.eval Empty.elim xs a < 1 ∧
        (a :: l).IsChain (fun φ ψ ↦ I.eval Empty.elim xs ψ < I.eval Empty.elim xs φ) ∧
        0 < I.eval Empty.elim xs ((a :: l).getLast (List.cons_ne_nil a l)) := by
  cases l with
  | nil =>
    simp only [finChainDisj, GInterp.eval_or, max_lt_iff, GInterp.eval_imp, GInterp.eval_top,
      GInterp.eval_bot, List.isChain_singleton, List.getLast_singleton, true_and]
    rw [goedelImp_one_left (I.eval_le_one Empty.elim xs a),
      goedelImp_zero_right (I.eval_nonneg Empty.elim xs a)]
    have hnn := I.eval_nonneg Empty.elim xs a
    split_ifs with h0
    · simp [h0]
    · simp [lt_of_le_of_ne hnn (Ne.symm h0)]
  | cons b rest =>
    simp only [finChainDisj, GInterp.eval_or, max_lt_iff, GInterp.eval_imp, GInterp.eval_top]
    rw [goedelImp_one_left (I.eval_le_one Empty.elim xs a),
      eval_finChainAux_lt_one I xs a (b :: rest)]

theorem eval_alls_eq_one_iff {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) :
    ∀ (k : ℕ) {n : ℕ} (v : Empty → M) (xs : Fin n → M) (φ : GFormula L Empty (n + k)),
      I.eval v xs (GFormula.alls k φ) = 1 ↔
        ∀ ys : Fin k → M, I.eval v (Fin.append xs ys) φ = 1
  | 0, n, v, xs, φ => by
    simp only [GFormula.alls_zero]
    constructor
    · intro h ys
      convert h using 2
      funext i; exact Fin.append_left xs ys i
    · intro h
      have h0 := h Fin.elim0
      convert h0 using 2
      funext i; exact (Fin.append_left xs Fin.elim0 i).symm
  | k + 1, n, v, xs, φ => by
    simp only [GFormula.alls_succ]
    rw [eval_alls_eq_one_iff I k v xs φ.all]
    constructor
    · intro h ys
      have hk := (I.eval_all_eq_one_iff v (Fin.append xs (Fin.init ys)) φ).mp (h (Fin.init ys))
        (ys (Fin.last k))
      convert hk using 2
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change Fin.append xs ys (Fin.last (n + k)) =
          Fin.snoc (α := fun _ ↦ M) (Fin.append xs (Fin.init ys))
            (ys (Fin.last k)) (Fin.last (n + k))
        rw [Fin.snoc_last]
        have hlast : Fin.last (n + k) = Fin.natAdd n (Fin.last k) := by ext; simp
        rw [hlast, Fin.append_right]
      · change Fin.append xs ys j.castSucc =
          Fin.snoc (α := fun _ ↦ M) (Fin.append xs (Fin.init ys)) (ys (Fin.last k)) j.castSucc
        rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · have h1 : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := rfl
          rw [h1, Fin.append_left, Fin.append_left]
        · have h2 : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; simp
          rw [h2, Fin.append_right, Fin.append_right]
          rfl
    · intro h ys
      rw [I.eval_all_eq_one_iff]
      intro u
      have hu := h (Fin.snoc ys u)
      convert hu using 2
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change Fin.snoc (α := fun _ ↦ M) (Fin.append xs ys) u (Fin.last (n + k)) =
          Fin.append xs (Fin.snoc ys u) (Fin.last (n + k))
        rw [Fin.snoc_last]
        have hlast : Fin.last (n + k) = Fin.natAdd n (Fin.last k) := by ext; simp
        rw [hlast, Fin.append_right, Fin.snoc_last]
      · change Fin.snoc (α := fun _ ↦ M) (Fin.append xs ys) u j.castSucc =
          Fin.append xs (Fin.snoc ys u) j.castSucc
        rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · have h1 : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := rfl
          rw [h1, Fin.append_left, Fin.append_left]
        · have h2 : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; simp
          rw [h2, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem finRange_map_cons {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) :
    (List.finRange n).map f = f ⟨0, hn⟩ :: (List.finRange n).tail.map f := by
  cases h : List.finRange n with
  | nil =>
    have := congrArg List.length h
    simp at this; omega
  | cons a t =>
    have ha : a = ⟨0, hn⟩ := by
      have h0 : (List.finRange n)[0]'(by simp [hn]) = a := by simp [h]
      simpa using h0.symm
    subst ha; simp

/-- `finUnaryFormula P m` is valid in `G_m` (for `m ≥ 2`). -/
theorem valid_finUnaryFormula_VFin (P : L.Relations 1) (m : ℕ) (hm : 2 ≤ m) :
    Valid (VFin m hm) (finUnaryFormula P m) := by
  rw [valid_iff]
  intro M _ I
  rw [GInterp.evalSentence_eq]
  simp only [finUnaryFormula]
  rw [eval_alls_eq_one_iff]
  intro ys
  rw [GInterp.eval_castBound]
  by_contra hne
  let atom : Fin (m - 1) → GFormula L Empty (m - 1) :=
    fun i ↦ GFormula.rel P (fun _ ↦ Term.var (.inr i))
  let xs : Fin (m - 1) → M := Fin.append Fin.elim0 ys ∘ Fin.cast (Nat.zero_add _).symm
  have hlt : I.eval Empty.elim xs (finChainDisj ((List.finRange (m - 1)).map atom)) < 1 :=
    lt_of_le_of_ne (I.eval_le_one _ _ _) hne
  have hm1 : 0 < m - 1 := by omega
  have hlist : (List.finRange (m - 1)).map atom =
      atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom :=
    finRange_map_cons hm1 atom
  rw [hlist] at hlt
  rcases (eval_finChainDisj_lt_one I xs _ _).mp hlt with ⟨hfirst, hchain, hlast⟩
  have heval_atom : ∀ i : Fin (m - 1),
      I.eval Empty.elim xs (atom i) = I.relMap P (fun _ ↦ xs i) :=
    fun i ↦ by simp only [atom, GInterp.eval_rel, GInterp.realizeTerm_var, Sum.elim_inr]
  have hstrict : ∀ (i j : Fin (m - 1)), i < j →
      I.relMap P (fun _ ↦ xs j) < I.relMap P (fun _ ↦ xs i) := by
    rw [← hlist] at hchain
    have hstep : ∀ (k : ℕ) (hk : k + 1 < m - 1),
        I.relMap P (fun _ ↦ xs ⟨k + 1, hk⟩) < I.relMap P (fun _ ↦ xs ⟨k, by omega⟩) := by
      intro k hk
      have hget := List.isChain_iff_getElem.mp hchain k (by simpa using hk)
      simpa [heval_atom] using hget
    intro i j hij
    have hnat : ∀ d : ℕ, ∀ (a : Fin (m - 1)) (h : a.1 + d + 1 < m - 1),
        I.relMap P (fun _ ↦ xs ⟨a.1 + d + 1, h⟩) < I.relMap P (fun _ ↦ xs a) := by
      intro d
      induction d with
      | zero =>
        intro a h
        simpa using hstep a.1 h
      | succ d ih =>
        intro a h
        exact lt_trans (hstep (a.1 + d + 1) h) (ih a (by omega))
    have hd : j.1 = i.1 + (j.1 - i.1 - 1) + 1 := by omega
    have hj : j = ⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ := Fin.ext hd
    rw [hj]
    exact hnat (j.1 - i.1 - 1) i (by omega)
  have h0 : I.relMap P (fun _ ↦ xs ⟨0, hm1⟩) < 1 := by
    rwa [heval_atom] at hfirst
  have hlast' : 0 < I.relMap P (fun _ ↦ xs ⟨m - 2, by omega⟩) := by
    have hlen : (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom).length = m - 1 := by
      rw [← hlist]; simp
    have hge : (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom).getLast
        (List.cons_ne_nil _ _) = atom ⟨m - 2, by omega⟩ := by
      rw [List.getLast_eq_getElem]
      have hidx : (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom)[m - 2]'(by omega) =
          ((List.finRange (m - 1)).map atom)[m - 2]'(by simp; omega) := by
        simp only [hlist]
      have hget : ((List.finRange (m - 1)).map atom)[m - 2]'(by simp; omega) =
          atom ⟨m - 2, by omega⟩ := by simp
      have hlen' : (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom).length - 1 = m - 2 := by
        omega
      calc (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom)[
            (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom).length - 1]
          = (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom)[m - 2]'(by omega) := by
              congr 1
        _ = atom ⟨m - 2, by omega⟩ := hidx.trans hget
    rw [hge, heval_atom] at hlast
    exact hlast
  let f : Fin (m + 1) → (VFin m hm) := fun k ↦
    if hk0 : k.1 = 0 then ⟨1, (VFin m hm).one_mem⟩
    else if hkm : k.1 = m then ⟨0, (VFin m hm).zero_mem⟩
    else ⟨I.relMap P (fun _ ↦ xs ⟨k.1 - 1, by omega⟩), I.relMap_mem P _⟩
  have hf_strict : ∀ a b : Fin (m + 1), a < b → (f b : ℝ) < (f a : ℝ) := by
    intro a b hab
    have hab_val : a.1 < b.1 := hab
    have ha_lt : a.1 < m + 1 := a.2
    have hb_lt : b.1 < m + 1 := b.2
    have hm0 : m ≠ 0 := by omega
    by_cases ha0 : a.1 = 0
    · have hb0 : b.1 ≠ 0 := by omega
      by_cases hbm : b.1 = m
      · simp only [f, ha0, hbm, hm0, ↓reduceDIte]; exact zero_lt_one
      · simp only [f, ha0, hb0, hbm, ↓reduceDIte]
        by_cases hb1 : b.1 - 1 = 0
        · have heq : (⟨b.1 - 1, by omega⟩ : Fin (m - 1)) = ⟨0, hm1⟩ := Fin.ext hb1
          rw [heq]; exact h0
        · exact lt_trans (hstrict ⟨0, hm1⟩ ⟨b.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) h0
    · have hb0 : b.1 ≠ 0 := by omega
      have ham : a.1 ≠ m := by omega
      by_cases hbm : b.1 = m
      · simp only [f, ha0, ham, hbm, hm0, ↓reduceDIte]
        by_cases ha2 : a.1 - 1 = m - 2
        · have heq : (⟨a.1 - 1, by omega⟩ : Fin (m - 1)) = ⟨m - 2, by omega⟩ := Fin.ext ha2
          rw [heq]; exact hlast'
        · exact lt_trans hlast'
            (hstrict ⟨a.1 - 1, by omega⟩ ⟨m - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      · simp only [f, ha0, ham, hb0, hbm, ↓reduceDIte]
        exact hstrict ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact False.elim (ne_of_lt (hf_strict a b h) (congrArg Subtype.val hab).symm)
    · rfl
    · exact False.elim (ne_of_lt (hf_strict b a h) (congrArg Subtype.val hab))
  have _ : Fintype (VFin m hm) := (VFin_finite m hm).fintype
  have hcard : Fintype.card (Fin (m + 1)) ≤ Fintype.card (VFin m hm) :=
    Fintype.card_le_of_injective f hf_inj
  have hcardV : Fintype.card (VFin m hm) = m := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ((VFin m hm).carrier : Type _) = m
    rw [Nat.card_coe_set_eq]
    exact VFin_ncard m hm
  simp [hcardV] at hcard

/-- `finUnaryFormula P m` is NOT valid in any Gödel set `V` having a strictly decreasing
chain of `m - 1` values in `(0, 1)`. -/
theorem not_valid_finUnaryFormula_of_subset_strictChain (P : L.Relations 1) (m : ℕ) (hm : 2 ≤ m)
    {V : GoedelSet} (v : Fin (m - 1) → ℝ)
    (hv_mem : ∀ i, v i ∈ V) (hv_lt1 : ∀ i, v i < 1) (hv_pos : ∀ i, 0 < v i)
    (hv_anti : ∀ i j : Fin (m - 1), i < j → v j < v i) :
    ¬Valid V (finUnaryFormula P m) := by
  rw [valid_iff]
  intro hval
  have hm1 : 0 < m - 1 := by omega
  have _ : Nonempty (ULift.{max u v} (Fin (m - 1))) := ⟨⟨⟨0, hm1⟩⟩⟩
  let I : GInterp L V (ULift.{max u v} (Fin (m - 1))) :=
    { funMap := fun _ _ ↦ ⟨⟨0, hm1⟩⟩
      relMap := fun {k} _ args ↦
        if hk : k = 1 then v (args ⟨0, by omega⟩).down else 0
      relMap_mem := fun {k} _ args ↦ by
        split_ifs
        · exact hv_mem _
        · exact V.zero_mem }
  have h1 := hval (ULift.{max u v} (Fin (m - 1))) I
  rw [GInterp.evalSentence_eq] at h1
  simp only [finUnaryFormula] at h1
  rw [eval_alls_eq_one_iff] at h1
  have hbad := h1 (fun i ↦ ⟨i⟩)
  rw [GInterp.eval_castBound] at hbad
  let atom : Fin (m - 1) → GFormula L Empty (m - 1) :=
    fun i ↦ GFormula.rel P (fun _ ↦ Term.var (.inr i))
  let xs : Fin (m - 1) → ULift.{max u v} (Fin (m - 1)) :=
    Fin.append Fin.elim0 (fun i ↦ ⟨i⟩) ∘ Fin.cast (Nat.zero_add _).symm
  have hxs : ∀ i : Fin (m - 1), (xs i).down = i := by
    intro i
    simp only [xs, Function.comp_apply]
    have h := Fin.append_right (Fin.elim0 : Fin 0 → ULift.{max u v} (Fin (m - 1)))
      (fun j : Fin (m - 1) ↦ (⟨j⟩ : ULift.{max u v} (Fin (m - 1)))) i
    have hcast : Fin.cast (Nat.zero_add (m - 1)).symm i = Fin.natAdd 0 i := by ext; simp
    rw [hcast, h]
  have heval_atom : ∀ i : Fin (m - 1), I.eval Empty.elim xs (atom i) = v i := by
    intro i
    simp only [atom, GInterp.eval_rel, GInterp.realizeTerm_var, Sum.elim_inr, I, dite_true, hxs]
  have hlist : (List.finRange (m - 1)).map atom =
      atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom :=
    finRange_map_cons hm1 atom
  have hlt : I.eval Empty.elim xs (finChainDisj ((List.finRange (m - 1)).map atom)) < 1 := by
    rw [hlist, eval_finChainDisj_lt_one]
    refine ⟨by rw [heval_atom]; exact hv_lt1 _, ?_, ?_⟩
    · rw [← hlist, List.isChain_iff_getElem]
      intro k hk
      simp only [List.length_map, List.length_finRange] at hk
      simp only [List.getElem_map, List.getElem_finRange, heval_atom]
      exact hv_anti ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.mk_lt_mk.mpr (by omega))
    · have hlen : (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom).length = m - 1 := by
        rw [← hlist]; simp
      have hge : (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom).getLast
          (List.cons_ne_nil _ _) = atom ⟨m - 2, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        have hidx : (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom)[m - 2]'(by omega) =
            ((List.finRange (m - 1)).map atom)[m - 2]'(by simp; omega) := by
          simp only [hlist]
        have hget : ((List.finRange (m - 1)).map atom)[m - 2]'(by simp; omega) =
            atom ⟨m - 2, by omega⟩ := by simp
        have hlen' :
            (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom).length - 1 = m - 2 := by
          omega
        calc (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom)[
              (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom).length - 1]
            = (atom ⟨0, hm1⟩ :: (List.finRange (m - 1)).tail.map atom)[m - 2]'(by omega) := by
                congr 1
          _ = atom ⟨m - 2, by omega⟩ := hidx.trans hget
      rw [hge, heval_atom]
      exact hv_pos _
  exact ne_of_lt hlt hbad

theorem not_valid_finUnaryFormula_VFin_succ (P : L.Relations 1) (m : ℕ) (hm : 2 ≤ m) :
    ¬Valid (VFin (m + 1) (by omega)) (finUnaryFormula P m) := by
  let v : Fin (m - 1) → ℝ := fun i ↦ 1 - 1 / (((m - 1 - i.1 : ℕ) : ℝ) + 1)
  refine not_valid_finUnaryFormula_of_subset_strictChain P m hm v ?_ ?_ ?_ ?_
  · intro i
    rw [mem_VFin_iff]
    exact Or.inr ⟨m - 1 - i.1, by omega, rfl⟩
  · intro i
    simp only [v]
    have hpos : (0 : ℝ) < 1 / (((m - 1 - i.1 : ℕ) : ℝ) + 1) := by positivity
    linarith
  · intro i
    simp only [v]
    have hge : (1 : ℝ) < (((m - 1 - i.1 : ℕ) : ℝ) + 1) := by
      have : 1 ≤ m - 1 - i.1 := by omega
      have : (1 : ℝ) ≤ ((m - 1 - i.1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlt1 : 1 / (((m - 1 - i.1 : ℕ) : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hge
    linarith
  · intro i j hij
    simp only [v]
    have hnat : m - 1 - j.1 < m - 1 - i.1 := by omega
    have hcast : (((m - 1 - j.1 : ℕ) : ℝ) + 1) < (((m - 1 - i.1 : ℕ) : ℝ) + 1) := by
      have : ((m - 1 - j.1 : ℕ) : ℝ) < ((m - 1 - i.1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiv : 1 / (((m - 1 - i.1 : ℕ) : ℝ) + 1) < 1 / (((m - 1 - j.1 : ℕ) : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) hcast
    linarith

/-- Helper: `C_↑` holds in `G_V` whenever every nonempty subset of `V` has a minimum
(Remark `r - 1.2`, `main.tex:644-648`). -/
theorem valid_cUpFormula_of_inf_attained (P : L.Relations 1) {V : GoedelSet}
    (hmin : ∀ S : Set ℝ, S ⊆ V → S.Nonempty → sInf S ∈ S) :
    Valid V (cUpFormula P) := by
  rw [valid_iff]
  intro M _ I
  rw [GInterp.evalSentence_eq]
  simp only [cUpFormula, GInterp.eval_ex, GInterp.eval_imp,
    GInterp.eval_rel, GInterp.eval_all, GInterp.realizeTerm_var, Sum.elim_inr]
  have h0 : ∀ u : M, Fin.snoc (α := fun _ ↦ M) Fin.elim0 u (0 : Fin 1) = u :=
    fun u ↦ Fin.snoc_last (α := fun _ ↦ M) u Fin.elim0
  have h1 : ∀ u w : M,
      Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) Fin.elim0 u) w (1 : Fin 2) = w :=
    fun u w ↦ Fin.snoc_last (α := fun _ ↦ M) w (Fin.snoc (α := fun _ ↦ M) Fin.elim0 u)
  simp only [h0, h1]
  let f : M → ℝ := fun u ↦ I.relMap P (fun _ ↦ u)
  have hmem : ∀ u, f u ∈ V := fun u ↦ I.relMap_mem P (fun _ ↦ u)
  obtain ⟨u₀, hu₀⟩ := hmin (Set.range f) (Set.range_subset_iff.mpr hmem) (Set.range_nonempty f)
  have hge : 1 ≤ sSup (Set.range fun u : M ↦ goedelImp (f u) (sInf (Set.range f))) := by
    have hval_u₀ : goedelImp (f u₀) (sInf (Set.range f)) = 1 :=
      goedelImp_of_le (le_of_eq hu₀)
    have hbdd : BddAbove (Set.range fun u : M ↦ goedelImp (f u) (sInf (Set.range f))) :=
      V.bddAbove_range (fun u ↦ goedelImp_mem (V.sInf_range_mem hmem))
    exact hval_u₀ ▸ le_csSup hbdd (Set.mem_range_self u₀)
  have hle : sSup (Set.range fun u : M ↦ goedelImp (f u) (sInf (Set.range f))) ≤ 1 :=
    V.le_one (V.sSup_range_mem (fun u ↦ goedelImp_mem (V.sInf_range_mem hmem)))
  exact le_antisymm hle hge

/-- Helper: `C_↓` holds in `G_V` whenever every nonempty subset of `V` with `sSup S < 1` has a
maximum (Remark `r - 1.2`, `main.tex:644-648`). -/
theorem valid_cDownFormula_of_sup_lt_one_attained (P : L.Relations 1) {V : GoedelSet}
    (hmax : ∀ S : Set ℝ, S ⊆ V → S.Nonempty → sSup S < 1 → sSup S ∈ S) :
    Valid V (cDownFormula P) := by
  rw [valid_iff]
  intro M _ I
  rw [GInterp.evalSentence_eq]
  simp only [cDownFormula, GInterp.eval_ex, GInterp.eval_imp,
    GInterp.eval_rel, GInterp.realizeTerm_var, Sum.elim_inr]
  have h0 : ∀ u : M, Fin.snoc (α := fun _ ↦ M) Fin.elim0 u (0 : Fin 1) = u :=
    fun u ↦ Fin.snoc_last (α := fun _ ↦ M) u Fin.elim0
  have h1 : ∀ u w : M,
      Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) Fin.elim0 u) w (1 : Fin 2) = w :=
    fun u w ↦ Fin.snoc_last (α := fun _ ↦ M) w (Fin.snoc (α := fun _ ↦ M) Fin.elim0 u)
  simp only [h0, h1]
  let f : M → ℝ := fun u ↦ I.relMap P (fun _ ↦ u)
  have hmem : ∀ u, f u ∈ V := fun u ↦ I.relMap_mem P (fun _ ↦ u)
  have hbdd_g : BddAbove (Set.range fun u : M ↦ goedelImp (sSup (Set.range f)) (f u)) :=
    V.bddAbove_range (fun u ↦ goedelImp_mem (hmem u))
  have hle : sSup (Set.range fun u : M ↦ goedelImp (sSup (Set.range f)) (f u)) ≤ 1 :=
    V.le_one (V.sSup_range_mem (fun u ↦ goedelImp_mem (hmem u)))
  have hge : 1 ≤ sSup (Set.range fun u : M ↦ goedelImp (sSup (Set.range f)) (f u)) := by
    by_cases hs : sSup (Set.range f) = 1
    · rw [← hs]
      refine csSup_le (Set.range_nonempty f) ?_
      rintro _ ⟨u, rfl⟩
      have hfu : f u ≤ goedelImp (sSup (Set.range f)) (f u) := by
        by_cases hle' : sSup (Set.range f) ≤ f u
        · rw [goedelImp_of_le hle']; exact V.le_one (hmem u)
        · rw [goedelImp_of_gt (lt_of_not_ge hle')]
      exact le_trans hfu (le_csSup hbdd_g (Set.mem_range_self u))
    · have hlt : sSup (Set.range f) < 1 :=
        lt_of_le_of_ne (V.le_one (V.sSup_range_mem hmem)) hs
      obtain ⟨u₀, hu₀⟩ := hmax (Set.range f) (Set.range_subset_iff.mpr hmem)
        (Set.range_nonempty f) hlt
      have hval_u₀ : goedelImp (sSup (Set.range f)) (f u₀) = 1 :=
        goedelImp_of_le (le_of_eq hu₀.symm)
      exact hval_u₀ ▸ le_csSup hbdd_g (Set.mem_range_self u₀)
  exact le_antisymm hle hge

theorem VUp_inf_attained (S : Set ℝ) (hS : S ⊆ VUp) (hne : S.Nonempty) : sInf S ∈ S := by
  by_cases honly1 : ∀ x ∈ S, x = 1
  · obtain ⟨x, hx⟩ := hne
    have h1 : x = 1 := honly1 x hx
    have hS1 : S = {1} := Set.eq_singleton_iff_unique_mem.mpr ⟨h1 ▸ hx, honly1⟩
    rw [hS1, csInf_singleton]; exact Set.mem_singleton 1
  · push Not at honly1
    rcases honly1 with ⟨x₀, hx₀S, hx₀ne⟩
    have hx₀k : ∃ k : ℕ, 1 - (1 : ℝ) / ((k : ℝ) + 1) ∈ S := by
      rcases mem_VUp_iff.mp (hS hx₀S) with rfl | ⟨k, hk⟩
      · exact False.elim (hx₀ne rfl)
      · exact ⟨k, hk.symm ▸ hx₀S⟩
    classical
    let k₀ := Nat.find hx₀k
    have hk₀S : 1 - (1 : ℝ) / ((k₀ : ℝ) + 1) ∈ S := Nat.find_spec hx₀k
    have hmin : ∀ x ∈ S, 1 - (1 : ℝ) / ((k₀ : ℝ) + 1) ≤ x := by
      intro x hxS
      rcases mem_VUp_iff.mp (hS hxS) with rfl | ⟨k, rfl⟩
      · have : (0 : ℝ) ≤ 1 / ((k₀ : ℝ) + 1) := by positivity
        linarith
      · have hk_ge : k₀ ≤ k := Nat.find_min' hx₀k hxS
        have hcast : ((k₀ : ℝ) + 1) ≤ ((k : ℝ) + 1) := by
          have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          linarith
        have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hcast
        linarith
    have heq : sInf S = 1 - (1 : ℝ) / ((k₀ : ℝ) + 1) :=
      le_antisymm (csInf_le (VUp.bddBelow hS) hk₀S) (le_csInf hne hmin)
    exact heq ▸ hk₀S

theorem VDown_sup_attained (S : Set ℝ) (hS : S ⊆ VDown) (hne : S.Nonempty) : sSup S ∈ S := by
  by_cases honly0 : ∀ x ∈ S, x = 0
  · obtain ⟨x, hx⟩ := hne
    have h0 : x = 0 := honly0 x hx
    have hS0 : S = {0} := Set.eq_singleton_iff_unique_mem.mpr ⟨h0 ▸ hx, honly0⟩
    rw [hS0, csSup_singleton]; exact Set.mem_singleton 0
  · push Not at honly0
    rcases honly0 with ⟨x₀, hx₀S, hx₀ne⟩
    have hx₀k : ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ∈ S := by
      rcases mem_VDown_iff.mp (hS hx₀S) with rfl | ⟨k, hk⟩
      · exact False.elim (hx₀ne rfl)
      · exact ⟨k, hk.symm ▸ hx₀S⟩
    classical
    let k₀ := Nat.find hx₀k
    have hk₀S : (1 : ℝ) / ((k₀ : ℝ) + 1) ∈ S := Nat.find_spec hx₀k
    have hmax : ∀ x ∈ S, x ≤ (1 : ℝ) / ((k₀ : ℝ) + 1) := by
      intro x hxS
      rcases mem_VDown_iff.mp (hS hxS) with rfl | ⟨k, rfl⟩
      · positivity
      · have hk_ge : k₀ ≤ k := Nat.find_min' hx₀k hxS
        have hcast : ((k₀ : ℝ) + 1) ≤ ((k : ℝ) + 1) := by
          have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          linarith
        exact one_div_le_one_div_of_le (by positivity) hcast
    have heq : sSup S = (1 : ℝ) / ((k₀ : ℝ) + 1) :=
      le_antisymm (csSup_le hne hmax) (le_csSup (VDown.bddAbove hS) hk₀S)
    exact heq ▸ hk₀S

theorem valid_cUpFormula_VUp (P : L.Relations 1) : Valid VUp (cUpFormula P) :=
  valid_cUpFormula_of_inf_attained P VUp_inf_attained

theorem valid_cDownFormula_VDown (P : L.Relations 1) : Valid VDown (cDownFormula P) :=
  valid_cDownFormula_of_sup_lt_one_attained P (fun S hS hne _ ↦ VDown_sup_attained S hS hne)

theorem not_valid_cUpFormula_VDown (P : L.Relations 1) : ¬Valid VDown (cUpFormula P) := by
  rw [valid_iff]
  intro hval
  let I : GInterp L VDown (ULift.{max u v} ℕ) :=
    { funMap := fun _ _ ↦ ⟨0⟩
      relMap := fun {k} _ args ↦
        if hk : k = 1 then (1 : ℝ) / (((args ⟨0, by omega⟩).down : ℝ) + 1) else 0
      relMap_mem := fun {k} _ args ↦ by
        split_ifs
        · exact mem_VDown_iff.mpr (Or.inr ⟨(args ⟨0, by omega⟩).down, rfl⟩)
        · exact VDown.zero_mem }
  have h1 := hval (ULift.{max u v} ℕ) I
  rw [GInterp.evalSentence_eq] at h1
  have h0 : ∀ u : ULift.{max u v} ℕ,
      Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u (0 : Fin 1) = u :=
    fun u ↦ Fin.snoc_last (α := fun _ ↦ ULift.{max u v} ℕ) u Fin.elim0
  have h2 : ∀ u w : ULift.{max u v} ℕ,
      Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ)
        (Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u) w (1 : Fin 2) = w :=
    fun u w ↦ Fin.snoc_last (α := fun _ ↦ ULift.{max u v} ℕ) w
      (Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u)
  simp only [cUpFormula, GInterp.eval_ex, GInterp.eval_imp,
    GInterp.eval_rel, GInterp.eval_all, GInterp.realizeTerm_var, Sum.elim_inr,
    h0, h2, I, dite_true] at h1
  have hinf : sInf (Set.range fun w : ULift.{max u v} ℕ ↦ (1 : ℝ) / ((w.down : ℝ) + 1)) = 0 := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / sInf (Set.range fun w : ULift.{max u v} ℕ ↦
        (1 : ℝ) / ((w.down : ℝ) + 1)))
      have hle := csInf_le (VDown.bddBelow_range (fun w : ULift.{max u v} ℕ ↦
        mem_VDown_iff.mpr (Or.inr ⟨w.down, rfl⟩))) (Set.mem_range_self (⟨N⟩ : ULift.{max u v} ℕ))
      have h1' : 1 / ((N : ℝ) + 1) < sInf (Set.range fun w : ULift.{max u v} ℕ ↦
          (1 : ℝ) / ((w.down : ℝ) + 1)) := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hgt).mp hN
        linarith
      linarith
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨w, rfl⟩; positivity
  rw [hinf] at h1
  have hzero : (fun u : ULift.{max u v} ℕ ↦
      goedelImp ((1 : ℝ) / ((u.down : ℝ) + 1)) 0) = fun _ ↦ 0 := by
    funext u
    exact goedelImp_of_gt (by positivity)
  rw [hzero] at h1
  have hsup0 : sSup (Set.range fun _ : ULift.{max u v} ℕ ↦ (0 : ℝ)) = 0 := by
    rw [Set.range_const, csSup_singleton]
  linarith

theorem not_valid_cUpFormula_VStd (P : L.Relations 1) : ¬Valid VStd (cUpFormula P) :=
  fun h ↦ not_valid_cUpFormula_VDown P (valid_anti (subset_VStd VDown) h)

theorem not_valid_cDownFormula_VStd (P : L.Relations 1) : ¬Valid VStd (cDownFormula P) := by
  rw [valid_iff]
  intro hval
  let I : GInterp L VStd (ULift.{max u v} ℕ) :=
    { funMap := fun _ _ ↦ ⟨0⟩
      relMap := fun {k} _ args ↦
        if hk : k = 1 then (1 : ℝ) / 2 - 1 / (2 * ((args ⟨0, by omega⟩).down : ℝ) + 4) else 0
      relMap_mem := fun {k} _ args ↦ by
        split_ifs
        · rw [mem_VStd_iff]
          refine ⟨?_, ?_⟩
          · have h1 : (1 : ℝ) / (2 * ((args ⟨0, by omega⟩).down : ℝ) + 4) ≤ 1 / 4 := by
              have hge : (4 : ℝ) ≤ 2 * ((args ⟨0, by omega⟩).down : ℝ) + 4 := by linarith
              exact one_div_le_one_div_of_le (by norm_num) hge
            linarith
          · have hpos : (0 : ℝ) ≤ 1 / (2 * ((args ⟨0, by omega⟩).down : ℝ) + 4) := by positivity
            linarith
        · exact VStd.zero_mem }
  have h1 := hval (ULift.{max u v} ℕ) I
  rw [GInterp.evalSentence_eq] at h1
  have h0 : ∀ u : ULift.{max u v} ℕ,
      Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u (0 : Fin 1) = u :=
    fun u ↦ Fin.snoc_last (α := fun _ ↦ ULift.{max u v} ℕ) u Fin.elim0
  have h2 : ∀ u w : ULift.{max u v} ℕ,
      Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ)
        (Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u) w (1 : Fin 2) = w :=
    fun u w ↦ Fin.snoc_last (α := fun _ ↦ ULift.{max u v} ℕ) w
      (Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u)
  simp only [cDownFormula, GInterp.eval_ex, GInterp.eval_imp,
    GInterp.eval_rel, GInterp.realizeTerm_var, Sum.elim_inr, h0, h2, I, dite_true] at h1
  let f : ULift.{max u v} ℕ → ℝ := fun u ↦ (1 : ℝ) / 2 - 1 / (2 * (u.down : ℝ) + 4)
  have hf_lt : ∀ u, f u < 1 / 2 := fun u ↦ by
    have hpos : (0 : ℝ) < 1 / (2 * (u.down : ℝ) + 4) := by positivity
    simp only [f]; linarith
  have hsup : sSup (Set.range f) = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩; exact le_of_lt (hf_lt u)
    · by_contra hlt
      push Not at hlt
      have hε : 0 < 1 / 2 - sSup (Set.range f) := by linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 / 2 - sSup (Set.range f)))
      have hbdd : BddAbove (Set.range f) := ⟨1 / 2, by rintro _ ⟨u, rfl⟩; exact le_of_lt (hf_lt u)⟩
      have hle : f ⟨N⟩ ≤ sSup (Set.range f) :=
        le_csSup hbdd (Set.mem_range_self (⟨N⟩ : ULift.{max u v} ℕ))
      have hinv : 1 / (2 * (N : ℝ) + 4) < 1 / 2 - sSup (Set.range f) := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hN
        linarith
      have hfN : f ⟨N⟩ = 1 / 2 - 1 / (2 * (N : ℝ) + 4) := rfl
      linarith
  change sSup (Set.range fun u ↦ goedelImp (sSup (Set.range f)) (f u)) = 1 at h1
  rw [hsup] at h1
  have hstep : ∀ u, goedelImp (1 / 2) (f u) = f u := fun u ↦ goedelImp_of_gt (hf_lt u)
  have hfun : (fun u ↦ goedelImp (1 / 2) (f u)) = f := funext hstep
  rw [hfun, hsup] at h1
  norm_num at h1

/-! ### Proposition 2 (`p - 1.2`, `main.tex:612-620`) -/

/-- Proposition 2(1) (`p - 1.2`, `main.tex:614`): `G_{m+1} ⊂neq G_m` for every `m ≥ 2`
(whenever the language has a unary relation symbol). -/
theorem goedelLogic_VFin_ssuperset_succ (P : L.Relations 1) (m : ℕ) (hm : 2 ≤ m) :
    GoedelLogic L (VFin (m + 1) (by omega)) ⊂ GoedelLogic L (VFin m hm) :=
  ⟨goedelLogic_anti (VFin_subset_succ m hm), fun hsub ↦
    not_valid_finUnaryFormula_VFin_succ P m hm
      ((mem_goedelLogic_iff _ _).mp (hsub ((mem_goedelLogic_iff _ _).mpr
        (valid_finUnaryFormula_VFin P m hm))))⟩

/-- Proposition 2(2a) (`p - 1.2`, `main.tex:615`): `G_↑ ⊂neq G_m` for every `m ≥ 2`. -/
theorem goedelLogic_VFin_ssuperset_VUp (P : L.Relations 1) (m : ℕ) (hm : 2 ≤ m) :
    GoedelLogic L VUp ⊂ GoedelLogic L (VFin m hm) :=
  ⟨goedelLogic_anti (VFin_subset_VUp m hm), fun hsub ↦
    not_valid_finUnaryFormula_VFin_succ P m hm
      ((mem_goedelLogic_iff _ _).mp (goedelLogic_anti (VFin_subset_VUp (m + 1) (by omega))
        (hsub ((mem_goedelLogic_iff _ _).mpr (valid_finUnaryFormula_VFin P m hm)))))⟩

/-- Proposition 2(2b) (`p - 1.2`, `main.tex:615`): `G_{[0,1]} ⊂neq G_↑`. -/
theorem goedelLogic_VUp_ssuperset_VStd (P : L.Relations 1) :
    GoedelLogic L VStd ⊂ GoedelLogic L VUp :=
  ⟨goedelLogic_anti (subset_VStd VUp), fun hsub ↦
    not_valid_cUpFormula_VStd P
      ((mem_goedelLogic_iff _ _).mp (hsub ((mem_goedelLogic_iff _ _).mpr
        (valid_cUpFormula_VUp P))))⟩

/-- Proposition 2(3a) (`p - 1.2`, `main.tex:616`): `G_↓ ⊂neq G_m` for every `m ≥ 2`. -/
theorem goedelLogic_VFin_ssuperset_VDown (P : L.Relations 1) (m : ℕ) (hm : 2 ≤ m) :
    GoedelLogic L VDown ⊂ GoedelLogic L (VFin m hm) :=
  ⟨goedelLogic_subset_VFin_of_infinite VDown_infinite m hm, fun hsub ↦
    not_valid_finUnaryFormula_VFin_succ P m hm
      ((mem_goedelLogic_iff _ _).mp
        (goedelLogic_subset_VFin_of_infinite VDown_infinite (m + 1) (by omega)
          (hsub ((mem_goedelLogic_iff _ _).mpr (valid_finUnaryFormula_VFin P m hm)))))⟩

/-- Proposition 2(3b) (`p - 1.2`, `main.tex:616`): `G_{[0,1]} ⊂neq G_↓`. -/
theorem goedelLogic_VDown_ssuperset_VStd (P : L.Relations 1) :
    GoedelLogic L VStd ⊂ GoedelLogic L VDown :=
  ⟨goedelLogic_anti (subset_VStd VDown), fun hsub ↦
    not_valid_cDownFormula_VStd P
      ((mem_goedelLogic_iff _ _).mp (hsub ((mem_goedelLogic_iff _ _).mpr
        (valid_cDownFormula_VDown P))))⟩

/-- Proposition 2(4) (`p - 1.2`, `main.tex:617-618`): `G_{[0,1]} = ⋂_V G_V` where `V` ranges over
all Gödel sets. -/
theorem goedelLogic_VStd_eq_iInter :
    GoedelLogic L VStd = ⋂ V : GoedelSet, GoedelLogic L V := by
  ext φ
  simp only [Set.mem_iInter, mem_goedelLogic_iff]
  exact ⟨fun h V ↦ valid_anti (subset_VStd V) h, fun h ↦ h VStd⟩

end Papers.arxiv_2512_05772
