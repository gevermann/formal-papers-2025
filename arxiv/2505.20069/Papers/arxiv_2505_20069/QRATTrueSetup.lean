module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.SequentGTrue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# True-QBF QRAT Proof System and Polynomial **G** Combinators

This module defines the satisfaction (true-QBF) QRAT proof system (`QRATTrueProof`,
`QRATTrueProves`, `QRATTrueProofBounded`) and establishes polynomial-size **G** combinators for
conjunctions, clauses, unit propagation (`gProof_of_upRefutes`), prefix lifting, homogeneous
quantifier-block moves, and witness substitutions used by `QRATTrue.lean` to prove the true-QBF
half of **Corollary 7 (`mainlncs.tex:2107`)**.

## Main definitions

- `Papers.arxiv_2505_20069.QRATTrueProof`, `Papers.arxiv_2505_20069.QRATTrueProves`,
  `Papers.arxiv_2505_20069.QRATTrueProofBounded`.

## Main results

- `Papers.arxiv_2505_20069.gProof_of_upRefutes`: **G** p-simulates unit-propagation refutations.
- `Papers.arxiv_2505_20069.g_step_shrink`, `Papers.arxiv_2505_20069.g_prenex_top`: prefix
  shrinking and base-case derivations in **G**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Satisfaction (True-QBF) QRAT Proof System -/

/-- A satisfaction (true-QBF) QRAT derivation `(P₀, φ₀) ⊢^s (P, φ)` reducing a true prenex QBF
toward the empty CNF `[]` via truth-preserving backward implications `Π' φ' ⊢ Π φ`:
- `add`: clause addition (dual of `DEL`);
- `ate`: asymmetric tautology elimination (dual of `ATA`);
- `qrate`: QRAT clause elimination on an existential pivot `l ∈ C` (dual of `QRATA`);
- `qratuAdd`: QRAT universal literal addition on a universal literal `u` (dual of `QRATU`);
- `shrinkPrefix`: removal of unused quantifiers (dual of `extendPrefix`). -/
inductive QRATTrueProof [DecidableEq V] (P₀ : PrenexPrefix V) (φ₀ : CNF V) :
    PrenexPrefix V → CNF V → ℕ → Prop
  | init : QRATTrueProof P₀ φ₀ P₀ φ₀ 0
  | add {P φ s C} :
      QRATTrueProof P₀ φ₀ P φ s →
      (∀ l ∈ C, l.1 ∈ P.toDQBFPrefix.allVars) →
      QRATTrueProof P₀ φ₀ P (C :: φ) (s + 1)
  | ate {P φ s C} :
      QRATTrueProof P₀ φ₀ P φ s →
      C ∈ φ →
      UPRefutes (C.map (fun l => [l.negate]) ++ φ.erase C) →
      QRATTrueProof P₀ φ₀ P (φ.erase C) (s + 1)
  | qrate {P φ s C l} :
      QRATTrueProof P₀ φ₀ P φ s →
      C ∈ φ → l ∈ C → (true, l.1) ∈ P.binders →
      (∀ D ∈ φ.erase C, l.negate ∈ D →
        UPRefutes (C.map (fun k => [k.negate]) ++
          (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ.erase C)) →
      QRATTrueProof P₀ φ₀ P (φ.erase C) (s + 1)
  | qratuAdd {P φ s C u} :
      QRATTrueProof P₀ φ₀ P φ s →
      C ∈ φ → (false, u.1) ∈ P.binders → u.negate ∉ C →
      (∀ D ∈ φ.erase C, u.negate ∈ D →
        UPRefutes (C.map (fun k => [k.negate]) ++
          (outerClauseQBF P u D).map (fun k => [k.negate]) ++ φ.erase C)) →
      QRATTrueProof P₀ φ₀ P ((u :: C) :: φ.erase C) (s + 1)
  | shrinkPrefix {P P' φ s} :
      QRATTrueProof P₀ φ₀ P φ s →
      P'.binders.Sublist P.binders →
      (∀ p ∈ P.binders, p ∉ P'.binders → ∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ p.2) →
      QRATTrueProof P₀ φ₀ P' φ (s + 1)

/-- `(P₀, φ₀)` has a satisfaction QRAT proof when it reduces to the empty CNF `[]`. -/
@[expose] def QRATTrueProves [DecidableEq V] (P₀ : PrenexPrefix V) (φ₀ : CNF V) : Prop :=
  ∃ P s, QRATTrueProof P₀ φ₀ P [] s

/-- A satisfaction QRAT derivation with an explicit uniform bound `W` on
`cnfSize φ + P.binders.length` at every intermediate state. -/
inductive QRATTrueProofBounded [DecidableEq V] (P₀ : PrenexPrefix V) (φ₀ : CNF V) (W : ℕ) :
    PrenexPrefix V → CNF V → ℕ → Prop
  | init : cnfSize φ₀ + P₀.binders.length ≤ W → QRATTrueProofBounded P₀ φ₀ W P₀ φ₀ 0
  | add {P φ s C} :
      QRATTrueProofBounded P₀ φ₀ W P φ s →
      (∀ l ∈ C, l.1 ∈ P.toDQBFPrefix.allVars) →
      cnfSize (C :: φ) + P.binders.length ≤ W →
      QRATTrueProofBounded P₀ φ₀ W P (C :: φ) (s + 1)
  | ate {P φ s C} :
      QRATTrueProofBounded P₀ φ₀ W P φ s →
      C ∈ φ →
      UPRefutes (C.map (fun l => [l.negate]) ++ φ.erase C) →
      QRATTrueProofBounded P₀ φ₀ W P (φ.erase C) (s + 1)
  | qrate {P φ s C l} :
      QRATTrueProofBounded P₀ φ₀ W P φ s →
      C ∈ φ → l ∈ C → (true, l.1) ∈ P.binders →
      (∀ D ∈ φ.erase C, l.negate ∈ D →
        UPRefutes (C.map (fun k => [k.negate]) ++
          (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ.erase C)) →
      QRATTrueProofBounded P₀ φ₀ W P (φ.erase C) (s + 1)
  | qratuAdd {P φ s C u} :
      QRATTrueProofBounded P₀ φ₀ W P φ s →
      C ∈ φ → (false, u.1) ∈ P.binders → u.negate ∉ C →
      (∀ D ∈ φ.erase C, u.negate ∈ D →
        UPRefutes (C.map (fun k => [k.negate]) ++
          (outerClauseQBF P u D).map (fun k => [k.negate]) ++ φ.erase C)) →
      cnfSize ((u :: C) :: φ.erase C) + P.binders.length ≤ W →
      QRATTrueProofBounded P₀ φ₀ W P ((u :: C) :: φ.erase C) (s + 1)
  | shrinkPrefix {P P' φ s} :
      QRATTrueProofBounded P₀ φ₀ W P φ s →
      P'.binders.Sublist P.binders →
      (∀ p ∈ P.binders, p ∉ P'.binders → ∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ p.2) →
      QRATTrueProofBounded P₀ φ₀ W P' φ (s + 1)

theorem QRATTrueProofBounded.mono [DecidableEq V] {P₀ P : PrenexPrefix V} {φ₀ φ : CNF V}
    {s W W' : ℕ} (h : QRATTrueProofBounded P₀ φ₀ W P φ s) (hle : W ≤ W') :
    QRATTrueProofBounded P₀ φ₀ W' P φ s := by
  induction h with
  | init hW => exact .init (hW.trans hle)
  | add _ h1 hW ih => exact .add ih h1 (hW.trans hle)
  | ate _ h1 h2 ih => exact .ate ih h1 h2
  | qrate _ h1 h2 h3 h4 ih => exact .qrate ih h1 h2 h3 h4
  | qratuAdd _ h1 h2 h3 h4 hW ih => exact .qratuAdd ih h1 h2 h3 h4 (hW.trans hle)
  | shrinkPrefix _ h1 h2 ih => exact .shrinkPrefix ih h1 h2

theorem QRATTrueProofBounded.toQRATTrueProof [DecidableEq V] {P₀ P : PrenexPrefix V}
    {φ₀ φ : CNF V} {s W : ℕ} (h : QRATTrueProofBounded P₀ φ₀ W P φ s) :
    QRATTrueProof P₀ φ₀ P φ s := by
  induction h with
  | init _ => exact .init
  | add _ h1 _ ih => exact .add ih h1
  | ate _ h1 h2 ih => exact .ate ih h1 h2
  | qrate _ h1 h2 h3 h4 ih => exact .qrate ih h1 h2 h3 h4
  | qratuAdd _ h1 h2 h3 h4 _ ih => exact .qratuAdd ih h1 h2 h3 h4
  | shrinkPrefix _ h1 h2 ih => exact .shrinkPrefix ih h1 h2

theorem QRATTrueProof.exists_bound [DecidableEq V] {P₀ P : PrenexPrefix V} {φ₀ φ : CNF V}
    {s : ℕ} (h : QRATTrueProof P₀ φ₀ P φ s) :
    ∃ W, QRATTrueProofBounded P₀ φ₀ W P φ s := by
  induction h with
  | init => exact ⟨_, .init le_rfl⟩
  | @add P φ _ C _ h1 ih =>
    obtain ⟨W, hW⟩ := ih
    exact ⟨max W (cnfSize (C :: φ) + P.binders.length),
      .add (hW.mono (le_max_left _ _)) h1 (le_max_right _ _)⟩
  | ate _ h1 h2 ih => obtain ⟨W, hW⟩ := ih; exact ⟨W, .ate hW h1 h2⟩
  | qrate _ h1 h2 h3 h4 ih => obtain ⟨W, hW⟩ := ih; exact ⟨W, .qrate hW h1 h2 h3 h4⟩
  | @qratuAdd P φ _ C u _ h1 h2 h3 h4 ih =>
    obtain ⟨W, hW⟩ := ih
    exact ⟨max W (cnfSize ((u :: C) :: φ.erase C) + P.binders.length),
      .qratuAdd (hW.mono (le_max_left _ _)) h1 h2 h3 h4 (le_max_right _ _)⟩
  | shrinkPrefix _ h1 h2 ih => obtain ⟨W, hW⟩ := ih; exact ⟨W, .shrinkPrefix hW h1 h2⟩

/-! ### 2. Polynomial **G** Combinators for Clauses, CNFs, and Unit Propagation -/

theorem gProofSize_append_qt (π₁ π₂ : List (GSequent ℕ)) :
    gProofSize (π₂ ++ π₁) + 1 = gProofSize π₂ + gProofSize π₁ := by
  simp only [gProofSize_eq_sum, List.map_append, List.sum_append]; omega

theorem gProofSize_cons_qt (s : GSequent ℕ) (π : List (GSequent ℕ)) :
    gProofSize (s :: π) = gSequentSize s + gProofSize π := by
  simp only [gProofSize_eq_sum, List.map_cons, List.sum_cons]; omega

theorem qbfSize_litToQBF_le (l : Literal ℕ) : (litToQBF l).size ≤ 2 := by
  rcases l with ⟨_, b⟩; cases b <;> simp [litToQBF_eq_ite, QBF.size]

theorem cnfLength_le_cnfSize_qt (φ : CNF ℕ) : φ.length ≤ cnfSize φ := by
  induction φ with
  | nil => simp [cnfSize_eq_sum]
  | cons C rest ih =>
    simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

theorem cnfSize_erase_le_qt (φ : CNF ℕ) (C : Clause ℕ) :
    cnfSize (φ.erase C) ≤ cnfSize φ := by
  induction φ with
  | nil => simp [cnfSize_eq_sum]
  | cons D rest ih =>
    simp only [List.erase_cons]
    split_ifs
    · simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons]; omega
    · simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem cnfToQBF_eq_foldr (φ : CNF ℕ) :
    (φ.map clauseToQBF).foldr QBF.and .top = cnfToQBF φ := by
  induction φ with
  | nil => rfl
  | cons C rest ih => simp only [List.map_cons, List.foldr_cons, cnfToQBF_cons, ih]

theorem qbfSize_foldr_and_le (Fs : List (QBF ℕ)) :
    (Fs.foldr QBF.and .top).size ≤ (Fs.map QBF.size).sum + Fs.length + 1 := by
  induction Fs with
  | nil => simp [QBF.size]
  | cons F rest ih =>
    simp only [List.foldr_cons, QBF.size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem qbfBoundVars_foldr_and (Fs : List (QBF ℕ))
    (h : ∀ F ∈ Fs, qbfBoundVars F = ∅) : qbfBoundVars (Fs.foldr QBF.and .top) = ∅ := by
  induction Fs with
  | nil => rfl
  | cons F rest ih =>
    simp only [List.foldr_cons, qbfBoundVars_and, h F List.mem_cons_self, Finset.empty_union]
    exact ih fun G hG => h G (List.mem_cons_of_mem _ hG)

theorem qbfFreeVars_foldr_and_subset (Fs : List (QBF ℕ)) {S : Finset ℕ}
    (h : ∀ F ∈ Fs, F.freeVars ⊆ S) : (Fs.foldr QBF.and .top).freeVars ⊆ S := by
  induction Fs with
  | nil => simp
  | cons F rest ih =>
    simp only [List.foldr_cons, QBF.freeVars_and]
    exact Finset.union_subset (h F List.mem_cons_self)
      (ih fun G hG => h G (List.mem_cons_of_mem _ hG))

theorem qbfSize_map_clause_sum_le (φ : CNF ℕ) :
    ((φ.map clauseToQBF).map QBF.size).sum ≤ 4 * cnfSize φ := by
  induction φ with
  | nil => simp [cnfSize_eq_sum]
  | cons C rest ih =>
    have := qbfSize_clauseToQBF_le C
    simp only [List.map_cons, List.sum_cons, cnfSize_eq_sum] at ih ⊢; omega

theorem prenexToQBF_append (bs₁ bs₂ : List (Bool × ℕ)) (A : QBF ℕ) :
    prenexToQBF (bs₁ ++ bs₂) A = prenexToQBF bs₁ (prenexToQBF bs₂ A) := by
  induction bs₁ with
  | nil => rfl
  | cons p rs ih => rcases p with ⟨q, v⟩; cases q <;> simp [ih]

theorem list_append_split_unique {bs₁ cs₁ bs₂ cs₂ : List (Bool × ℕ)} {q : Bool} {x : ℕ}
    (heq : cs₁ ++ (q, x) :: cs₂ = bs₁ ++ (q, x) :: bs₂)
    (hx1 : x ∉ cs₁.map Prod.snd) (hx2 : x ∉ bs₁.map Prod.snd) : cs₁ = bs₁ := by
  induction cs₁ generalizing bs₁ with
  | nil =>
    cases bs₁ with
    | nil => rfl
    | cons a as =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (by rw [← heq.1]; exact List.mem_cons_self) hx2
  | cons a as iha =>
    cases bs₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (by rw [heq.1]; exact List.mem_cons_self) hx1
    | cons b bs' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      congr 1
      exact iha htail (fun h => hx1 (List.mem_cons_of_mem _ h))
        (fun h => hx2 (List.mem_cons_of_mem _ h))

/-- Project a single conjunct `F ∈ Fs` from `Fs.foldr QBF.and .top`. -/
theorem g_proj_and_list (Fs : List (QBF ℕ)) {F : QBF ℕ} (hF : F ∈ Fs) :
    ∃ π : List (GSequent ℕ), GProof π ∧ ([Fs.foldr QBF.and .top], [F]) ∈ π ∧
      gProofSize π ≤ 4 * (Fs.length + 1) * ((Fs.map QBF.size).sum + 2) := by
  induction Fs with
  | nil => simp at hF
  | cons G rest ih =>
    have hlen : (G :: rest).length ≤ ((G :: rest).map QBF.size).sum :=
      list_length_le_qbfSize_sum (G :: rest)
    have hszAll := qbfSize_foldr_and_le (G :: rest)
    rcases List.mem_cons.1 hF with rfl | hFr
    · have hp : GProof [([(F :: rest).foldr QBF.and .top], [F]), ([F], [F])] :=
        (GProof.nil.id F).andL2 List.mem_cons_self
      refine ⟨_, hp, List.mem_cons_self, ?_⟩
      simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_cons] at hszAll ⊢
      nlinarith
    · obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ih hFr
      have hp : GProof (([(G :: rest).foldr QBF.and .top], [F]) :: π₀) := hp₀.andL1 hm₀
      have hFsz : F.size ≤ (rest.map QBF.size).sum := by
        have hmem_sum : ∀ xs : List (QBF ℕ), F ∈ xs → F.size ≤ (xs.map QBF.size).sum := by
          intro xs hxs
          induction xs with
          | nil => simp at hxs
          | cons H rs ihr =>
            rcases List.mem_cons.1 hxs with rfl | h'
            · simp
            · have := ihr h'; simp only [List.map_cons, List.sum_cons]; omega
        exact hmem_sum rest hFr
      refine ⟨_, hp, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      have hG1 : 1 ≤ G.size := qbfSize_pos_g G
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_cons] at hszAll hsz₀ ⊢
      have hstep : 4 * (rest.length + 1) * ((rest.map QBF.size).sum + 2) ≤
          4 * (rest.length + 1) * (G.size + (rest.map QBF.size).sum + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- Project a single conjunct `clauseToQBF C` from `cnfToQBF φ` when `C ∈ φ`. -/
theorem g_proj_cnf (φ : CNF ℕ) {C : Clause ℕ} (hC : C ∈ φ) :
    ∃ π : List (GSequent ℕ), GProof π ∧ ([cnfToQBF φ], [clauseToQBF C]) ∈ π ∧
      gProofSize π ≤ 32 * (cnfSize φ + 1) ^ 2 := by
  obtain ⟨π, hp, hm, hsz⟩ := g_proj_and_list (φ.map clauseToQBF) (List.mem_map.2 ⟨C, hC, rfl⟩)
  rw [cnfToQBF_eq_foldr] at hm
  refine ⟨π, hp, hm, ?_⟩
  have h1 : (φ.map clauseToQBF).length ≤ cnfSize φ := by
    rw [List.length_map]; exact cnfLength_le_cnfSize_qt φ
  have h2 := qbfSize_map_clause_sum_le φ
  nlinarith

/-- Conjunction introduction on the right: given derivations of `(Γ, F :: Ψ)` for all `F ∈ Fs`
with uniform size bound `M`, derive `(Γ, Fs.foldr QBF.and .top :: Ψ)`. -/
theorem g_andR_list {Γ Ψ : List (QBF ℕ)} (Fs : List (QBF ℕ)) (M : ℕ) (hM : 1 ≤ M)
    (hFs : ∀ F ∈ Fs, ∃ π : List (GSequent ℕ), GProof π ∧ (Γ, F :: Ψ) ∈ π ∧ gProofSize π ≤ M) :
    let conjF := Fs.foldr QBF.and .top
    ∃ π : List (GSequent ℕ), GProof π ∧ (Γ, conjF :: Ψ) ∈ π ∧
      gProofSize π ≤ (Fs.length + 1) * (M + 8 * ((Γ.map QBF.size).sum + (Ψ.map QBF.size).sum +
        (Fs.map QBF.size).sum + 4)) := by
  induction Fs with
  | nil =>
    have hp : GProof ((Γ, .top :: Ψ) :: (Γ, [.top]) :: ([], [.top]) :: []) :=
      ((GProof.nil.topR.subL List.mem_cons_self (List.nil_subset _)).subR List.mem_cons_self
        (fun F hF => by rw [List.mem_singleton.1 hF]; exact List.mem_cons_self))
    refine ⟨_, hp, List.mem_cons_self, ?_⟩
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,
      QBF.size, List.length_nil]
    nlinarith
  | cons F rest ih =>
    obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := hFs F List.mem_cons_self
    obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ := ih fun G hG => hFs G (List.mem_cons_of_mem _ hG)
    set R := rest.foldr QBF.and .top
    have hRsz := qbfSize_foldr_and_le rest
    have hlenR : rest.length ≤ (rest.map QBF.size).sum := list_length_le_qbfSize_sum rest
    have happ : GProof (π₁ ++ π₂) := hp₂.append hp₁
    have h1 : GProof ((Γ ++ Γ, .and F R :: (Ψ ++ Ψ)) :: (π₁ ++ π₂)) :=
      happ.andR (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
    have h2 : GProof ((Γ, .and F R :: (Ψ ++ Ψ)) :: (Γ ++ Γ, .and F R :: (Ψ ++ Ψ)) :: (π₁ ++ π₂)) :=
      h1.subL List.mem_cons_self (fun A hA => by rcases List.mem_append.1 hA with h | h <;> exact h)
    have h3 : GProof ((Γ, .and F R :: Ψ) :: (Γ, .and F R :: (Ψ ++ Ψ)) ::
        (Γ ++ Γ, .and F R :: (Ψ ++ Ψ)) :: (π₁ ++ π₂)) :=
      h2.subR List.mem_cons_self (fun A hA => by
        rcases List.mem_cons.1 hA with rfl | hA
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (by rcases List.mem_append.1 hA with h | h <;> exact h))
    refine ⟨_, h3, List.mem_cons_self, ?_⟩
    rw [gProofSize_cons_qt, gProofSize_cons_qt, gProofSize_cons_qt]
    have hsumApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
      have := gProofSize_append_qt π₂ π₁; omega
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      QBF.size, List.length_cons] at hsz₂ ⊢
    have hrest_le : (rest.length + 1) * (M + 8 * ((Γ.map QBF.size).sum + (Ψ.map QBF.size).sum +
        (rest.map QBF.size).sum + 4)) ≤
        (rest.length + 1) * (M + 8 * ((Γ.map QBF.size).sum + (Ψ.map QBF.size).sum +
        (F.size + (rest.map QBF.size).sum) + 4)) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

/-- Clause weakening in **G**: if `C₁ ⊆ C₂`, derive `([clauseToQBF C₁], [clauseToQBF C₂])`. -/
theorem g_clause_weaken {C₁ C₂ : Clause ℕ} (hsub : ∀ l ∈ C₁, l ∈ C₂) :
    ∃ π : List (GSequent ℕ), GProof π ∧ ([clauseToQBF C₁], [clauseToQBF C₂]) ∈ π ∧
      gProofSize π ≤ 16 * (C₁.length + C₂.length + 1) ^ 3 := by
  have hlit : ∀ (C : Clause ℕ) (l : Literal ℕ), l ∈ C →
      ∃ π : List (GSequent ℕ), GProof π ∧ ([litToQBF l], [clauseToQBF C]) ∈ π ∧
        gProofSize π ≤ 8 * (C.length + 1) ^ 2 := by
    intro C l hl
    induction C with
    | nil => simp at hl
    | cons r rest ihr =>
      have hszr := qbfSize_clauseToQBF_le rest
      have hszl := qbfSize_litToQBF_le l
      have hszr0 := qbfSize_litToQBF_le r
      rcases List.mem_cons.1 hl with rfl | hlr
      · have hp : GProof [([litToQBF l], [clauseToQBF (l :: rest)]),
            ([litToQBF l], [litToQBF l])] :=
          (GProof.nil.id (litToQBF l)).orR2 List.mem_cons_self
        refine ⟨_, hp, List.mem_cons_self, ?_⟩
        simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons,
          List.sum_nil, clauseToQBF_cons, QBF.size, List.length_cons]
        nlinarith
      · obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ihr hlr
        have hp : GProof (([litToQBF l], [clauseToQBF (r :: rest)]) :: π₀) := hp₀.orR1 hm₀
        refine ⟨_, hp, List.mem_cons_self, ?_⟩
        rw [gProofSize_cons_qt]
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          clauseToQBF_cons, QBF.size, List.length_cons] at hsz₀ ⊢
        nlinarith
  induction C₁ with
  | nil =>
    have hp : GProof [([.bot], [clauseToQBF C₂]), ([.bot], [])] :=
      GProof.nil.botL.subR List.mem_cons_self (List.nil_subset _)
    refine ⟨_, hp, List.mem_cons_self, ?_⟩
    have hle : C₂.length + 1 ≤ (C₂.length + 1) ^ 3 := by
      have h1 : 1 ≤ C₂.length + 1 := Nat.succ_pos _
      have h2 : C₂.length + 1 ≤ (C₂.length + 1) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_right _ h1
      exact h2.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h1)
    have := qbfSize_clauseToQBF_le C₂
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, QBF.size, List.length_nil, Nat.zero_add]
    omega
  | cons l rest ih =>
    obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := hlit C₂ l (hsub l List.mem_cons_self)
    obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ := ih fun r hr => hsub r (List.mem_cons_of_mem _ hr)
    have happ : GProof (π₁ ++ π₂) := hp₂.append hp₁
    have h1 : GProof (([clauseToQBF (l :: rest)], [clauseToQBF C₂, clauseToQBF C₂]) ::
        (π₁ ++ π₂)) :=
      happ.orL (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
    have h2 : GProof (([clauseToQBF (l :: rest)], [clauseToQBF C₂]) ::
        ([clauseToQBF (l :: rest)], [clauseToQBF C₂, clauseToQBF C₂]) :: (π₁ ++ π₂)) :=
      h1.subR List.mem_cons_self (fun A hA => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
    refine ⟨_, h2, List.mem_cons_self, ?_⟩
    rw [gProofSize_cons_qt, gProofSize_cons_qt]
    have hsumApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
      have := gProofSize_append_qt π₂ π₁; omega
    have hszL := qbfSize_clauseToQBF_le (l :: rest)
    have hszR := qbfSize_clauseToQBF_le C₂
    have hsq : (C₂.length + 1) ^ 2 ≤ (rest.length + C₂.length + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hcub : (rest.length + 1 + C₂.length + 1) ^ 3 =
        (rest.length + C₂.length + 1) ^ 3 + 3 * (rest.length + C₂.length + 1) ^ 2 +
          3 * (rest.length + C₂.length + 1) + 1 := by ring
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons] at hszL hsz₂ ⊢
    nlinarith

/-- Strip negated literal `l.negate` from `clauseToQBF C` given `litToQBF l`. -/
theorem g_strip_neg_lit (l : Literal ℕ) (C : Clause ℕ) :
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([litToQBF l, clauseToQBF C], [clauseToQBF (C.filter (· ≠ l.negate))]) ∈ π ∧
      gProofSize π ≤ 32 * (C.length + 1) ^ 2 := by
  have hbot : ∀ r : Literal ℕ, r = l.negate →
      ∃ π : List (GSequent ℕ), GProof π ∧ ([litToQBF l, litToQBF r], []) ∈ π ∧
        gProofSize π ≤ 16 := by
    intro r hr; subst hr
    rcases l with ⟨v, b⟩
    cases b
    · have hp : GProof [([.not (.var v), .var v], []), ([.var v], [.var v])] :=
        (GProof.nil.id (.var v)).negL List.mem_cons_self
      refine ⟨_, hp, List.mem_cons_self, ?_⟩
      simp [gProofSize_eq_sum, gSequentSize_eq_sum, QBF.size]
    · have hp : GProof [([.var v, .not (.var v)], []), ([.not (.var v), .var v], []),
          ([.var v], [.var v])] :=
        ((GProof.nil.id (.var v)).negL List.mem_cons_self).subL List.mem_cons_self (fun F hF => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
      refine ⟨_, hp, List.mem_cons_self, ?_⟩
      simp [gProofSize_eq_sum, gSequentSize_eq_sum, QBF.size]
  induction C with
  | nil =>
    have hp' : GProof [([litToQBF l, .bot], [.bot]), ([litToQBF l, .bot], []), ([.bot], [])] :=
      (GProof.nil.botL.subL List.mem_cons_self (fun F hF => by
        rw [List.mem_singleton.1 hF]; exact List.mem_cons_of_mem _ List.mem_cons_self)).subR
        List.mem_cons_self (List.nil_subset _)
    refine ⟨_, hp', List.mem_cons_self, ?_⟩
    have hszl := qbfSize_litToQBF_le l
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, QBF.size, List.length_nil]
    nlinarith
  | cons r rest ih =>
    obtain ⟨πr, hpr, hmr, hszr⟩ := ih
    set Cf := rest.filter (· ≠ l.negate)
    have hflen : Cf.length ≤ rest.length := List.length_filter_le _ _
    have hszl := qbfSize_litToQBF_le l
    have hszr0 := qbfSize_litToQBF_le r
    have hszCf := qbfSize_clauseToQBF_le Cf
    have hszRest := qbfSize_clauseToQBF_le rest
    by_cases hrl : r = l.negate
    · have hfeq : (r :: rest).filter (· ≠ l.negate) = Cf := by simp [Cf, hrl]
      rw [hfeq]
      obtain ⟨πb, hpb, hmb, hszb⟩ := hbot r hrl
      have h1 : GProof (([litToQBF r, litToQBF l], []) :: πb) :=
        hpb.subL hmb (fun F hF => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
      have h2 : GProof (([clauseToQBF rest, litToQBF l], [clauseToQBF Cf]) :: πr) :=
        hpr.subL hmr (fun F hF => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
      have happ := h2.append h1
      have h3 : GProof (([clauseToQBF (r :: rest), litToQBF l, litToQBF l], [clauseToQBF Cf]) ::
          _) :=
        happ.orL (List.mem_append_left _ List.mem_cons_self)
          (List.mem_append_right _ List.mem_cons_self)
      have h4 : GProof (([litToQBF l, clauseToQBF (r :: rest)], [clauseToQBF Cf]) :: _) :=
        h3.subL List.mem_cons_self (fun F hF => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢
          rcases hF with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl)
      refine ⟨_, h4, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      have hApp : gProofSize ((([litToQBF r, litToQBF l], []) :: πb) ++
          (([clauseToQBF rest, litToQBF l], [clauseToQBF Cf]) :: πr)) ≤
          gProofSize (([litToQBF r, litToQBF l], []) :: πb) +
          gProofSize (([clauseToQBF rest, litToQBF l], [clauseToQBF Cf]) :: πr) := by
        have := gProofSize_append_qt (([clauseToQBF rest, litToQBF l], [clauseToQBF Cf]) :: πr)
          (([litToQBF r, litToQBF l], []) :: πb); omega
      rw [gProofSize_cons_qt, gProofSize_cons_qt] at hApp
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        clauseToQBF_cons, QBF.size, List.length_cons] at hApp hszr ⊢
      nlinarith
    · have hfeq : (r :: rest).filter (· ≠ l.negate) = r :: Cf := by simp [Cf, hrl]
      rw [hfeq]
      let πA : List (GSequent ℕ) :=
        ([litToQBF r], [clauseToQBF (r :: Cf)]) :: ([litToQBF r], [litToQBF r]) :: []
      let πB : List (GSequent ℕ) :=
        ([clauseToQBF rest, litToQBF l], [clauseToQBF (r :: Cf)]) ::
          ([clauseToQBF rest, litToQBF l], [clauseToQBF Cf]) :: πr
      have h1 : GProof πA := (GProof.nil.id (litToQBF r)).orR2 List.mem_cons_self
      have h2 : GProof πB :=
        (hpr.subL hmr (fun F hF => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)).orR1
          List.mem_cons_self
      have happ : GProof (πA ++ πB) := h2.append h1
      have h3 : GProof (([clauseToQBF (r :: rest), litToQBF l],
          [clauseToQBF (r :: Cf), clauseToQBF (r :: Cf)]) :: (πA ++ πB)) :=
        happ.orL (List.mem_append_left _ List.mem_cons_self)
          (List.mem_append_right _ List.mem_cons_self)
      have h4 : GProof (([litToQBF l, clauseToQBF (r :: rest)],
          [clauseToQBF (r :: Cf), clauseToQBF (r :: Cf)]) ::
          ([clauseToQBF (r :: rest), litToQBF l],
            [clauseToQBF (r :: Cf), clauseToQBF (r :: Cf)]) :: (πA ++ πB)) :=
        h3.subL List.mem_cons_self (fun F hF => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.symm)
      have h5 : GProof (([litToQBF l, clauseToQBF (r :: rest)], [clauseToQBF (r :: Cf)]) ::
          ([litToQBF l, clauseToQBF (r :: rest)],
            [clauseToQBF (r :: Cf), clauseToQBF (r :: Cf)]) ::
          ([clauseToQBF (r :: rest), litToQBF l],
            [clauseToQBF (r :: Cf), clauseToQBF (r :: Cf)]) :: (πA ++ πB)) :=
        h4.subR List.mem_cons_self (fun F hF => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; exact hF.elim id id)
      refine ⟨_, h5, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt, gProofSize_cons_qt, gProofSize_cons_qt]
      have hApp : gProofSize (πA ++ πB) ≤ gProofSize πA + gProofSize πB := by
        have := gProofSize_append_qt πB πA; omega
      have hszA : gProofSize πA ≤ 3 * rest.length + 16 := by
        have h1 : gProofSize πA =
            gSequentSize ([litToQBF r], [clauseToQBF (r :: Cf)]) +
            gSequentSize ([litToQBF r], [litToQBF r]) + 1 := by simp [πA, gProofSize_eq_sum]
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          clauseToQBF_cons, QBF.size] at h1
        omega
      have hszB : gProofSize πB ≤ 12 * rest.length + 20 + gProofSize πr := by
        have h1 : gProofSize πB =
            gSequentSize ([clauseToQBF rest, litToQBF l], [clauseToQBF (r :: Cf)]) +
            gSequentSize ([clauseToQBF rest, litToQBF l], [clauseToQBF Cf]) + gProofSize πr := by
          simp only [πB, gProofSize_cons_qt]; omega
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          clauseToQBF_cons, QBF.size] at h1
        omega
      have hszTop :
          gSequentSize ([litToQBF l, clauseToQBF (r :: rest)], [clauseToQBF (r :: Cf)]) +
          gSequentSize ([litToQBF l, clauseToQBF (r :: rest)],
            [clauseToQBF (r :: Cf), clauseToQBF (r :: Cf)]) +
          gSequentSize ([clauseToQBF (r :: rest), litToQBF l],
            [clauseToQBF (r :: Cf), clauseToQBF (r :: Cf)]) ≤ 24 * rest.length + 48 := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          clauseToQBF_cons, QBF.size]
        omega
      have hsq : 32 * ((r :: rest).length + 1) ^ 2 =
          32 * (rest.length + 1) ^ 2 + 64 * rest.length + 96 := by
        simp only [List.length_cons]; ring
      omega

/-- Unit propagation simulation in **G**: if `UPRefutes φ`, then `([cnfToQBF φ], [])` has a **G**
derivation of size `O((cnfSize φ + 1)^4)`. -/
theorem gProof_of_upRefutes (φ : CNF ℕ) (hup : UPRefutes φ) :
    ∃ π : List (GSequent ℕ), GProof π ∧ ([cnfToQBF φ], []) ∈ π ∧
      gProofSize π ≤ 128 * (cnfSize φ + 1) ^ 4 := by
  induction φ using CNF.unitPropagate_ind with
  | base φ hnone =>
    rw [upRefutes_iff_mem_unitPropagate, show φ.unitPropagate = φ from by
      unfold CNF.unitPropagate CNF.unitPropagateWithTrail
      cases hlen : φ.length with
      | zero => rfl
      | succ k => simp [CNF.unitPropagateWithTrailAux, hnone]] at hup
    obtain ⟨πp, hpp, hmp, hszp⟩ := g_proj_cnf φ hup
    have h1 : GProof (([.bot], []) :: πp) := hpp.botL
    have h2 : GProof (([cnfToQBF φ], []) :: ([.bot], []) :: πp) := by
      have hc := h1.cut (Γ := [cnfToQBF φ]) (Λ := []) (Ψ := []) (Δ := []) (A := .bot)
        (List.mem_cons_of_mem _ hmp) List.mem_cons_self
      simpa only [List.append_nil] using hc
    refine ⟨_, h2, List.mem_cons_self, ?_⟩
    rw [gProofSize_cons_qt, gProofSize_cons_qt]
    have hszφ := qbfSize_cnfToQBF_le φ
    have hN1 : 1 ≤ cnfSize φ + 1 := Nat.succ_pos _
    have hsq : (cnfSize φ + 1) ^ 2 ≤ (cnfSize φ + 1) ^ 4 := by
      have h1' : (cnfSize φ + 1) ^ 2 ≤ (cnfSize φ + 1) ^ 3 := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
      exact h1'.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1)
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      QBF.size]
    nlinarith
  | step φ l hsome ih =>
    rw [upRefutes_iff_mem_unitPropagate, unitPropagate_eq_of_findUnit?_some hsome] at hup
    have hunit : [l] ∈ φ := CNF.mem_of_findUnit?_eq_some hsome
    obtain ⟨πr, hpr, hmr, hszr⟩ := ih hup
    set ψ := φ.restrict l.1 l.2
    have hψ_sz_lt : cnfSize ψ + 1 ≤ cnfSize φ := by
      have hle_tail : ∀ ys : CNF ℕ, cnfSize (ys.restrict l.1 l.2) ≤ cnfSize ys := by
        intro ys; induction ys with
        | nil => simp [CNF.restrict, cnfSize_eq_sum]
        | cons D ds ihd =>
          simp only [CNF.restrict, List.filter_cons, cnfSize_eq_sum] at ihd ⊢
          split_ifs
          · simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (Nat.add_le_add_right (List.length_filter_le _ D) 1) ihd
          · simp only [List.map_cons, List.sum_cons]; omega
      have haux : ∀ xs : CNF ℕ, [l] ∈ xs → cnfSize (xs.restrict l.1 l.2) + 1 ≤ cnfSize xs := by
        intro xs hmem
        induction xs with
        | nil => simp at hmem
        | cons C rs ihr =>
          rcases List.mem_cons.1 hmem with rfl | hmr'
          · have hdrop : decide (¬ (l.1, l.2) ∈ ([l] : Clause ℕ)) = false := by simp
            simp only [CNF.restrict, List.filter_cons, hdrop, Bool.false_eq_true, ↓reduceIte,
              cnfSize_eq_sum, List.map_cons, List.sum_cons, List.length_singleton]
            have := hle_tail rs; simp only [CNF.restrict, cnfSize_eq_sum] at this; omega
          · have := ihr hmr'
            simp only [CNF.restrict, List.filter_cons, cnfSize_eq_sum] at this ⊢
            split_ifs
            · simp only [List.map_cons, List.sum_cons]
              have hfl := List.length_filter_le (fun x => decide (x ≠ (l.1, !l.2))) C
              have hstep := Nat.add_le_add (Nat.add_le_add_right hfl 1) this
              omega
            · simp only [List.map_cons, List.sum_cons]; omega
      exact haux φ hunit
    set N := cnfSize φ
    have hNpos : 1 ≤ N := by omega
    have hszφ := qbfSize_cnfToQBF_le φ
    have hszψ := qbfSize_cnfToQBF_le ψ
    have hszl := qbfSize_litToQBF_le l
    obtain ⟨πu, hpu, hmu, hszu⟩ := g_proj_cnf φ hunit
    have hu1 := hpu.id (litToQBF l)
    have hu2 := hu1.botL
    have hu3 := hu2.subR List.mem_cons_self (List.nil_subset [litToQBF l])
    have hu4 := hu3.orL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
    have hu5 : GProof (([clauseToQBF [l]], [litToQBF l]) :: _) :=
      hu4.subR List.mem_cons_self (fun A hA => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA ⊢
        exact hA.elim id id)
    have hu6 := hu5.cut (Γ := [cnfToQBF φ]) (Λ := []) (Ψ := []) (Δ := [litToQBF l])
      (A := clauseToQBF [l])
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmu))))) List.mem_cons_self
    simp only [List.append_nil, List.nil_append] at hu6
    have hM_each : ∀ F ∈ ψ.map clauseToQBF,
        ∃ π : List (GSequent ℕ), GProof π ∧ ([litToQBF l, cnfToQBF φ], [F]) ∈ π ∧
          gProofSize π ≤ 80 * (N + 1) ^ 2 := by
      intro F hF
      obtain ⟨D, hDψ, rfl⟩ := List.mem_map.1 hF
      simp only [ψ, CNF.restrict, List.mem_map, List.mem_filter, decide_eq_true_eq] at hDψ
      obtain ⟨C, ⟨hCφ, _⟩, rfl⟩ := hDψ
      have hneg_eq : (fun x : Literal ℕ => decide (x ≠ (l.1, !l.2))) = (· ≠ l.negate) := by
        funext x; rcases l with ⟨v, b⟩; rfl
      rw [hneg_eq]
      obtain ⟨πc, hpc, hmc, hszc⟩ := g_proj_cnf φ hCφ
      obtain ⟨πs, hps, hms, hszs⟩ := g_strip_neg_lit l C
      have hs1 : GProof (([clauseToQBF C, litToQBF l],
          [clauseToQBF (C.filter (· ≠ l.negate))]) :: πs) :=
        hps.subL hms (fun A hA => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
      let πstep : List (GSequent ℕ) :=
        πc ++ (([clauseToQBF C, litToQBF l], [clauseToQBF (C.filter (· ≠ l.negate))]) :: πs)
      have happ : GProof πstep := hs1.append hpc
      have hs2 : GProof (([cnfToQBF φ, litToQBF l],
          [clauseToQBF (C.filter (· ≠ l.negate))]) :: πstep) := by
        have hc := happ.cut (Γ := [cnfToQBF φ]) (Λ := [litToQBF l]) (Ψ := [])
          (Δ := [clauseToQBF (C.filter (· ≠ l.negate))]) (A := clauseToQBF C)
          (List.mem_append_left _ hmc) (List.mem_append_right _ List.mem_cons_self)
        simpa only [List.nil_append, List.cons_append] using hc
      have hs3 : GProof (([litToQBF l, cnfToQBF φ],
          [clauseToQBF (C.filter (· ≠ l.negate))]) ::
          ([cnfToQBF φ, litToQBF l], [clauseToQBF (C.filter (· ≠ l.negate))]) :: πstep) :=
        hs2.subL List.mem_cons_self (fun A hA => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
      refine ⟨_, hs3, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      have hApp : gProofSize πstep ≤
          gProofSize πc + gProofSize (([clauseToQBF C, litToQBF l],
            [clauseToQBF (C.filter (· ≠ l.negate))]) :: πs) := by
        have := gProofSize_append_qt
          (([clauseToQBF C, litToQBF l], [clauseToQBF (C.filter (· ≠ l.negate))]) :: πs) πc
        dsimp only [πstep]; omega
      rw [gProofSize_cons_qt] at hApp
      have hClen : C.length ≤ N := clause_length_le_cnfSize hCφ
      have hFlen : (C.filter (· ≠ l.negate)).length ≤ C.length := List.length_filter_le _ _
      have hszC := qbfSize_clauseToQBF_le C
      have hszCf := qbfSize_clauseToQBF_le (C.filter (· ≠ l.negate))
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at hApp ⊢
      nlinarith
    obtain ⟨πall, hpall, hmall, hszall⟩ :=
      g_andR_list (Γ := [litToQBF l, cnfToQBF φ]) (Ψ := []) (ψ.map clauseToQBF)
        (80 * (N + 1) ^ 2) (by nlinarith) hM_each
    rw [cnfToQBF_eq_foldr] at hmall
    let πu_fin : List (GSequent ℕ) :=
      ([cnfToQBF φ], [litToQBF l]) ::
      ([clauseToQBF [l]], [litToQBF l]) ::
      ([(litToQBF l).or .bot], [litToQBF l] ++ [litToQBF l]) ::
      ([.bot], [litToQBF l]) :: ([.bot], []) :: ([litToQBF l], [litToQBF l]) :: πu
    have hu6' : GProof πu_fin := hu6
    have hc1_app : GProof (πu_fin ++ πall) := hpall.append hu6'
    have hc1 : GProof (([cnfToQBF φ, cnfToQBF φ], [cnfToQBF ψ]) :: (πu_fin ++ πall)) := by
      have hc := hc1_app.cut (Γ := [cnfToQBF φ]) (Λ := [cnfToQBF φ]) (Ψ := [])
        (Δ := [cnfToQBF ψ]) (A := litToQBF l) (List.mem_append_left _ List.mem_cons_self)
        (List.mem_append_right _ hmall)
      simpa only [List.nil_append, List.cons_append] using hc
    let πc2 : List (GSequent ℕ) :=
      ([cnfToQBF φ], [cnfToQBF ψ]) ::
      ([cnfToQBF φ, cnfToQBF φ], [cnfToQBF ψ]) :: (πu_fin ++ πall)
    have hc2 : GProof πc2 :=
      hc1.subL List.mem_cons_self (fun A hA => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
    have hc3_app : GProof (πc2 ++ πr) := hpr.append hc2
    have hc3 : GProof (([cnfToQBF φ], []) :: (πc2 ++ πr)) := by
      have hc := hc3_app.cut (Γ := [cnfToQBF φ]) (Λ := []) (Ψ := []) (Δ := []) (A := cnfToQBF ψ)
        (List.mem_append_left _ List.mem_cons_self) (List.mem_append_right _ hmr)
      simpa only [List.append_nil] using hc
    refine ⟨_, hc3, List.mem_cons_self, ?_⟩
    have hψlen : (ψ.map clauseToQBF).length ≤ N := by
      rw [List.length_map]; exact (cnfLength_le_cnfSize_qt ψ).trans (by omega)
    have hψsum : ((ψ.map clauseToQBF).map QBF.size).sum ≤ 4 * N :=
      (qbfSize_map_clause_sum_le ψ).trans (by omega)
    have hszall' : gProofSize πall ≤ (N + 1) * (80 * (N + 1) ^ 2 + 8 * (12 * N + 12)) := by
      refine hszall.trans ?_
      have h1 : (ψ.map clauseToQBF).length + 1 ≤ N + 1 := by omega
      have h2 : 80 * (N + 1) ^ 2 + 8 * (([litToQBF l, cnfToQBF φ].map QBF.size).sum +
          (([] : List (QBF ℕ)).map QBF.size).sum + ((ψ.map clauseToQBF).map QBF.size).sum + 4) ≤
          80 * (N + 1) ^ 2 + 8 * (12 * N + 12) := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      exact Nat.mul_le_mul h1 h2
    have hpow4 : (cnfSize ψ + 1) ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hψ_sz_lt 4
    have hdiff : 128 * (N + 1) ^ 4 = 128 * N ^ 4 + 512 * N ^ 3 + 768 * N ^ 2 + 512 * N + 128 := by
      ring
    have hApp1 : gProofSize (πc2 ++ πr) ≤ gProofSize πc2 + gProofSize πr := by
      have := gProofSize_append_qt πr πc2; omega
    have hApp2 : gProofSize (πu_fin ++ πall) ≤ gProofSize πu_fin + gProofSize πall := by
      have := gProofSize_append_qt πall πu_fin; omega
    rw [gProofSize_cons_qt]
    refine (Nat.add_le_add_left hApp1 _).trans ?_
    dsimp only [πc2]
    rw [gProofSize_cons_qt, gProofSize_cons_qt]
    refine (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
      hApp2 _) _) _) _).trans ?_
    dsimp only [πu_fin]
    simp only [gProofSize_cons_qt, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.cons_append, List.nil_append, clauseToQBF_cons, clauseToQBF_nil,
        QBF.size] at hszu ⊢
    nlinarith

/-- Convert `UPRefutes (C.map (fun l => [l.negate]) ++ ψ)` into a **G** derivation of
`([cnfToQBF ψ], [clauseToQBF C])`. -/
theorem g_upRefutes_to_clause (C : Clause ℕ) (ψ : CNF ℕ)
    (hup : UPRefutes (C.map (fun l => [l.negate]) ++ ψ)) :
    ∃ π : List (GSequent ℕ), GProof π ∧ ([cnfToQBF ψ], [clauseToQBF C]) ∈ π ∧
      gProofSize π ≤ 256 * (2 * C.length + cnfSize ψ + 1) ^ 4 := by
  have hbuild : ∀ (K : Clause ℕ),
      ∃ π : List (GSequent ℕ), GProof π ∧
        ([cnfToQBF ψ], [cnfToQBF (K.map (fun l => [l.negate]) ++ ψ), clauseToQBF K]) ∈ π ∧
        gProofSize π ≤ 48 * (K.length + cnfSize ψ + 1) ^ 2 := by
    intro K
    induction K with
    | nil =>
      have hp : GProof [([cnfToQBF ψ], [cnfToQBF ψ, .bot]), ([cnfToQBF ψ], [cnfToQBF ψ])] :=
        (GProof.nil.id (cnfToQBF ψ)).subR List.mem_cons_self (fun A hA => by
          rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
      refine ⟨_, hp, List.mem_cons_self, ?_⟩
      have := qbfSize_cnfToQBF_le ψ
      simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, QBF.size, List.length_nil]
      nlinarith
    | cons l rest ih =>
      obtain ⟨πr, hpr, hmr, hszr⟩ := ih
      have hlem : ∃ πl : List (GSequent ℕ), GProof πl ∧ ([], [litToQBF l.negate, litToQBF l]) ∈ πl ∧
          gProofSize πl ≤ 16 := by
        rcases l with ⟨v, b⟩
        cases b
        · have hp : GProof [([], [.var v, .not (.var v)]), ([], [.not (.var v), .var v]),
              ([.var v], [.var v])] :=
            ((GProof.nil.id (.var v)).negR List.mem_cons_self).subR List.mem_cons_self
              (fun A hA => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
          refine ⟨_, hp, List.mem_cons_self, ?_⟩
          simp [gProofSize_eq_sum, gSequentSize_eq_sum, QBF.size]
        · have hp : GProof [([], [.not (.var v), .var v]), ([.var v], [.var v])] :=
            (GProof.nil.id (.var v)).negR List.mem_cons_self
          refine ⟨_, hp, List.mem_cons_self, ?_⟩
          simp [gProofSize_eq_sum, gSequentSize_eq_sum, QBF.size]
      obtain ⟨πl, hpl, hml, hszl⟩ := hlem
      let πL : List (GSequent ℕ) :=
        ([], [clauseToQBF [l.negate], clauseToQBF (l :: rest)]) ::
        ([], [clauseToQBF (l :: rest), clauseToQBF [l.negate]]) ::
        ([], [litToQBF l, clauseToQBF [l.negate]]) ::
        ([], [clauseToQBF [l.negate], litToQBF l]) :: πl
      let πR : List (GSequent ℕ) :=
        ([cnfToQBF ψ], [cnfToQBF (rest.map (fun k => [k.negate]) ++ ψ), clauseToQBF (l :: rest)]) ::
        ([cnfToQBF ψ], [clauseToQBF (l :: rest), cnfToQBF (rest.map (fun k => [k.negate]) ++ ψ)]) ::
        ([cnfToQBF ψ], [clauseToQBF rest, cnfToQBF (rest.map (fun k => [k.negate]) ++ ψ)]) :: πr
      have hl1 : GProof (([], [clauseToQBF [l.negate], litToQBF l]) :: πl) := hpl.orR2 hml
      have hl2 : GProof (([], [litToQBF l, clauseToQBF [l.negate]]) ::
          ([], [clauseToQBF [l.negate], litToQBF l]) :: πl) :=
        hl1.subR List.mem_cons_self (fun A hA => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
      have hl3 : GProof (([], [clauseToQBF (l :: rest), clauseToQBF [l.negate]]) ::
          ([], [litToQBF l, clauseToQBF [l.negate]]) ::
          ([], [clauseToQBF [l.negate], litToQBF l]) :: πl) :=
        hl2.orR2 List.mem_cons_self
      have hl4 : GProof πL :=
        hl3.subR List.mem_cons_self (fun A hA => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
      have hr1 : GProof (([cnfToQBF ψ],
          [clauseToQBF rest, cnfToQBF (rest.map (fun k => [k.negate]) ++ ψ)]) :: πr) :=
        hpr.subR hmr (fun A hA => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
      have hr2 : GProof (([cnfToQBF ψ],
          [clauseToQBF (l :: rest), cnfToQBF (rest.map (fun k => [k.negate]) ++ ψ)]) ::
          ([cnfToQBF ψ], [clauseToQBF rest, cnfToQBF (rest.map (fun k => [k.negate]) ++ ψ)]) ::
            πr) :=
        hr1.orR1 List.mem_cons_self
      have hr3 : GProof πR :=
        hr2.subR List.mem_cons_self (fun A hA => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
      have happ : GProof (πL ++ πR) := hr3.append hl4
      have hc1 : GProof (([cnfToQBF ψ],
          [cnfToQBF ((l :: rest).map (fun k => [k.negate]) ++ ψ),
            clauseToQBF (l :: rest), clauseToQBF (l :: rest)]) :: (πL ++ πR)) := by
        have ha := happ.andR (Γ := []) (Λ := [cnfToQBF ψ])
          (Ψ := [clauseToQBF (l :: rest)]) (Δ := [clauseToQBF (l :: rest)])
          (List.mem_append_left _ List.mem_cons_self) (List.mem_append_right _ List.mem_cons_self)
        simpa only [List.nil_append, List.map_cons, List.cons_append, cnfToQBF_cons] using ha
      have hc2 : GProof (([cnfToQBF ψ],
          [cnfToQBF ((l :: rest).map (fun k => [k.negate]) ++ ψ),
            clauseToQBF (l :: rest)]) ::
          ([cnfToQBF ψ], [cnfToQBF ((l :: rest).map (fun k => [k.negate]) ++ ψ),
            clauseToQBF (l :: rest), clauseToQBF (l :: rest)]) :: (πL ++ πR)) :=
        hc1.subR List.mem_cons_self (fun A hA => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢
          rcases hA with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl)
      refine ⟨_, hc2, List.mem_cons_self, ?_⟩
      have hsz_l := qbfSize_litToQBF_le l
      have hsz_ln := qbfSize_litToQBF_le l.negate
      have hsz_r := qbfSize_clauseToQBF_le rest
      have hsz_ψ := qbfSize_cnfToQBF_le ψ
      have hsz_m : (cnfToQBF (rest.map (fun k => [k.negate]) ++ ψ)).size ≤
          4 * (2 * rest.length + cnfSize ψ) + 1 := by
        have hcs : ∀ xs : Clause ℕ,
            cnfSize (xs.map (fun k => [k.negate]) ++ ψ) = 2 * xs.length + cnfSize ψ := by
          intro xs
          induction xs with
          | nil => simp [cnfSize_eq_sum]
          | cons a as iha => simp only [List.map_cons, List.cons_append, cnfSize_eq_sum,
            List.sum_cons,
              List.length_cons, List.length_nil] at iha ⊢; omega
        have := qbfSize_cnfToQBF_le (rest.map (fun k => [k.negate]) ++ ψ)
        rw [hcs rest] at this; omega
      have hApp : gProofSize (πL ++ πR) ≤ gProofSize πL + gProofSize πR := by
        have := gProofSize_append_qt πR πL; omega
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      refine (Nat.add_le_add_left (Nat.add_le_add_left hApp _) _).trans ?_
      simp only [πL, πR, gProofSize_cons_qt, gSequentSize_eq_sum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.cons_append, cnfToQBF_cons, clauseToQBF_cons,
          clauseToQBF_nil, QBF.size,
        List.length_cons] at hszr ⊢
      nlinarith
  obtain ⟨πb, hpb, hmb, hszb⟩ := hbuild C
  obtain ⟨πu, hpu, hmu, hszu⟩ := gProof_of_upRefutes (C.map (fun l => [l.negate]) ++ ψ) hup
  have happ := hpu.append hpb
  have hcut : GProof (([cnfToQBF ψ], [clauseToQBF C]) :: (πb ++ πu)) := by
    have hc := happ.cut (Γ := [cnfToQBF ψ]) (Λ := []) (Ψ := [clauseToQBF C]) (Δ := [])
      (A := cnfToQBF (C.map (fun l => [l.negate]) ++ ψ))
      (List.mem_append_left _ hmb) (List.mem_append_right _ hmu)
    simpa only [List.append_nil] using hc
  refine ⟨_, hcut, List.mem_cons_self, ?_⟩
  have hcs : cnfSize (C.map (fun l => [l.negate]) ++ ψ) = 2 * C.length + cnfSize ψ := by
    clear happ hcut hpb hmb hszb hpu hmu hszu hup hbuild
    induction C with
    | nil => simp [cnfSize_eq_sum]
    | cons a as iha => simp only [List.map_cons, List.cons_append, cnfSize_eq_sum, List.sum_cons,
        List.length_cons, List.length_nil] at iha ⊢; omega
  rw [hcs] at hszu
  have hApp : gProofSize (πb ++ πu) ≤ gProofSize πb + gProofSize πu := by
    have := gProofSize_append_qt πu πb; omega
  rw [gProofSize_cons_qt]
  have hszψ := qbfSize_cnfToQBF_le ψ
  have hszC := qbfSize_clauseToQBF_le C
  have hM1 : 1 ≤ 2 * C.length + cnfSize ψ + 1 := Nat.succ_pos _
  have hsq : (C.length + cnfSize ψ + 1) ^ 2 ≤ (2 * C.length + cnfSize ψ + 1) ^ 4 := by
    have h1 : (C.length + cnfSize ψ + 1) ^ 2 ≤ (2 * C.length + cnfSize ψ + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * C.length + cnfSize ψ + 1) ^ 2 ≤ (2 * C.length + cnfSize ψ + 1) ^ 4 := by
      have ha : (2 * C.length + cnfSize ψ + 1) ^ 2 ≤ (2 * C.length + cnfSize ψ + 1) ^ 3 := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hM1
      exact ha.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hM1)
    exact h1.trans h2
  simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  nlinarith

/-- Split `clauseToQBF (C₁ ++ C₂)` into `[clauseToQBF C₁, clauseToQBF C₂]` on the RHS. -/
theorem g_clause_append_split (C₁ C₂ : Clause ℕ) :
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([clauseToQBF (C₁ ++ C₂)], [clauseToQBF C₁, clauseToQBF C₂]) ∈ π ∧
      gProofSize π ≤ 32 * (C₁.length + C₂.length + 1) ^ 2 := by
  induction C₁ with
  | nil =>
    have hp : GProof [([clauseToQBF C₂], [.bot, clauseToQBF C₂]),
        ([clauseToQBF C₂], [clauseToQBF C₂])] :=
      (GProof.nil.id (clauseToQBF C₂)).subR List.mem_cons_self (fun A hA => by
        rw [List.mem_singleton.1 hA]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨_, hp, List.mem_cons_self, ?_⟩
    have := qbfSize_clauseToQBF_le C₂
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,
      QBF.size, List.length_nil]
    nlinarith
  | cons l rest ih =>
    obtain ⟨πr, hpr, hmr, hszr⟩ := ih
    let πA : List (GSequent ℕ) :=
      [([litToQBF l], [clauseToQBF (l :: rest), clauseToQBF C₂]),
        ([litToQBF l], [clauseToQBF (l :: rest)]), ([litToQBF l], [litToQBF l])]
    let πB : List (GSequent ℕ) :=
      ([clauseToQBF (rest ++ C₂)], [clauseToQBF (l :: rest), clauseToQBF C₂]) :: πr
    have h1 : GProof πA :=
      ((GProof.nil.id (litToQBF l)).orR2 List.mem_cons_self).subR List.mem_cons_self
        (fun A hA => by rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
    have h2 : GProof πB := hpr.orR1 hmr
    have happ : GProof (πA ++ πB) := h2.append h1
    have h3 : GProof (([clauseToQBF ((l :: rest) ++ C₂)],
        [clauseToQBF (l :: rest), clauseToQBF C₂, clauseToQBF (l :: rest), clauseToQBF C₂]) ::
        (πA ++ πB)) :=
      happ.orL (List.mem_append_left _ List.mem_cons_self)
        (List.mem_append_right _ List.mem_cons_self)
    have h4 : GProof (([clauseToQBF ((l :: rest) ++ C₂)],
        [clauseToQBF (l :: rest), clauseToQBF C₂]) ::
        ([clauseToQBF ((l :: rest) ++ C₂)],
          [clauseToQBF (l :: rest), clauseToQBF C₂, clauseToQBF (l :: rest), clauseToQBF C₂]) ::
        (πA ++ πB)) :=
      h3.subR List.mem_cons_self (fun A hA => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢
        rcases hA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inr rfl)
    refine ⟨_, h4, List.mem_cons_self, ?_⟩
    have hApp : gProofSize (πA ++ πB) ≤ gProofSize πA + gProofSize πB := by
      have := gProofSize_append_qt πB πA; omega
    have hszA : gProofSize πA =
        gSequentSize ([litToQBF l], [clauseToQBF (l :: rest), clauseToQBF C₂]) +
        gSequentSize ([litToQBF l], [clauseToQBF (l :: rest)]) +
        gSequentSize ([litToQBF l], [litToQBF l]) + 1 := by
      simp [πA, gProofSize_eq_sum]; omega
    have hszB : gProofSize πB =
        gSequentSize ([clauseToQBF (rest ++ C₂)], [clauseToQBF (l :: rest), clauseToQBF C₂]) +
        gProofSize πr := by
      simp only [πB, gProofSize_cons_qt]
    rw [gProofSize_cons_qt, gProofSize_cons_qt]
    have hszl := qbfSize_litToQBF_le l
    have hszr' := qbfSize_clauseToQBF_le rest
    have hsz2 := qbfSize_clauseToQBF_le C₂
    have hszrc := qbfSize_clauseToQBF_le (rest ++ C₂)
    rw [List.length_append] at hszrc
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.cons_append, clauseToQBF_cons, QBF.size, List.length_cons] at hszA hszB hszr ⊢
    nlinarith

/-- Shared UP-to-flip-conjunction derivation for `qrate` and `qratuAdd`: given `UPRefutes` for
each `D ∈ Ds`, derive `([cnfToQBF φ'], [clauseToQBF C, Bf])`. -/
theorem g_qrat_up_bf {φ' Ds : CNF ℕ} {C : Clause ℕ} {O : Clause ℕ → Clause ℕ} {W : ℕ}
    (hW1 : cnfSize φ' ≤ W) (hW2 : C.length ≤ W) (hW3 : Ds.length ≤ W)
    (hDs : ∀ D ∈ Ds, D.length ≤ W ∧ (O D).length ≤ D.length ∧
      UPRefutes (C.map (fun k => [k.negate]) ++ (O D).map (fun k => [k.negate]) ++ φ')) :
    let OFs := Ds.map (fun D => clauseToQBF (O D))
    let Bf := OFs.foldr QBF.and .top
    ∃ π : List (GSequent ℕ), GProof π ∧ ([cnfToQBF φ'], [clauseToQBF C, Bf]) ∈ π ∧
      gProofSize π ≤ 200000 * (W + 1) ^ 5 := by
  intro OFs Bf
  have hOFs_sum : (OFs.map QBF.size).sum ≤ 4 * W * (W + 1) := by
    have h1 : ∀ xs : CNF ℕ, (∀ D ∈ xs, (O D).length ≤ W) →
        ((xs.map (fun D => clauseToQBF (O D))).map QBF.size).sum ≤ (3 * W + 1) * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons D rs ihr =>
        have hD := qbfSize_clauseToQBF_le (O D)
        have hDl := hxs D List.mem_cons_self
        have := ihr fun E hE => hxs E (List.mem_cons_of_mem _ hE)
        simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith
    have := h1 Ds fun D hD => (hDs D hD).2.1.trans (hDs D hD).1
    nlinarith
  have hEach : ∀ F ∈ OFs,
      ∃ π : List (GSequent ℕ), GProof π ∧ ([cnfToQBF φ'], [F, clauseToQBF C]) ∈ π ∧
        gProofSize π ≤ 170000 * (W + 1) ^ 4 := by
    intro F hF
    obtain ⟨D, hDDs, rfl⟩ := List.mem_map.1 hF
    obtain ⟨hDlen, hOlen, hupD⟩ := hDs D hDDs
    have hup' : UPRefutes ((C ++ O D).map (fun k => [k.negate]) ++ φ') := by
      simpa only [List.map_append, List.append_assoc] using hupD
    obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := g_upRefutes_to_clause (C ++ O D) φ' hup'
    obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ := g_clause_append_split C (O D)
    have happ := hp₂.append hp₁
    have h1 : GProof (([cnfToQBF φ'], [clauseToQBF C, clauseToQBF (O D)]) :: (π₁ ++ π₂)) := by
      have hc := happ.cut (Γ := [cnfToQBF φ']) (Λ := []) (Ψ := [])
        (Δ := [clauseToQBF C, clauseToQBF (O D)]) (A := clauseToQBF (C ++ O D))
        (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
      simpa only [List.append_nil, List.nil_append] using hc
    have h2 : GProof (([cnfToQBF φ'], [clauseToQBF (O D), clauseToQBF C]) ::
        ([cnfToQBF φ'], [clauseToQBF C, clauseToQBF (O D)]) :: (π₁ ++ π₂)) :=
      h1.subR List.mem_cons_self (fun A hA => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
    refine ⟨_, h2, List.mem_cons_self, ?_⟩
    have hApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
      have := gProofSize_append_qt π₂ π₁; omega
    rw [gProofSize_cons_qt, gProofSize_cons_qt]
    have hlen_app : (C ++ O D).length ≤ 2 * W := by rw [List.length_append]; omega
    have hszφ' := qbfSize_cnfToQBF_le φ'
    have hszC := qbfSize_clauseToQBF_le C
    have hszO := qbfSize_clauseToQBF_le (O D)
    have hW1' : 1 ≤ W + 1 := Nat.succ_pos W
    have hpow1 : (2 * (C ++ O D).length + cnfSize φ' + 1) ^ 4 ≤ (5 * (W + 1)) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    have hpow2 : (C.length + (O D).length + 1) ^ 2 ≤ (2 * (W + 1)) ^ 4 := by
      have ha : (C.length + (O D).length + 1) ^ 2 ≤ (2 * (W + 1)) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hb : 1 ≤ 2 * (W + 1) := by omega
      have hc : (2 * (W + 1)) ^ 2 ≤ (2 * (W + 1)) ^ 4 := by
        have h1' : (2 * (W + 1)) ^ 2 ≤ (2 * (W + 1)) ^ 3 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hb
        exact h1'.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hb)
      exact ha.trans hc
    have h5 : (5 * (W + 1)) ^ 4 = 625 * (W + 1) ^ 4 := by ring
    have h2' : (2 * (W + 1)) ^ 4 = 16 * (W + 1) ^ 4 := by ring
    have hlin : (W + 1) ≤ (W + 1) ^ 4 := by
      have h1' : (W + 1) ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1'
      have h2'' : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1'
      exact h1'.trans (h2''.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1'))
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith
  obtain ⟨πall, hpall, hmall, hszall⟩ :=
    g_andR_list (Γ := [cnfToQBF φ']) (Ψ := [clauseToQBF C]) OFs (170000 * (W + 1) ^ 4)
      (by nlinarith) hEach
  have hfin : GProof (([cnfToQBF φ'], [clauseToQBF C, Bf]) :: πall) :=
    hpall.subR hmall (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
  refine ⟨_, hfin, List.mem_cons_self, ?_⟩
  rw [gProofSize_cons_qt]
  have hszφ' := qbfSize_cnfToQBF_le φ'
  have hszC := qbfSize_clauseToQBF_le C
  have hBfsz : Bf.size ≤ 4 * W * (W + 1) + W + 1 := by
    dsimp only [Bf]
    have := qbfSize_foldr_and_le OFs; rw [List.length_map] at this; omega
  have hOFs_len : OFs.length ≤ W := by rw [List.length_map]; exact hW3
  have hW1' : 1 ≤ W + 1 := Nat.succ_pos W
  have hsq : (W + 1) ^ 2 ≤ (W + 1) ^ 4 := by
    have ha : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1'
    exact ha.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1')
  have hpow5 : (W + 1) ^ 4 ≤ (W + 1) ^ 5 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1'
  have hszall' : gProofSize πall ≤ (W + 1) * (170000 * (W + 1) ^ 4 + 8 * (4 * (W + 1) ^ 2 +
      8 * (W + 1) + 4)) := by
    refine hszall.trans ?_
    refine Nat.mul_le_mul (by omega) ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith
  have hmul : (W + 1) * (W + 1) ^ 4 = (W + 1) ^ 5 := by ring
  have hmul2 : (W + 1) * (W + 1) ^ 2 ≤ (W + 1) ^ 5 := by
    have : (W + 1) * (W + 1) ^ 2 = (W + 1) ^ 3 := by ring
    rw [this]
    have ha : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1'
    exact ha.trans hpow5
  simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  nlinarith

end Papers.arxiv_2505_20069
