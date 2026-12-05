module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Majid
   Alizadeh, Alireza Mahmoudian, "A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic
   Topological Logic", arXiv:2502.09456 (v1), https://arxiv.org/abs/2502.09456v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09456.CutElimination

/-!
# Visser's Rules and the Disjunction Property for $\mathsf{iK_d}$ and $\mathsf{iK_{d*}}$

This module formalizes Section 5 (admissibility of disjunctive, implicative, and Heyting
implicative generalizations of Visser's rules, together with the disjunction property, for the
logics $\mathsf{iK_d}$ and $\mathsf{iK_{d*}}$) of Amirhossein Akbar Tabatabai, Majid Alizadeh, and
Alireza Mahmoudian, *"A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic Topological
Logic"*, arXiv:2502.09456v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_09456.disjunctive_visser_ikdLogic`: Disjunctive Visser's rules for
  $\mathsf{iK_d}$.
- `Papers.arxiv_2502_09456.disjunctive_visser_ikdStarLogic`: Disjunctive Visser's rules for
  $\mathsf{iK_{d*}}$.
- `Papers.arxiv_2502_09456.disjunction_property_ikdLogic` and
  `Papers.arxiv_2502_09456.disjunction_property_ikdStarLogic`: Disjunction property for
  $\mathsf{iK_d}$ and $\mathsf{iK_{d*}}$.
- `Papers.arxiv_2502_09456.implicative_visser_ikdLogic`: Implicative Visser's rules for
  $\mathsf{iK_d}$.
- `Papers.arxiv_2502_09456.implicative_visser_ikdStarLogic`: Implicative Visser's rules for
  $\mathsf{iK_{d*}}$.
- `Papers.arxiv_2502_09456.heyting_implicative_visser_ikdLogic`: Heyting implicative Visser's
  rules for $\mathsf{iK_d}$.

## Source correspondence

- `main.tex`, Section 5, Theorem 12
  (`\label{thm:visser}`, lines 1388–1431): `disjunctive_visser_ikdLogic`.
- `main.tex`, Section 5, Theorem 13 (`\label{thm:visserII}`, lines
  1433–1451): `disjunctive_visser_ikdStarLogic`.
- `main.tex`, Section 5, Theorem 14 (lines 1453–1459):
  `disjunction_property_ikdLogic`, `disjunction_property_ikdStarLogic`.
- `main.tex`, Section 5, Theorem 15 (`\label{thm:arrow-visser}`,
  lines 1462–1493): `implicative_visser_ikdLogic`.
- `main.tex`, Section 5, Theorem 16 (`\label{thm:arrow-visserII}`,
  lines 1495–1508): `implicative_visser_ikdStarLogic`.
- `main.tex`, Section 5, Theorem 17 (`\label{thm:arrow-visserIII}`,
  lines 1510–1524): `heyting_implicative_visser_ikdLogic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u w w₁ w₂

/-! ### Antecedent Invariant and Structural Helpers for Visser Sequents -/

section VisserHelpers

private theorem ikdProves_of_mem {V : Type u} {Γ : Multiset (Formula V)} {G : Formula V}
    (hG : G ∈ Γ) : IKdProves ⟨Γ, some G⟩ := by
  classical
  have hEq : {G} + Γ.erase G = Γ := by rw [Multiset.singleton_add, Multiset.cons_erase hG]
  exact ((ikdProves_id G).weakL (Γ.erase G)).castAnt hEq

private theorem ikdProves_of_mem_subset {V : Type u} {Θ M Φ : Multiset (Formula V)}
    {Δ : Option (Formula V)} (hSub : ∀ X ∈ Θ, X ∈ M) (hProv : IKdProves ⟨Θ + Φ, Δ⟩) :
    IKdProves ⟨M + Φ, Δ⟩ := by
  classical
  induction Θ using Multiset.induction_on generalizing Φ with
  | empty => exact ((hProv.castAnt (zero_add Φ)).weakL M).castAnt (add_comm Φ M)
  | cons G Θ ih =>
    have hStep : IKdProves ⟨Θ + ({G} + Φ), Δ⟩ :=
      hProv.castAnt (by rw [← Multiset.singleton_add]; ac_rfl)
    have hIH := ih (fun X hX ↦ hSub X (Multiset.mem_cons_of_mem hX)) hStep
    have hG : G ∈ M := hSub G (Multiset.mem_cons_self G Θ)
    have hM : M.erase G + {G} = M := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hG]
    have hDup : IKdProves ⟨(M.erase G + Φ) + {G} + {G}, Δ⟩ :=
      hIH.castAnt (by (conv_lhs => rw [← hM]); ac_rfl)
    exact (ikdProves_contract hDup).castAnt (by (conv_rhs => rw [← hM]); ac_rfl)

private theorem ikdProves_visserConj_right {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (f : ι₁ → Formula V) (g : ι₂ → Formula V) :
    IKdProves ⟨I.val.map f + J.val.map g,
      some ((Formula.bigConj I f).and (Formula.bigConj J g))⟩ :=
  IKdProves.andR
    (ikdProves_bigConj_right I f fun _ hi ↦
      ikdProves_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem f hi))))
    (ikdProves_bigConj_right J g fun _ hj ↦
      ikdProves_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem g hj))))

private theorem ikdProves_visserConj_left {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (I : Finset ι₁) (J : Finset ι₂) (f : ι₁ → Formula V) (g : ι₂ → Formula V)
    (h : IKdProves ⟨Γ + I.val.map f + J.val.map g, Δ⟩) :
    IKdProves ⟨Γ + {(Formula.bigConj I f).and (Formula.bigConj J g)}, Δ⟩ := by
  have hJ : IKdProves ⟨(Γ + {Formula.bigConj J g}) + I.val.map f, Δ⟩ :=
    (ikdProves_bigConj_left J g h).castAnt (by ac_rfl)
  have hIJ : IKdProves
      ⟨Γ + {(Formula.bigConj I f).nablaIter 0} + {(Formula.bigConj J g).nablaIter 0}, Δ⟩ :=
    (ikdProves_bigConj_left I f hJ).castAnt
      (by rw [Formula.nablaIter_zero, Formula.nablaIter_zero]; ac_rfl)
  exact (hIJ.andL 0 (Formula.bigConj I f) (Formula.bigConj J g)).castAnt
    (by rw [Formula.nablaIter_zero])

private theorem ikdProves_of_mem_visserImp {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (f : ι₁ → Formula V) (g : ι₂ → Formula V) {Y : Formula V}
    (h : ((Formula.bigConj I f).and (Formula.bigConj J g)).imp Y ∈ ikdLogic V) :
    IKdProves ⟨I.val.map f + J.val.map g, some Y⟩ := by
  have hImp : IKdProves ⟨0 + {(Formula.bigConj I f).and (Formula.bigConj J g)}, some Y⟩ :=
    ((ikdProves_empty_imp_iff _ Y).mp (mem_ikdLogic_iff_ikdProves.mp h)).castAnt (zero_add _).symm
  exact (ikdProves_cut (ikdProves_visserConj_right I J f g) hImp).castAnt (add_zero _)

private theorem mem_visserImp_of_ikdProves {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (f : ι₁ → Formula V) (g : ι₂ → Formula V) {Y : Formula V}
    (h : IKdProves ⟨I.val.map f + J.val.map g, some Y⟩) :
    ((Formula.bigConj I f).and (Formula.bigConj J g)).imp Y ∈ ikdLogic V := by
  have h₀ : IKdProves ⟨0 + I.val.map f + J.val.map g, some Y⟩ := h.castAnt (by rw [zero_add])
  have hX : IKdProves ⟨{(Formula.bigConj I f).and (Formula.bigConj J g)}, some Y⟩ :=
    (ikdProves_visserConj_left I J f g h₀).castAnt (zero_add _)
  exact mem_ikdLogic_iff_ikdProves.mpr ((ikdProves_empty_imp_iff _ Y).mpr hX)

private theorem mem_visserAndImp_of_ikdProves {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (f : ι₁ → Formula V) (g : ι₂ → Formula V)
    {E F : Formula V} (h : IKdProves ⟨I.val.map f + J.val.map g + {E}, some F⟩) :
    (((Formula.bigConj I f).and (Formula.bigConj J g)).and E).imp F ∈ ikdLogic V := by
  let X := (Formula.bigConj I f).and (Formula.bigConj J g)
  have hE : IKdProves ⟨{E} + I.val.map f + J.val.map g, some F⟩ := h.castAnt (by ac_rfl)
  have hXE : IKdProves ⟨0 + {X.nablaIter 0} + {E.nablaIter 0}, some F⟩ :=
    (ikdProves_visserConj_left I J f g hE).castAnt
      (by rw [Formula.nablaIter_zero, Formula.nablaIter_zero]; ac_rfl)
  have hAnd : IKdProves ⟨{X.and E}, some F⟩ :=
    (hXE.andL 0 X E).castAnt (by rw [Formula.nablaIter_zero, zero_add])
  exact mem_ikdLogic_iff_ikdProves.mpr ((ikdProves_empty_imp_iff (X.and E) F).mpr hAnd)

private def IsVisserAnt {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (m : ι₁ → ℕ) (n : ι₂ → ℕ)
    (A B : ι₁ → Formula V) (C D : ι₂ → Formula V) (Γ : Multiset (Formula V)) : Prop :=
  ∀ G ∈ Γ, (∃ i ∈ I, G = ((A i).himp (B i)).nablaIter (m i)) ∨
    (∃ j ∈ J, G = ((C j).imp (D j)).nablaIter (n j))

private theorem isVisserAnt_initial {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (m : ι₁ → ℕ) (n : ι₂ → ℕ)
    (A B : ι₁ → Formula V) (C D : ι₂ → Formula V) :
    IsVisserAnt I J m n A B C D
      (I.val.map (fun i ↦ ((A i).himp (B i)).nablaIter (m i)) +
        J.val.map (fun j ↦ ((C j).imp (D j)).nablaIter (n j))) := by
  intro G hG
  rcases Multiset.mem_add.mp hG with hI | hJ
  · rcases Multiset.mem_map.mp hI with ⟨i, hi, rfl⟩; exact Or.inl ⟨i, hi, rfl⟩
  · rcases Multiset.mem_map.mp hJ with ⟨j, hj, rfl⟩; exact Or.inr ⟨j, hj, rfl⟩

private theorem isVisserAnt_not_mem_nablaIter {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ}
    {A B : ι₁ → Formula V} {C D : ι₂ → Formula V} {Γ : Multiset (Formula V)}
    (hΓ : IsVisserAnt I J m n A B C D Γ) {H : Formula V} (r : ℕ)
    (hNb : ¬ H.IsNabla) (hHimp : ∀ X Y, H ≠ .himp X Y) (hImp : ∀ X Y, H ≠ .imp X Y) :
    H.nablaIter r ∉ Γ := by
  intro hMem
  rcases hΓ _ hMem with ⟨i, _, hEq⟩ | ⟨j, _, hEq⟩
  · exact hHimp _ _ ((Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla hNb
      (Formula.not_isNabla_himp _ _)).mp hEq).2
  · exact hImp _ _ ((Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla hNb
      (Formula.not_isNabla_imp _ _)).mp hEq).2

private theorem isVisserAnt_himpL {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ}
    {A B : ι₁ → Formula V} {C D : ι₂ → Formula V} {Γ Γ₀ : Multiset (Formula V)}
    (hΓ : IsVisserAnt I J m n A B C D Γ) {r : ℕ} {P Q : Formula V}
    (hAnt : Γ₀ + {(P.himp Q).nablaIter r} = Γ)
    (d₁ : IKdTree ∅ ⟨Γ₀ + {(P.himp Q).nablaIter r}, some (P.nablaIter r)⟩) :
    ∃ i ∈ I, IKdProves ⟨Γ, some ((A i).nablaIter (m i))⟩ := by
  have hp : IKdProves ⟨Γ, some (P.nablaIter r)⟩ := by
    refine IKdProves.castAnt hAnt ?_
    rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁⟩
  have hMem : (P.himp Q).nablaIter r ∈ Γ :=
    hAnt ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
  rcases hΓ _ hMem with ⟨i, hi, hEq⟩ | ⟨j, _, hEq⟩
  · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla
      (Formula.not_isNabla_himp _ _) (Formula.not_isNabla_himp _ _)).mp hEq with ⟨hr, hPQ⟩
    injection hPQ with hP _
    exact ⟨i, hi, hr ▸ hP ▸ hp⟩
  · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla
      (Formula.not_isNabla_himp _ _) (Formula.not_isNabla_imp _ _)).mp hEq with ⟨_, hPQ⟩
    cases hPQ

private theorem isVisserAnt_impL {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ}
    {A B : ι₁ → Formula V} {C D : ι₂ → Formula V} {Γ Γ₀ : Multiset (Formula V)}
    (hΓ : IsVisserAnt I J m n A B C D Γ) {r : ℕ} {P Q : Formula V}
    (hAnt : Γ₀ + {(P.imp Q).nablaIter (r + 1)} = Γ)
    (d₁ : IKdTree ∅ ⟨Γ₀ + {(P.imp Q).nablaIter (r + 1)}, some (P.nablaIter r)⟩) :
    ∃ j ∈ J, 1 ≤ n j ∧ IKdProves ⟨Γ, some ((C j).nablaIter (n j - 1))⟩ := by
  have hp : IKdProves ⟨Γ, some (P.nablaIter r)⟩ := by
    refine IKdProves.castAnt hAnt ?_
    rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁⟩
  have hMem : (P.imp Q).nablaIter (r + 1) ∈ Γ :=
    hAnt ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
  rcases hΓ _ hMem with ⟨i, _, hEq⟩ | ⟨j, hj, hEq⟩
  · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla
      (Formula.not_isNabla_imp _ _) (Formula.not_isNabla_himp _ _)).mp hEq with ⟨_, hPQ⟩
    cases hPQ
  · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla
      (Formula.not_isNabla_imp _ _) (Formula.not_isNabla_imp _ _)).mp hEq with ⟨hr, hPQ⟩
    injection hPQ with hP _
    have hSub : r = n j - 1 := by omega
    exact ⟨j, hj, by omega, hSub ▸ hP ▸ hp⟩

private theorem isVisserAnt_of_nablaMultiset_one {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ}
    {A B : ι₁ → Formula V} {C D : ι₂ → Formula V} {Γ' : Multiset (Formula V)}
    (hΓ : IsVisserAnt I J m n A B C D (nablaMultiset 1 Γ')) :
    IsVisserAnt (I.filter fun i ↦ 1 ≤ m i) (J.filter fun j ↦ 1 ≤ n j)
      (fun i ↦ m i - 1) (fun j ↦ n j - 1) A B C D Γ' := by
  intro G' hG'
  have hMem : Formula.nabla G' ∈ nablaMultiset 1 Γ' := mem_nablaMultiset.mpr ⟨G', hG', rfl⟩
  rcases hΓ _ hMem with ⟨i, hi, hEq⟩ | ⟨j, hj, hEq⟩
  · cases hmi : m i with
    | zero => rw [hmi, Formula.nablaIter_zero] at hEq; cases hEq
    | succ r =>
      rw [hmi, Formula.nablaIter_succ, Formula.nabla.injEq] at hEq
      exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨hi, by omega⟩, by simpa [hmi] using hEq⟩
  · cases hnj : n j with
    | zero => rw [hnj, Formula.nablaIter_zero] at hEq; cases hEq
    | succ r =>
      rw [hnj, Formula.nablaIter_succ, Formula.nabla.injEq] at hEq
      exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨hj, by omega⟩, by simpa [hnj] using hEq⟩

private theorem lift_visser_himp_ruleN {V : Type u} {ι₁ : Type w₁}
    {I : Finset ι₁} {m : ι₁ → ℕ} {A : ι₁ → Formula V} {Γ Γ' : Multiset (Formula V)}
    (hAnt : nablaMultiset 1 Γ' = Γ)
    (h : ∃ i ∈ I.filter (fun i ↦ 1 ≤ m i), IKdProves ⟨Γ', some ((A i).nablaIter (m i - 1))⟩) :
    ∃ i ∈ I, IKdProves ⟨Γ, some ((A i).nablaIter (m i))⟩ := by
  rcases h with ⟨i, hi, hp⟩
  rcases Finset.mem_filter.mp hi with ⟨hiI, hmi⟩
  have hpN : IKdProves ⟨nablaMultiset 1 Γ', some (.nabla ((A i).nablaIter (m i - 1)))⟩ := hp.ruleN
  have hSuc : Formula.nabla ((A i).nablaIter (m i - 1)) = (A i).nablaIter (m i) := by
    conv_rhs => rw [← Nat.sub_add_cancel hmi, Formula.nablaIter_succ]
  exact ⟨i, hiI, hSuc ▸ hpN.castAnt hAnt⟩

private theorem lift_visser_imp_ruleN {V : Type u} {ι₂ : Type w₂}
    {J : Finset ι₂} {n : ι₂ → ℕ} {C : ι₂ → Formula V} {Γ Γ' : Multiset (Formula V)}
    (hAnt : nablaMultiset 1 Γ' = Γ)
    (h : ∃ j ∈ J.filter (fun j ↦ 1 ≤ n j),
      1 ≤ n j - 1 ∧ IKdProves ⟨Γ', some ((C j).nablaIter (n j - 1 - 1))⟩) :
    ∃ j ∈ J, 1 ≤ n j ∧ IKdProves ⟨Γ, some ((C j).nablaIter (n j - 1))⟩ := by
  rcases h with ⟨j, hj, hnj1, hp⟩
  rcases Finset.mem_filter.mp hj with ⟨hjJ, hnj⟩
  have hpN : IKdProves ⟨nablaMultiset 1 Γ', some (.nabla ((C j).nablaIter (n j - 1 - 1)))⟩ :=
    hp.ruleN
  have hSuc : Formula.nabla ((C j).nablaIter (n j - 1 - 1)) = (C j).nablaIter (n j - 1) := by
    conv_rhs => rw [← Nat.sub_add_cancel hnj1, Formula.nablaIter_succ]
  exact ⟨j, hjJ, hnj, hSuc ▸ hpN.castAnt hAnt⟩

private theorem ikdTree_visser_none {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    {A B : ι₁ → Formula V} {C D : ι₂ → Formula V} {S : Sequent V} (d : IKdTree ∅ S) :
    ∀ {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ} {Γ : Multiset (Formula V)},
      S = ⟨Γ, none⟩ → IsVisserAnt I J m n A B C D Γ →
      (∃ i ∈ I, IKdProves ⟨Γ, some ((A i).nablaIter (m i))⟩) ∨
        (∃ j ∈ J, 1 ≤ n j ∧ IKdProves ⟨Γ, some ((C j).nablaIter (n j - 1))⟩) := by
  induction d with
  | byAssumption hA => cases hA
  | idAtom _ | topR | weakR _ _ | andR _ _ | orR1 _ _ _ | orR2 _ _ _ | impR _ | himpR _ =>
    intro _ _ _ _ _ hS _; simp only [Sequent.mk.injEq, reduceCtorEq, and_false] at hS
  | botL =>
    intro _ _ _ _ _ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact False.elim (isVisserAnt_not_mem_nablaIter hΓ (H := .bot) 0
      Formula.not_isNabla_bot (by simp) (by simp) (hS.1 ▸ Multiset.mem_singleton_self _))
  | @weakL Γ₀ Δ₀ Θ _ ih =>
    intro I J m n Γ hS hΓ
    simp only [Sequent.mk.injEq] at hS; rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
    rcases ih rfl (fun G hG ↦ hΓ G (hAnt ▸ Multiset.mem_add.mpr (Or.inl hG))) with
      ⟨i, hi, hp⟩ | ⟨j, hj, hnj, hp⟩
    · exact Or.inl ⟨i, hi, (hp.weakL Θ).castAnt hAnt⟩
    · exact Or.inr ⟨j, hj, hnj, (hp.weakL Θ).castAnt hAnt⟩
  | @andL Γ₀ Δ₀ r P Q _ _ =>
    intro _ _ _ _ Γ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact False.elim (isVisserAnt_not_mem_nablaIter hΓ (H := P.and Q) r
      (Formula.not_isNabla_and _ _) (by simp) (by simp)
      (hS.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
  | @orL Γ₀ Δ₀ r P Q _ _ _ _ =>
    intro _ _ _ _ Γ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact False.elim (isVisserAnt_not_mem_nablaIter hΓ (H := P.or Q) r
      (Formula.not_isNabla_or _ _) (by simp) (by simp)
      (hS.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
  | @impL Γ₀ Δ₀ r P Q d₁ _ _ _ =>
    intro _ _ _ _ _ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact Or.inr (isVisserAnt_impL hΓ hS.1 d₁)
  | @himpL Γ₀ Δ₀ r P Q d₁ _ _ _ =>
    intro _ _ _ _ _ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact Or.inl (isVisserAnt_himpL hΓ hS.1 d₁)
  | @ruleN Γ' Δ' _ ih =>
    intro I J m n Γ hS hΓ
    simp only [Sequent.mk.injEq] at hS; rcases hS with ⟨hAnt, hΔ⟩
    cases Δ' with
    | some _ => simp only [Option.map_some, reduceCtorEq] at hΔ
    | none =>
      rcases ih rfl (isVisserAnt_of_nablaMultiset_one (hAnt ▸ hΓ)) with h₁ | h₂
      · exact Or.inl (lift_visser_himp_ruleN hAnt h₁)
      · exact Or.inr (lift_visser_imp_ruleN hAnt h₂)

/-! ### Top-Conjunction Helpers for Conservativity Reductions -/

private theorem ikdProves_top_and_to_self {V : Type u} (Y : Formula V) :
    IKdProves ⟨{Formula.and .top Y}, some Y⟩ := by
  have hW : IKdProves ⟨0 + {Formula.nablaIter 0 .top} + {Y.nablaIter 0}, some Y⟩ :=
    ((ikdProves_id Y).weakL {.top}).castAnt
      (by rw [Formula.nablaIter_zero, Formula.nablaIter_zero]; ac_rfl)
  exact (hW.andL 0 .top Y).castAnt (by rw [Formula.nablaIter_zero, zero_add])

private theorem ikdProves_self_to_top_and {V : Type u} (Y : Formula V) :
    IKdProves ⟨{Y}, some (Formula.and .top Y)⟩ :=
  ((IKdProves.topR.weakL {Y}).castAnt (zero_add {Y})).andR (ikdProves_id Y)

private theorem ikdProves_and_left_mono {V : Type u} {X₁ X₂ E : Formula V}
    (h : IKdProves ⟨{X₁}, some X₂⟩) : IKdProves ⟨{X₁.and E}, some (X₂.and E)⟩ := by
  have hL : IKdProves ⟨0 + {X₁.nablaIter 0} + {E.nablaIter 0}, some X₂⟩ :=
    (h.weakL {E}).castAnt (by rw [Formula.nablaIter_zero, Formula.nablaIter_zero, zero_add])
  have hR : IKdProves ⟨0 + {X₁.nablaIter 0} + {E.nablaIter 0}, some E⟩ :=
    ((ikdProves_id E).weakL {X₁}).castAnt
      (by rw [Formula.nablaIter_zero, Formula.nablaIter_zero]; ac_rfl)
  exact ((hL.andL 0 X₁ E).castAnt (by rw [Formula.nablaIter_zero, zero_add])).andR
    ((hR.andL 0 X₁ E).castAnt (by rw [Formula.nablaIter_zero, zero_add]))

private theorem mem_ikdLogic_top_and_imp_iff {V : Type u} (Y Z : Formula V) :
    (Formula.and .top Y).imp Z ∈ ikdLogic V ↔ Y.imp Z ∈ ikdLogic V := by
  rw [mem_ikdLogic_iff_ikdProves, mem_ikdLogic_iff_ikdProves, ikdProves_empty_imp_iff,
    ikdProves_empty_imp_iff]
  exact ⟨fun h ↦ (ikdProves_cut (ikdProves_self_to_top_and Y)
      (h.castAnt (zero_add _).symm)).castAnt (add_zero _),
    fun h ↦ (ikdProves_cut (ikdProves_top_and_to_self Y)
      (h.castAnt (zero_add _).symm)).castAnt (add_zero _)⟩

private theorem mem_ikdLogic_top_and_and_imp_iff {V : Type u} (Y E F : Formula V) :
    ((Formula.and .top Y).and E).imp F ∈ ikdLogic V ↔ (Y.and E).imp F ∈ ikdLogic V := by
  rw [mem_ikdLogic_iff_ikdProves, mem_ikdLogic_iff_ikdProves, ikdProves_empty_imp_iff,
    ikdProves_empty_imp_iff]
  exact ⟨fun h ↦ (ikdProves_cut (ikdProves_and_left_mono (ikdProves_self_to_top_and Y))
      (h.castAnt (zero_add _).symm)).castAnt (add_zero _),
    fun h ↦ (ikdProves_cut (ikdProves_and_left_mono (ikdProves_top_and_to_self Y))
      (h.castAnt (zero_add _).symm)).castAnt (add_zero _)⟩

end VisserHelpers

/-! ### Section 5 (`sec: AdmissibleRules`): Disjunctive Visser's Rules and Disjunction Property -/

section DisjunctiveVisser

private theorem ikdTree_visser_or {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ}
    {A B : ι₁ → Formula V} {C D : ι₂ → Formula V} {E F : Formula V}
    {S : Sequent V} (d : IKdTree ∅ S) :
    ∀ {Γ : Multiset (Formula V)}, S = ⟨Γ, some (E.or F)⟩ →
      IsVisserAnt I J m n A B C D Γ →
      (∃ i ∈ I, IKdProves ⟨Γ, some ((A i).nablaIter (m i))⟩) ∨
        (∃ j ∈ J, 1 ≤ n j ∧ IKdProves ⟨Γ, some ((C j).nablaIter (n j - 1))⟩) ∨
        IKdProves ⟨Γ, some E⟩ ∨ IKdProves ⟨Γ, some F⟩ := by
  induction d with
  | byAssumption hA => cases hA
  | idAtom _ | botL | topR | andR _ _ | impR _ | himpR _ =>
    intro _ hS _; simp only [Sequent.mk.injEq, Option.some.injEq, reduceCtorEq, and_false] at hS
  | @ruleN _ Δ' _ _ =>
    intro _ hS _; cases Δ' <;>
      simp only [Option.map_none, Option.map_some, Sequent.mk.injEq, Option.some.injEq,
        reduceCtorEq, and_false] at hS
  | @weakL Γ₀ Δ₀ Θ _ ih =>
    intro Γ hS hΓ
    simp only [Sequent.mk.injEq] at hS; rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
    rcases ih rfl (fun G hG ↦ hΓ G (hAnt ▸ Multiset.mem_add.mpr (Or.inl hG))) with
      ⟨i, hi, hp⟩ | ⟨j, hj, hnj, hp⟩ | hpE | hpF
    · exact Or.inl ⟨i, hi, (hp.weakL Θ).castAnt hAnt⟩
    · exact Or.inr (Or.inl ⟨j, hj, hnj, (hp.weakL Θ).castAnt hAnt⟩)
    · exact Or.inr (Or.inr (Or.inl ((hpE.weakL Θ).castAnt hAnt)))
    · exact Or.inr (Or.inr (Or.inr ((hpF.weakL Θ).castAnt hAnt)))
  | weakR _ d₀ _ =>
    intro Γ hS hΓ; simp only [Sequent.mk.injEq] at hS
    rcases ikdTree_visser_none d₀ (Sequent.ext hS.1 rfl) hΓ with h₁ | h₂
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
  | @andL Γ₀ Δ₀ r P Q _ _ =>
    intro Γ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact False.elim (isVisserAnt_not_mem_nablaIter hΓ (H := P.and Q) r
      (Formula.not_isNabla_and _ _) (by simp) (by simp)
      (hS.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
  | @orL Γ₀ Δ₀ r P Q _ _ _ _ =>
    intro Γ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact False.elim (isVisserAnt_not_mem_nablaIter hΓ (H := P.or Q) r
      (Formula.not_isNabla_or _ _) (by simp) (by simp)
      (hS.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
  | @orR1 Γ₀ E' F' d₀ _ =>
    intro Γ hS _; simp only [Sequent.mk.injEq, Option.some.injEq, Formula.or.injEq] at hS
    rcases hS with ⟨rfl, rfl, rfl⟩
    refine Or.inr (Or.inr (Or.inl ?_)); rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₀⟩
  | @orR2 Γ₀ E' F' d₀ _ =>
    intro Γ hS _; simp only [Sequent.mk.injEq, Option.some.injEq, Formula.or.injEq] at hS
    rcases hS with ⟨rfl, rfl, rfl⟩
    refine Or.inr (Or.inr (Or.inr ?_)); rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₀⟩
  | @impL Γ₀ Δ₀ r P Q d₁ _ _ _ =>
    intro Γ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact Or.inr (Or.inl (isVisserAnt_impL hΓ hS.1 d₁))
  | @himpL Γ₀ Δ₀ r P Q d₁ _ _ _ =>
    intro Γ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact Or.inl (isVisserAnt_himpL hΓ hS.1 d₁)

/-- Admissibility of the disjunctive Visser's rules in $\mathsf{iK_d}$: if the implication from
$X = \bigwedge_{i \in I} \nabla^{m_i}(A_i \supset B_i) \wedge
\bigwedge_{j \in J} \nabla^{n_j}(C_j \to D_j)$ to $E \vee F$ belongs to $\mathsf{iK_d}$, then
$\mathsf{iK_d}$ proves $X \to \nabla^{m_i} A_i$ for some $i \in I$, or $X \to \nabla^{n_j - 1} C_j$
for some $j \in J$ with $1 \le n_j$, or $X \to E$, or $X \to F$. -/
theorem disjunctive_visser_ikdLogic {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (m : ι₁ → ℕ) (n : ι₂ → ℕ)
    (A B : ι₁ → Formula V) (C D : ι₂ → Formula V) (E F : Formula V) :
    let X := (Formula.bigConj I (fun i ↦ ((A i).himp (B i)).nablaIter (m i))).and
      (Formula.bigConj J (fun j ↦ ((C j).imp (D j)).nablaIter (n j)))
    X.imp (E.or F) ∈ ikdLogic V →
      (∃ i ∈ I, X.imp ((A i).nablaIter (m i)) ∈ ikdLogic V) ∨
      (∃ j ∈ J, 1 ≤ n j ∧ X.imp ((C j).nablaIter (n j - 1)) ∈ ikdLogic V) ∨
      X.imp E ∈ ikdLogic V ∨
      X.imp F ∈ ikdLogic V := by
  intro X hX
  let f : ι₁ → Formula V := fun i ↦ ((A i).himp (B i)).nablaIter (m i)
  let g : ι₂ → Formula V := fun j ↦ ((C j).imp (D j)).nablaIter (n j)
  have hProv := ikdProves_of_mem_visserImp I J f g hX
  rw [ikdProves_def, ikdProvesFrom_def] at hProv; rcases hProv with ⟨d⟩
  rcases ikdTree_visser_or d rfl (isVisserAnt_initial I J m n A B C D) with
    ⟨i, hi, hp⟩ | ⟨j, hj, hnj, hp⟩ | hpE | hpF
  · exact Or.inl ⟨i, hi, mem_visserImp_of_ikdProves I J f g hp⟩
  · exact Or.inr (Or.inl ⟨j, hj, hnj, mem_visserImp_of_ikdProves I J f g hp⟩)
  · exact Or.inr (Or.inr (Or.inl (mem_visserImp_of_ikdProves I J f g hpE)))
  · exact Or.inr (Or.inr (Or.inr (mem_visserImp_of_ikdProves I J f g hpF)))

/-- Admissibility of the disjunctive Visser's rules in $\mathsf{iK_{d*}}$: if the implication from
$X = \bigwedge_{i \in I} \nabla^{m_i}(A_i \to B_i)$ to $C \vee D$ belongs to $\mathsf{iK_{d*}}$,
then $\mathsf{iK_{d*}}$ proves $X \to \nabla^{m_i - 1} A_i$ for some $i \in I$ with $1 \le m_i$,
or $X \to C$, or $X \to D$. -/
theorem disjunctive_visser_ikdStarLogic {V : Type u} {ι : Type w}
    (I : Finset ι) (m : ι → ℕ) (A B : ι → FormulaStar V) (C D : FormulaStar V) :
    let X := FormulaStar.bigConj I (fun i ↦ ((A i).imp (B i)).nablaIter (m i))
    X.imp (C.or D) ∈ ikdStarLogic V →
      (∃ i ∈ I, 1 ≤ m i ∧ X.imp ((A i).nablaIter (m i - 1)) ∈ ikdStarLogic V) ∨
      X.imp C ∈ ikdStarLogic V ∨
      X.imp D ∈ ikdStarLogic V := by
  intro X hX
  let A₀ : Empty → Formula V := Empty.elim
  let m₀ : Empty → ℕ := Empty.elim
  let g : ι → Formula V := fun i ↦ ((A i).toFormula.imp (B i).toFormula).nablaIter (m i)
  have hXForm : X.toFormula = Formula.bigConj I g := by
    simp only [X, g, FormulaStar.toFormula_bigConj, FormulaStar.toFormula_nablaIter,
      FormulaStar.toFormula_imp]
  have hIn : ((Formula.bigConj (∅ : Finset Empty)
      (fun e ↦ ((A₀ e).himp (A₀ e)).nablaIter (m₀ e))).and
      (Formula.bigConj I g)).imp (C.toFormula.or D.toFormula) ∈ ikdLogic V := by
    rw [Formula.bigConj_empty, mem_ikdLogic_top_and_imp_iff, ← hXForm]
    exact mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mp hX
  rcases disjunctive_visser_ikdLogic (∅ : Finset Empty) I m₀ m A₀ A₀
    (fun i ↦ (A i).toFormula) (fun i ↦ (B i).toFormula) C.toFormula D.toFormula hIn with
    ⟨e, _, _⟩ | ⟨i, hi, hmi, hp⟩ | hpC | hpD
  · exact e.elim
  · rw [Formula.bigConj_empty, mem_ikdLogic_top_and_imp_iff, ← hXForm] at hp
    refine Or.inl ⟨i, hi, hmi, mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mpr ?_⟩
    simpa only [FormulaStar.toFormula_imp, FormulaStar.toFormula_nablaIter] using hp
  · rw [Formula.bigConj_empty, mem_ikdLogic_top_and_imp_iff, ← hXForm] at hpC
    exact Or.inr (Or.inl (mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mpr hpC))
  · rw [Formula.bigConj_empty, mem_ikdLogic_top_and_imp_iff, ← hXForm] at hpD
    exact Or.inr (Or.inr (mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mpr hpD))

private theorem mem_ikdLogic_iff_top_and_top_imp {V : Type u} {Z : Formula V} :
    Z ∈ ikdLogic V ↔ (Formula.and .top .top).imp Z ∈ ikdLogic V := by
  rw [mem_ikdLogic_top_and_imp_iff, mem_ikdLogic_iff_ikdProves, mem_ikdLogic_iff_ikdProves,
    ikdProves_empty_imp_iff]
  exact ⟨fun h ↦ (h.weakL {.top}).castAnt (zero_add {Formula.top}),
    fun h ↦ (ikdProves_cut IKdProves.topR
      (h.castAnt (zero_add {Formula.top}).symm)).castAnt (add_zero 0)⟩

/-- The disjunction property for $\mathsf{iK_d}$: whenever $A \vee B \in \mathsf{iK_d}$, either
$A \in \mathsf{iK_d}$ or $B \in \mathsf{iK_d}$. -/
theorem disjunction_property_ikdLogic {V : Type u} {A B : Formula V}
    (h : A.or B ∈ ikdLogic V) : A ∈ ikdLogic V ∨ B ∈ ikdLogic V := by
  let A₀ : Empty → Formula V := Empty.elim
  let m₀ : Empty → ℕ := Empty.elim
  have hIn : ((Formula.bigConj (∅ : Finset Empty)
      (fun e ↦ ((A₀ e).himp (A₀ e)).nablaIter (m₀ e))).and
      (Formula.bigConj (∅ : Finset Empty)
      (fun e ↦ ((A₀ e).imp (A₀ e)).nablaIter (m₀ e)))).imp (A.or B) ∈ ikdLogic V := by
    rw [Formula.bigConj_empty, Formula.bigConj_empty]
    exact mem_ikdLogic_iff_top_and_top_imp.mp h
  rcases disjunctive_visser_ikdLogic (∅ : Finset Empty) (∅ : Finset Empty)
    m₀ m₀ A₀ A₀ A₀ A₀ A B hIn with ⟨e, _, _⟩ | ⟨e, _, _⟩ | hA | hB
  · exact e.elim
  · exact e.elim
  · rw [Formula.bigConj_empty, Formula.bigConj_empty] at hA
    exact Or.inl (mem_ikdLogic_iff_top_and_top_imp.mpr hA)
  · rw [Formula.bigConj_empty, Formula.bigConj_empty] at hB
    exact Or.inr (mem_ikdLogic_iff_top_and_top_imp.mpr hB)

/-- The disjunction property for $\mathsf{iK_{d*}}$: whenever $A \vee B \in \mathsf{iK_{d*}}$,
either $A \in \mathsf{iK_{d*}}$ or $B \in \mathsf{iK_{d*}}$. -/
theorem disjunction_property_ikdStarLogic {V : Type u} {A B : FormulaStar V}
    (h : A.or B ∈ ikdStarLogic V) : A ∈ ikdStarLogic V ∨ B ∈ ikdStarLogic V := by
  rw [mem_ikdStarLogic_iff_toFormula_mem_ikdLogic, FormulaStar.toFormula_or] at h
  rcases disjunction_property_ikdLogic h with hA | hB
  · exact Or.inl (mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mpr hA)
  · exact Or.inr (mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mpr hB)

end DisjunctiveVisser

/-! ### Section 5 (`sec: AdmissibleRules`): Implicative and Heyting Implicative Visser's Rules -/

section ImplicativeVisser

private theorem ne_nablaIter_of_ne {V : Type u} {K H : Formula V} {k : ℕ}
    (hK : ¬ K.IsNabla) (hNe : K ≠ H) : K ≠ H.nablaIter k := by
  cases k with
  | zero => exact hNe
  | succ _ => rintro hEq; exact hK (hEq ▸ Formula.isNabla_nabla _)

private theorem ikdTree_visser_arrow {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    {A B : ι₁ → Formula V} {C D : ι₂ → Formula V} {E F H : Formula V} (s : ℕ)
    (hHNotAtom : ∀ p, Formula.atom p ≠ H) (hHNotTop : Formula.top ≠ H)
    (hHNotAnd : ∀ P Q, Formula.and P Q ≠ H) (hHNotOr : ∀ P Q, Formula.or P Q ≠ H)
    (hHNotNabla : ¬ H.IsNabla)
    (hImpR : ∀ {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ}
      {Γ₀ : Multiset (Formula V)} {E' F' : Formula V},
      E'.imp F' = H → IKdProves ⟨nablaMultiset 1 Γ₀ + {E'}, some F'⟩ →
      IsVisserAnt I J m n A B C D Γ₀ →
      IKdProves ⟨I.val.map (fun i ↦ ((A i).himp (B i)).nablaIter (m i + s)) +
        J.val.map (fun j ↦ ((C j).imp (D j)).nablaIter (n j + s)) + {E}, some F⟩)
    (hHimpR : ∀ {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ}
      {Γ₀ : Multiset (Formula V)} {E' F' : Formula V},
      E'.himp F' = H → IKdProves ⟨Γ₀ + {E'}, some F'⟩ →
      IsVisserAnt I J m n A B C D Γ₀ →
      IKdProves ⟨I.val.map (fun i ↦ ((A i).himp (B i)).nablaIter (m i + s)) +
        J.val.map (fun j ↦ ((C j).imp (D j)).nablaIter (n j + s)) + {E}, some F⟩)
    {S : Sequent V} (d : IKdTree ∅ S) :
    ∀ {I : Finset ι₁} {J : Finset ι₂} {m : ι₁ → ℕ} {n : ι₂ → ℕ}
      {Γ : Multiset (Formula V)} {k : ℕ},
      S = ⟨Γ, some (H.nablaIter k)⟩ →
      IsVisserAnt I J m n A B C D Γ →
      (∃ i ∈ I, IKdProves ⟨Γ, some ((A i).nablaIter (m i))⟩) ∨
      (∃ j ∈ J, 1 ≤ n j ∧ IKdProves ⟨Γ, some ((C j).nablaIter (n j - 1))⟩) ∨
      ∃ (I' : Finset ι₁) (J' : Finset ι₂),
        I' ⊆ I ∧ J' ⊆ J ∧ (∀ i ∈ I', k ≤ m i) ∧ (∀ j ∈ J', k ≤ n j) ∧
        IKdProves ⟨I'.val.map (fun i ↦ ((A i).himp (B i)).nablaIter (m i - k + s)) +
          J'.val.map (fun j ↦ ((C j).imp (D j)).nablaIter (n j - k + s)) + {E}, some F⟩ := by
  induction d with
  | byAssumption hA => cases hA
  | botL => intro _ _ _ _ _ _ hS _; simp only [Sequent.mk.injEq, reduceCtorEq, and_false] at hS
  | idAtom p =>
    intro _ _ _ _ _ _ hS _
    exact False.elim (ne_nablaIter_of_ne (Formula.not_isNabla_atom p) (hHNotAtom p)
      (Option.some.inj (congrArg Sequent.succedent hS)))
  | topR =>
    intro _ _ _ _ _ _ hS _
    exact False.elim (ne_nablaIter_of_ne Formula.not_isNabla_top hHNotTop
      (Option.some.inj (congrArg Sequent.succedent hS)))
  | andR _ _ _ _ =>
    intro _ _ _ _ _ _ hS _
    exact False.elim (ne_nablaIter_of_ne (Formula.not_isNabla_and _ _) (hHNotAnd _ _)
      (Option.some.inj (congrArg Sequent.succedent hS)))
  | orR1 _ _ _ _ =>
    intro _ _ _ _ _ _ hS _
    exact False.elim (ne_nablaIter_of_ne (Formula.not_isNabla_or _ _) (hHNotOr _ _)
      (Option.some.inj (congrArg Sequent.succedent hS)))
  | orR2 _ _ _ _ =>
    intro _ _ _ _ _ _ hS _
    exact False.elim (ne_nablaIter_of_ne (Formula.not_isNabla_or _ _) (hHNotOr _ _)
      (Option.some.inj (congrArg Sequent.succedent hS)))
  | @weakL Γ₀ Δ₀ Θ _ ih =>
    intro I J m n Γ k hS hΓ
    simp only [Sequent.mk.injEq] at hS; rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
    rcases ih rfl (fun G hG ↦ hΓ G (hAnt ▸ Multiset.mem_add.mpr (Or.inl hG))) with
      ⟨i, hi, hp⟩ | ⟨j, hj, hnj, hp⟩ | h₃
    · exact Or.inl ⟨i, hi, (hp.weakL Θ).castAnt hAnt⟩
    · exact Or.inr (Or.inl ⟨j, hj, hnj, (hp.weakL Θ).castAnt hAnt⟩)
    · exact Or.inr (Or.inr h₃)
  | weakR _ d₀ _ =>
    intro I J m n Γ _ hS hΓ; simp only [Sequent.mk.injEq] at hS
    rcases ikdTree_visser_none d₀ (Sequent.ext hS.1 rfl) hΓ with h₁ | h₂
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
  | @andL Γ₀ Δ₀ r P Q _ _ =>
    intro _ _ _ _ Γ _ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact False.elim (isVisserAnt_not_mem_nablaIter hΓ (H := P.and Q) r
      (Formula.not_isNabla_and _ _) (by simp) (by simp)
      (hS.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
  | @orL Γ₀ Δ₀ r P Q _ _ _ _ =>
    intro _ _ _ _ Γ _ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact False.elim (isVisserAnt_not_mem_nablaIter hΓ (H := P.or Q) r
      (Formula.not_isNabla_or _ _) (by simp) (by simp)
      (hS.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
  | @impL Γ₀ Δ₀ r P Q d₁ _ _ _ =>
    intro _ _ _ _ _ _ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact Or.inr (Or.inl (isVisserAnt_impL hΓ hS.1 d₁))
  | @himpL Γ₀ Δ₀ r P Q d₁ _ _ _ =>
    intro _ _ _ _ _ _ hS hΓ; simp only [Sequent.mk.injEq] at hS
    exact Or.inl (isVisserAnt_himpL hΓ hS.1 d₁)
  | @impR Γ₀ E' F' d₀ _ =>
    intro I J m n Γ k hS hΓ
    simp only [Sequent.mk.injEq, Option.some.injEq] at hS; rcases hS with ⟨rfl, hSuc⟩
    cases k with
    | succ _ => exact False.elim (Formula.not_isNabla_imp E' F' (hSuc ▸ Formula.isNabla_nabla _))
    | zero =>
      have hd₀ : IKdProves ⟨nablaMultiset 1 Γ₀ + {E'}, some F'⟩ := by
        rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₀⟩
      exact Or.inr (Or.inr ⟨I, J, Finset.Subset.refl I, Finset.Subset.refl J,
        fun _ _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _, hImpR hSuc hd₀ hΓ⟩)
  | @himpR Γ₀ E' F' d₀ _ =>
    intro I J m n Γ k hS hΓ
    simp only [Sequent.mk.injEq, Option.some.injEq] at hS; rcases hS with ⟨rfl, hSuc⟩
    cases k with
    | succ _ => exact False.elim (Formula.not_isNabla_himp E' F' (hSuc ▸ Formula.isNabla_nabla _))
    | zero =>
      have hd₀ : IKdProves ⟨Γ₀ + {E'}, some F'⟩ := by
        rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₀⟩
      exact Or.inr (Or.inr ⟨I, J, Finset.Subset.refl I, Finset.Subset.refl J,
        fun _ _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _, hHimpR hSuc hd₀ hΓ⟩)
  | @ruleN Γ' Δ' _ ih =>
    intro I J m n Γ k hS hΓ
    simp only [Sequent.mk.injEq] at hS; rcases hS with ⟨hAnt, hSuc⟩
    cases Δ' with
    | none => simp only [Option.map_none, reduceCtorEq] at hSuc
    | some G =>
      simp only [Option.map_some, Option.some.injEq] at hSuc
      cases k with
      | zero =>
        rw [Formula.nablaIter_zero] at hSuc
        exact False.elim (hHNotNabla (hSuc ▸ Formula.isNabla_nabla G))
      | succ k' =>
        rw [Formula.nablaIter_succ, Formula.nabla.injEq] at hSuc
        rcases ih (Sequent.ext rfl (congrArg some hSuc))
          (isVisserAnt_of_nablaMultiset_one (hAnt ▸ hΓ)) with
          h₁ | h₂ | ⟨I', J', hI', hJ', hm', hn', hp⟩
        · exact Or.inl (lift_visser_himp_ruleN hAnt h₁)
        · exact Or.inr (Or.inl (lift_visser_imp_ruleN hAnt h₂))
        · refine Or.inr (Or.inr ⟨I', J',
            hI'.trans (Finset.filter_subset _ I), hJ'.trans (Finset.filter_subset _ J),
            fun i hi ↦ ?_, fun j hj ↦ ?_, ?_⟩)
          · have h1 := (Finset.mem_filter.mp (hI' hi)).2; have h2 := hm' i hi; omega
          · have h1 := (Finset.mem_filter.mp (hJ' hj)).2; have h2 := hn' j hj; omega
          · have hFunI : (fun i ↦ ((A i).himp (B i)).nablaIter (m i - 1 - k' + s)) =
                (fun i ↦ ((A i).himp (B i)).nablaIter (m i - (k' + 1) + s)) := by
              funext i; congr 1; omega
            have hFunJ : (fun j ↦ ((C j).imp (D j)).nablaIter (n j - 1 - k' + s)) =
                (fun j ↦ ((C j).imp (D j)).nablaIter (n j - (k' + 1) + s)) := by
              funext j; congr 1; omega
            rwa [hFunI, hFunJ] at hp

/-- Admissibility of the implicative Visser's rules in $\mathsf{iK_d}$: if the implication from
$X = \bigwedge_{i \in I} \nabla^{m_i}(A_i \supset B_i) \wedge
\bigwedge_{j \in J} \nabla^{n_j}(C_j \to D_j)$ to $\nabla^k(E \to F)$ belongs to $\mathsf{iK_d}$,
then either $\mathsf{iK_d}$ proves $X \to \nabla^{m_i} A_i$ for some $i \in I$, or
$\mathsf{iK_d}$ proves $X \to \nabla^{n_j - 1} C_j$ for some $j \in J$ with $1 \le n_j$, or there
exist subsets $I' \subseteq I$ and $J' \subseteq J$ with $k \le m_i$ ($i \in I'$) and $k \le n_j$
($j \in J'$) such that $\mathsf{iK_d}$ proves
$(\bigwedge_{i \in I'} \nabla^{m_i - k + 1}(A_i \supset B_i) \wedge
\bigwedge_{j \in J'} \nabla^{n_j - k + 1}(C_j \to D_j) \wedge E) \to F$. -/
theorem implicative_visser_ikdLogic {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (m : ι₁ → ℕ) (n : ι₂ → ℕ)
    (A B : ι₁ → Formula V) (C D : ι₂ → Formula V) (E F : Formula V) (k : ℕ) :
    let X := (Formula.bigConj I (fun i ↦ ((A i).himp (B i)).nablaIter (m i))).and
      (Formula.bigConj J (fun j ↦ ((C j).imp (D j)).nablaIter (n j)))
    X.imp ((E.imp F).nablaIter k) ∈ ikdLogic V →
      (∃ i ∈ I, X.imp ((A i).nablaIter (m i)) ∈ ikdLogic V) ∨
      (∃ j ∈ J, 1 ≤ n j ∧ X.imp ((C j).nablaIter (n j - 1)) ∈ ikdLogic V) ∨
      ∃ (I' : Finset ι₁) (J' : Finset ι₂),
        I' ⊆ I ∧ J' ⊆ J ∧ (∀ i ∈ I', k ≤ m i) ∧ (∀ j ∈ J', k ≤ n j) ∧
        (((Formula.bigConj I' (fun i ↦ ((A i).himp (B i)).nablaIter (m i - k + 1))).and
          (Formula.bigConj J' (fun j ↦ ((C j).imp (D j)).nablaIter (n j - k + 1)))).and E).imp F
          ∈ ikdLogic V := by
  intro X hX
  let f : ι₁ → Formula V := fun i ↦ ((A i).himp (B i)).nablaIter (m i)
  let g : ι₂ → Formula V := fun j ↦ ((C j).imp (D j)).nablaIter (n j)
  have hProv := ikdProves_of_mem_visserImp I J f g hX
  rw [ikdProves_def, ikdProvesFrom_def] at hProv; rcases hProv with ⟨d⟩
  rcases ikdTree_visser_arrow (A := A) (B := B) (C := C) (D := D) (E := E) (F := F) (H := E.imp F) 1
    (by simp) (by simp) (by simp) (by simp) (Formula.not_isNabla_imp E F)
    (fun hEq hd₀ hΓ ↦ by
      injection hEq with hE hF; subst hE hF
      refine ikdProves_of_mem_subset (fun Y hY ↦ ?_) hd₀
      rcases mem_nablaMultiset.mp hY with ⟨G, hG, rfl⟩
      rcases hΓ G hG with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · refine Multiset.mem_add.mpr (Or.inl ?_)
        rw [Formula.nablaIter_one, ← Formula.nablaIter_succ]
        exact Multiset.mem_map_of_mem _ hi
      · refine Multiset.mem_add.mpr (Or.inr ?_)
        rw [Formula.nablaIter_one, ← Formula.nablaIter_succ]
        exact Multiset.mem_map_of_mem _ hj)
    (fun hEq _ _ ↦ by cases hEq)
    d rfl (isVisserAnt_initial I J m n A B C D) with
    ⟨i, hi, hp⟩ | ⟨j, hj, hnj, hp⟩ | ⟨I', J', hI', hJ', hm', hn', hp⟩
  · exact Or.inl ⟨i, hi, mem_visserImp_of_ikdProves I J f g hp⟩
  · exact Or.inr (Or.inl ⟨j, hj, hnj, mem_visserImp_of_ikdProves I J f g hp⟩)
  · exact Or.inr (Or.inr ⟨I', J', hI', hJ', hm', hn', mem_visserAndImp_of_ikdProves I' J' _ _ hp⟩)

/-- Admissibility of the implicative Visser's rules in $\mathsf{iK_{d*}}$: if the implication from
$X = \bigwedge_{i \in I} \nabla^{m_i}(A_i \to B_i)$ to $\nabla^k(C \to D)$ belongs to
$\mathsf{iK_{d*}}$, then either $\mathsf{iK_{d*}}$ proves $X \to \nabla^{m_i - 1} A_i$ for some
$i \in I$ with $1 \le m_i$, or there exists $I' \subseteq I$ with $k \le m_i$ for all $i \in I'$
such that $\mathsf{iK_{d*}}$ proves
$(\bigwedge_{i \in I'} \nabla^{m_i - k + 1}(A_i \to B_i) \wedge C) \to D$. -/
theorem implicative_visser_ikdStarLogic {V : Type u} {ι : Type w}
    (I : Finset ι) (m : ι → ℕ) (A B : ι → FormulaStar V) (C D : FormulaStar V) (k : ℕ) :
    let X := FormulaStar.bigConj I (fun i ↦ ((A i).imp (B i)).nablaIter (m i))
    X.imp ((C.imp D).nablaIter k) ∈ ikdStarLogic V →
      (∃ i ∈ I, 1 ≤ m i ∧ X.imp ((A i).nablaIter (m i - 1)) ∈ ikdStarLogic V) ∨
      ∃ I' : Finset ι, I' ⊆ I ∧ (∀ i ∈ I', k ≤ m i) ∧
        ((FormulaStar.bigConj I' (fun i ↦ ((A i).imp (B i)).nablaIter (m i - k + 1))).and C).imp
          D ∈ ikdStarLogic V := by
  intro X hX
  let A₀ : Empty → Formula V := Empty.elim
  let m₀ : Empty → ℕ := Empty.elim
  let g : ι → Formula V := fun i ↦ ((A i).toFormula.imp (B i).toFormula).nablaIter (m i)
  have hXForm : X.toFormula = Formula.bigConj I g := by
    simp only [X, g, FormulaStar.toFormula_bigConj, FormulaStar.toFormula_nablaIter,
      FormulaStar.toFormula_imp]
  have hIn : ((Formula.bigConj (∅ : Finset Empty)
      (fun e ↦ ((A₀ e).himp (A₀ e)).nablaIter (m₀ e))).and
      (Formula.bigConj I g)).imp ((C.toFormula.imp D.toFormula).nablaIter k) ∈ ikdLogic V := by
    rw [Formula.bigConj_empty, mem_ikdLogic_top_and_imp_iff, ← hXForm]
    simpa only [FormulaStar.toFormula_imp, FormulaStar.toFormula_nablaIter] using
      mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mp hX
  rcases implicative_visser_ikdLogic (∅ : Finset Empty) I m₀ m A₀ A₀
    (fun i ↦ (A i).toFormula) (fun i ↦ (B i).toFormula) C.toFormula D.toFormula k hIn with
    ⟨e, _, _⟩ | ⟨i, hi, hmi, hp⟩ | ⟨E', I', hE', hI', _, hm', hp⟩
  · exact e.elim
  · rw [Formula.bigConj_empty, mem_ikdLogic_top_and_imp_iff, ← hXForm] at hp
    refine Or.inl ⟨i, hi, hmi, mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mpr ?_⟩
    simpa only [FormulaStar.toFormula_imp, FormulaStar.toFormula_nablaIter] using hp
  · have hEmpty : E' = ∅ := Finset.subset_empty.mp hE'
    subst hEmpty
    rw [Formula.bigConj_empty, mem_ikdLogic_top_and_and_imp_iff] at hp
    refine Or.inr ⟨I', hI', hm', mem_ikdStarLogic_iff_toFormula_mem_ikdLogic.mpr ?_⟩
    simpa only [FormulaStar.toFormula_imp, FormulaStar.toFormula_and, FormulaStar.toFormula_bigConj,
      FormulaStar.toFormula_nablaIter] using hp

/-- Admissibility of the Heyting implicative Visser's rules in $\mathsf{iK_d}$: if the implication
from $X = \bigwedge_{i \in I} \nabla^{m_i}(A_i \supset B_i) \wedge
\bigwedge_{j \in J} \nabla^{n_j}(C_j \to D_j)$ to $\nabla^k(E \supset F)$ belongs to
$\mathsf{iK_d}$, then either $\mathsf{iK_d}$ proves $X \to \nabla^{m_i} A_i$ for some $i \in I$, or
$\mathsf{iK_d}$ proves $X \to \nabla^{n_j - 1} C_j$ for some $j \in J$ with $1 \le n_j$, or there
exist subsets $I' \subseteq I$ and $J' \subseteq J$ with $k \le m_i$ ($i \in I'$) and $k \le n_j$
($j \in J'$) such that $\mathsf{iK_d}$ proves
$(\bigwedge_{i \in I'} \nabla^{m_i - k}(A_i \supset B_i) \wedge
\bigwedge_{j \in J'} \nabla^{n_j - k}(C_j \to D_j) \wedge E) \to F$. -/
theorem heyting_implicative_visser_ikdLogic {V : Type u} {ι₁ : Type w₁} {ι₂ : Type w₂}
    (I : Finset ι₁) (J : Finset ι₂) (m : ι₁ → ℕ) (n : ι₂ → ℕ)
    (A B : ι₁ → Formula V) (C D : ι₂ → Formula V) (E F : Formula V) (k : ℕ) :
    let X := (Formula.bigConj I (fun i ↦ ((A i).himp (B i)).nablaIter (m i))).and
      (Formula.bigConj J (fun j ↦ ((C j).imp (D j)).nablaIter (n j)))
    X.imp ((E.himp F).nablaIter k) ∈ ikdLogic V →
      (∃ i ∈ I, X.imp ((A i).nablaIter (m i)) ∈ ikdLogic V) ∨
      (∃ j ∈ J, 1 ≤ n j ∧ X.imp ((C j).nablaIter (n j - 1)) ∈ ikdLogic V) ∨
      ∃ (I' : Finset ι₁) (J' : Finset ι₂),
        I' ⊆ I ∧ J' ⊆ J ∧ (∀ i ∈ I', k ≤ m i) ∧ (∀ j ∈ J', k ≤ n j) ∧
        (((Formula.bigConj I' (fun i ↦ ((A i).himp (B i)).nablaIter (m i - k))).and
          (Formula.bigConj J' (fun j ↦ ((C j).imp (D j)).nablaIter (n j - k)))).and E).imp F
          ∈ ikdLogic V := by
  intro X hX
  let f : ι₁ → Formula V := fun i ↦ ((A i).himp (B i)).nablaIter (m i)
  let g : ι₂ → Formula V := fun j ↦ ((C j).imp (D j)).nablaIter (n j)
  have hProv := ikdProves_of_mem_visserImp I J f g hX
  rw [ikdProves_def, ikdProvesFrom_def] at hProv; rcases hProv with ⟨d⟩
  rcases ikdTree_visser_arrow (A := A) (B := B) (C := C) (D := D) (E := E) (F := F)
    (H := E.himp F) 0 (by simp) (by simp) (by simp) (by simp) (Formula.not_isNabla_himp E F)
    (fun hEq _ _ ↦ by cases hEq)
    (fun hEq hd₀ hΓ ↦ by
      injection hEq with hE hF; subst hE hF
      refine ikdProves_of_mem_subset (fun G hG ↦ ?_) hd₀
      rcases hΓ G hG with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hi))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hj)))
    d rfl (isVisserAnt_initial I J m n A B C D) with
    ⟨i, hi, hp⟩ | ⟨j, hj, hnj, hp⟩ | ⟨I', J', hI', hJ', hm', hn', hp⟩
  · exact Or.inl ⟨i, hi, mem_visserImp_of_ikdProves I J f g hp⟩
  · exact Or.inr (Or.inl ⟨j, hj, hnj, mem_visserImp_of_ikdProves I J f g hp⟩)
  · exact Or.inr (Or.inr ⟨I', J', hI', hJ', hm', hn', mem_visserAndImp_of_ikdProves I' J' _ _ hp⟩)

end ImplicativeVisser

end Papers.arxiv_2502_09456

end
