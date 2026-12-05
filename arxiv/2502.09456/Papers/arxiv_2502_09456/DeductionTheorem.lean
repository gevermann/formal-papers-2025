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
# Modified Deduction Theorem for $\mathbf{iK_d^+}$ and $\mathbf{iK_{d*}^+}$

This module formalizes Section 3.3 (failure of the standard $\mathbf{LJ}$-style deduction theorem,
derivability of modal variants from a singleton assumption, and Theorem 10 establishing the
modified deduction theorem in both multiset and finite-set forms for $\mathbf{iK_d^+}$ and
$\mathbf{iK_{d*}^+}$) of Amirhossein Akbar Tabatabai, Majid Alizadeh, and Alireza Mahmoudian,
*"A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic Topological Logic"*,
arXiv:2502.09456v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_09456.not_ikdStarProves_atom_imp_nabla_atom`: motivating counterexample to
  the classical deduction theorem in $\mathbf{iK_{d*}}$, pairing
  $\{\Rightarrow p\} \vdash_{\mathbf{iK_{d*}}} \, \Rightarrow \nabla p$ with
  $\mathbf{iK_{d*}} \nvdash p \Rightarrow \nabla p$ (complementing
  `not_ikdProves_atom_imp_nabla_atom` for $\mathbf{iK_d}$).
- `Papers.arxiv_2502_09456.ikdProvesFrom_singleton_of_isVariant` and
  `Papers.arxiv_2502_09456.ikdStarProvesFrom_singleton_of_isVariant`: cut-free derivability
  $\{\Rightarrow A\} \vdash \, \Rightarrow B$ for every modal variant $B$ of $A$ in $\mathbf{iK_d}$
  and $\mathbf{iK_{d*}}$.
- `Papers.arxiv_2502_09456.ikdPlusProvesFrom_singleton_iff_multiset`,
  `Papers.arxiv_2502_09456.ikdPlusProvesFrom_singleton_iff`,
  `Papers.arxiv_2502_09456.ikdStarPlusProvesFrom_singleton_iff_multiset`, and
  `Papers.arxiv_2502_09456.ikdStarPlusProvesFrom_singleton_iff`: Theorem 10, characterizing
  $\{\Rightarrow A\} \vdash \Gamma \Rightarrow \Delta$ in
  $\mathbf{iK_d^+}$ (resp. $\mathbf{iK_{d*}^+}$) via cut-free provability of
  $\Gamma, \Xi \Rightarrow \Delta$ in $\mathbf{iK_d}$ (resp. $\mathbf{iK_{d*}}$) for a multiset or
  finite set $\Xi$ of modal variants of $A$.

## Source correspondence

- `main.tex`, Section 3.3 (line 862):
  `not_ikdStarProves_atom_imp_nabla_atom`.
- `main.tex`, Section 3.3 (line 954):
  `ikdProvesFrom_singleton_of_isVariant`, `ikdStarProvesFrom_singleton_of_isVariant`.
- `main.tex`, Section 3.3, Theorem 10 (`\label{thm:deduction}`,
  lines 876–955): `ikdPlusProvesFrom_singleton_iff_multiset`, `ikdPlusProvesFrom_singleton_iff`,
  `ikdStarPlusProvesFrom_singleton_iff_multiset`, `ikdStarPlusProvesFrom_singleton_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u

section DeductionTheorem
variable {V : Type u}

/-! ### Motivating Counterexample and Derivability of Modal Variants -/

/-- Failure of the $\mathbf{LJ}$-style deduction theorem in $\mathbf{iK_{d*}}$:
$\{\Rightarrow p\} \vdash_{\mathbf{iK_{d*}}} \, \Rightarrow \nabla p$ holds by rule $(N)$, whereas
$p \Rightarrow \nabla p$ is not provable in $\mathbf{iK_{d*}}$. -/
theorem not_ikdStarProves_atom_imp_nabla_atom (p : V) :
    IKdStarProvesFrom {⟨0, some (.atom p)⟩} ⟨0, some (.nabla (.atom p))⟩ ∧
      ¬ IKdStarProves ⟨{.atom p}, some (.nabla (.atom p))⟩ := by
  refine ⟨?_, ?_⟩
  · rw [ikdStarProvesFrom_def]
    exact ⟨(IKdStarTree.ruleN (IKdStarTree.byAssumption (Set.mem_singleton _))).castSeq (by simp)⟩
  · rw [ikdStarProves_iff_ikdProves]
    simpa using (not_ikdProves_atom_imp_nabla_atom p).2

/-- For every modal variant $B$ of $A$ in $\mathcal{L}$, the sequent $\Rightarrow B$ is cut-free
derivable from $\{\Rightarrow A\}$ in $\mathbf{iK_d}$. -/
theorem ikdProvesFrom_singleton_of_isVariant {A B : Formula V} (h : A.IsVariant B) :
    IKdProvesFrom {⟨0, some A⟩} ⟨0, some B⟩ := by
  induction h with
  | refl =>
    rw [ikdProvesFrom_def]
    exact ⟨.byAssumption (Set.mem_singleton _)⟩
  | nabla _ ih =>
    rw [ikdProvesFrom_def] at ih ⊢
    rcases ih with ⟨d⟩
    exact ⟨(IKdTree.ruleN d).castSeq (by simp)⟩
  | @box B₀ _ ih =>
    have hBox : IKdProvesFrom {⟨0, some B₀⟩} ⟨0, some B₀.box⟩ := by
      simpa using ikdProvesFrom_box (0 : Multiset (Formula V)) B₀
    exact hBox.trans fun _ hS ↦ Set.eq_of_mem_singleton hS ▸ ih

/-- For every modal variant $B$ of $A$ in $\mathcal{L}_*$, the sequent $\Rightarrow B$ is cut-free
derivable from $\{\Rightarrow A\}$ in $\mathbf{iK_{d*}}$. -/
theorem ikdStarProvesFrom_singleton_of_isVariant {A B : FormulaStar V} (h : A.IsVariant B) :
    IKdStarProvesFrom {⟨0, some A⟩} ⟨0, some B⟩ := by
  induction h with
  | refl =>
    rw [ikdStarProvesFrom_def]
    exact ⟨.byAssumption (Set.mem_singleton _)⟩
  | nabla _ ih =>
    rw [ikdStarProvesFrom_def] at ih ⊢
    rcases ih with ⟨d⟩
    exact ⟨(IKdStarTree.ruleN d).castSeq (by simp)⟩
  | @box B₀ _ ih =>
    have hBox : IKdStarProvesFrom {⟨0, some B₀⟩} ⟨0, some B₀.box⟩ := by
      simpa using ikdStarProvesFrom_box (0 : Multiset (FormulaStar V)) B₀
    exact hBox.trans fun _ hS ↦ Set.eq_of_mem_singleton hS ▸ ih

/-! ### Modified Deduction Theorem for $\mathbf{iK_d^+}$ -/

private theorem forall_mem_add {α : Type u} {P : α → Prop} {Ξ₁ Ξ₂ : Multiset α}
    (h₁ : ∀ x ∈ Ξ₁, P x) (h₂ : ∀ x ∈ Ξ₂, P x) :
    ∀ x ∈ Ξ₁ + Ξ₂, P x := fun x hx ↦
  (Multiset.mem_add.mp hx).elim (h₁ x) (h₂ x)

private theorem ikdPlusTree_deduction_aux {A : Formula V} {S : Sequent V}
    (d : IKdPlusTree {⟨0, some A⟩} S) :
    ∃ Ξ : Multiset (Formula V),
      (∀ B ∈ Ξ, B ∈ A.variants) ∧ IKdProves ⟨S.antecedent + Ξ, S.succedent⟩ := by
  induction d with
  | byAssumption hS =>
    rcases Set.eq_of_mem_singleton hS with rfl
    refine ⟨{A}, fun B hB ↦ ?_, (ikdProves_id A).castAnt (zero_add {A}).symm⟩
    rw [Multiset.mem_singleton] at hB
    subst hB
    exact Formula.mem_variants_iff.mpr .refl
  | idAtom p => exact ⟨0, by simp, (IKdProves.idAtom p).castAnt (add_zero _).symm⟩
  | botL => exact ⟨0, by simp, IKdProves.botL.castAnt (add_zero _).symm⟩
  | topR => exact ⟨0, by simp, IKdProves.topR.castAnt (add_zero _).symm⟩
  | weakL Θ _ ih =>
    rcases ih with ⟨Ξ, hΞ, hProv⟩
    exact ⟨Ξ, hΞ, (hProv.weakL Θ).castAnt (by dsimp only; ac_rfl)⟩
  | weakR B _ ih =>
    rcases ih with ⟨Ξ, hΞ, hProv⟩
    exact ⟨Ξ, hΞ, hProv.weakR B⟩
  | @cut _ Θ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Ξ₁, hΞ₁, hProv₁⟩
    rcases ih₂ with ⟨Ξ₂, hΞ₂, hProv₂⟩
    exact ⟨Ξ₁ + Ξ₂, forall_mem_add hΞ₁ hΞ₂,
      (ikdProves_cut (Θ := Θ + Ξ₂) hProv₁
        (hProv₂.castAnt (by dsimp only; ac_rfl))).castAnt (by dsimp only; ac_rfl)⟩
  | @andL Γ₀ _ n B C _ ih =>
    rcases ih with ⟨Ξ, hΞ, hProv⟩
    exact ⟨Ξ, hΞ, (IKdProves.andL (Γ := Γ₀ + Ξ) n B C
      (hProv.castAnt (by dsimp only; ac_rfl))).castAnt (by dsimp only; ac_rfl)⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Ξ₁, hΞ₁, hProv₁⟩
    rcases ih₂ with ⟨Ξ₂, hΞ₂, hProv₂⟩
    exact ⟨Ξ₁ + Ξ₂, forall_mem_add hΞ₁ hΞ₂,
      ((hProv₁.weakL Ξ₂).castAnt (by ac_rfl)).andR ((hProv₂.weakL Ξ₁).castAnt (by ac_rfl))⟩
  | @orL Γ₀ _ n B C _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Ξ₁, hΞ₁, hProv₁⟩
    rcases ih₂ with ⟨Ξ₂, hΞ₂, hProv₂⟩
    exact ⟨Ξ₁ + Ξ₂, forall_mem_add hΞ₁ hΞ₂,
      (IKdProves.orL (Γ := Γ₀ + (Ξ₁ + Ξ₂)) n B C
        ((hProv₁.weakL Ξ₂).castAnt (by dsimp only; ac_rfl))
        ((hProv₂.weakL Ξ₁).castAnt (by dsimp only; ac_rfl))).castAnt (by dsimp only; ac_rfl)⟩
  | orR1 B C _ ih =>
    rcases ih with ⟨Ξ, hΞ, hProv⟩
    exact ⟨Ξ, hΞ, hProv.orR1 B C⟩
  | orR2 B C _ ih =>
    rcases ih with ⟨Ξ, hΞ, hProv⟩
    exact ⟨Ξ, hΞ, hProv.orR2 B C⟩
  | @impL Γ₀ _ n B C _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Ξ₁, hΞ₁, hProv₁⟩
    rcases ih₂ with ⟨Ξ₂, hΞ₂, hProv₂⟩
    exact ⟨Ξ₁ + Ξ₂, forall_mem_add hΞ₁ hΞ₂,
      (IKdProves.impL (Γ := Γ₀ + (Ξ₁ + Ξ₂)) n B C
        ((hProv₁.weakL Ξ₂).castAnt (by dsimp only; ac_rfl))
        ((hProv₂.weakL Ξ₁).castAnt (by dsimp only; ac_rfl))).castAnt (by dsimp only; ac_rfl)⟩
  | impR _ ih =>
    rcases ih with ⟨Ξ, hΞ, hProv⟩
    refine ⟨boxMultiset Ξ, fun X hX ↦ ?_, ikdProves_impR_box (hProv.castAnt (by ac_rfl))⟩
    rcases mem_boxMultiset.mp hX with ⟨Y, hY, rfl⟩
    exact Formula.mem_variants_iff.mpr (Formula.mem_variants_iff.mp (hΞ Y hY)).box
  | @himpL Γ₀ _ n B C _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Ξ₁, hΞ₁, hProv₁⟩
    rcases ih₂ with ⟨Ξ₂, hΞ₂, hProv₂⟩
    exact ⟨Ξ₁ + Ξ₂, forall_mem_add hΞ₁ hΞ₂,
      (IKdProves.himpL (Γ := Γ₀ + (Ξ₁ + Ξ₂)) n B C
        ((hProv₁.weakL Ξ₂).castAnt (by dsimp only; ac_rfl))
        ((hProv₂.weakL Ξ₁).castAnt (by dsimp only; ac_rfl))).castAnt (by dsimp only; ac_rfl)⟩
  | himpR _ ih =>
    rcases ih with ⟨Ξ, hΞ, hProv⟩
    exact ⟨Ξ, hΞ, (hProv.castAnt (by ac_rfl)).himpR⟩
  | @ruleN Γ₀ _ _ ih =>
    rcases ih with ⟨Ξ, hΞ, hProv⟩
    refine ⟨nablaMultiset 1 Ξ, fun X hX ↦ ?_,
      hProv.ruleN.castAnt (nablaMultiset_add_multiset 1 Γ₀ Ξ)⟩
    rcases mem_nablaMultiset.mp hX with ⟨Y, hY, rfl⟩
    rw [Formula.nablaIter_one]
    exact Formula.mem_variants_iff.mpr (Formula.mem_variants_iff.mp (hΞ Y hY)).nabla

/-- Modified deduction theorem for $\mathbf{iK_d^+}$ (multiset form):
$\{\Rightarrow A\} \vdash_{\mathbf{iK_d^+}} \Gamma \Rightarrow \Delta$ if and only if there exists
a multiset $\Xi$ of modal variants of $A$ such that $\mathbf{iK_d} \vdash \Gamma, \Xi \Rightarrow
\Delta$. -/
theorem ikdPlusProvesFrom_singleton_iff_multiset (Γ : Multiset (Formula V))
    (Δ : Option (Formula V)) (A : Formula V) :
    IKdPlusProvesFrom {⟨0, some A⟩} ⟨Γ, Δ⟩ ↔
      ∃ Ξ : Multiset (Formula V), (∀ B ∈ Ξ, B ∈ A.variants) ∧ IKdProves ⟨Γ + Ξ, Δ⟩ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [ikdPlusProvesFrom_def] at h
    rcases h with ⟨d⟩
    exact ikdPlusTree_deduction_aux d
  · rintro ⟨Ξ, hΞ, hProv⟩
    induction Ξ using Multiset.induction_on generalizing Γ with
    | empty =>
      rw [add_zero] at hProv
      have hPlus : IKdPlusProves ⟨Γ, Δ⟩ := hProv.toPlus
      rw [ikdPlusProves_def] at hPlus
      exact hPlus.mono (Set.empty_subset _)
    | cons B Ξ' ih =>
      have hEq : Γ + (B ::ₘ Ξ') = (Γ + {B}) + Ξ' := by
        rw [← Multiset.singleton_add]; ac_rfl
      have hIH := ih (Γ + {B}) (fun X hX ↦ hΞ X (Multiset.mem_cons_of_mem hX)) (hEq ▸ hProv)
      have hB : A.IsVariant B :=
        Formula.mem_variants_iff.mp (hΞ B (Multiset.mem_cons_self B Ξ'))
      have hVar : IKdPlusProvesFrom {⟨0, some A⟩} ⟨0, some B⟩ :=
        (ikdProvesFrom_singleton_of_isVariant hB).toPlus
      rw [ikdPlusProvesFrom_def] at hVar hIH
      rcases hVar with ⟨d₁⟩
      rcases hIH with ⟨d₂⟩
      have hCut : IKdPlusProvesFrom {⟨0, some A⟩} ⟨Γ + 0, Δ⟩ := by
        rw [ikdPlusProvesFrom_def]
        exact ⟨.cut d₁ d₂⟩
      rwa [add_zero] at hCut

private theorem ikdProves_toFinset [DecidableEq (Formula V)] {Γ : Multiset (Formula V)}
    {Δ : Option (Formula V)} (Ξ : Multiset (Formula V)) (hProv : IKdProves ⟨Γ + Ξ, Δ⟩) :
    IKdProves ⟨Γ + Ξ.toFinset.val, Δ⟩ := by
  induction Ξ using Multiset.induction_on generalizing Γ with
  | empty => simpa using hProv
  | cons B Ξ' ih =>
    have hEq : Γ + (B ::ₘ Ξ') = (Γ + {B}) + Ξ' := by
      rw [← Multiset.singleton_add]; ac_rfl
    have hIH := ih (hEq ▸ hProv)
    rw [Multiset.toFinset_cons]
    by_cases hB : B ∈ Ξ'.toFinset
    · rw [Finset.insert_eq_of_mem hB]
      have hMem : B ∈ Ξ'.toFinset.val := Finset.mem_val.mpr hB
      have hSplit : Ξ'.toFinset.val = {B} + Ξ'.toFinset.val.erase B :=
        (Multiset.cons_erase hMem).symm.trans (Multiset.singleton_add B _).symm
      have hDup : IKdProves ⟨(Γ + Ξ'.toFinset.val.erase B) + {B} + {B}, Δ⟩ :=
        hIH.castAnt (by
          calc
            (Γ + {B}) + Ξ'.toFinset.val = (Γ + {B}) + ({B} + Ξ'.toFinset.val.erase B) := by
              rw [← hSplit]
            _ = (Γ + Ξ'.toFinset.val.erase B) + {B} + {B} := by ac_rfl)
      exact (ikdProves_contract hDup).castAnt (by
        calc
          (Γ + Ξ'.toFinset.val.erase B) + {B} = Γ + ({B} + Ξ'.toFinset.val.erase B) := by ac_rfl
          _ = Γ + Ξ'.toFinset.val := by rw [← hSplit])
    · rw [Finset.insert_val_of_notMem hB]
      exact hIH.castAnt (by rw [← Multiset.singleton_add]; ac_rfl)

/-- Modified deduction theorem for $\mathbf{iK_d^+}$ (finite-set form):
$\{\Rightarrow A\} \vdash_{\mathbf{iK_d^+}} \Gamma \Rightarrow \Delta$ if and only if there exists
a finite set $\Xi$ of modal variants of $A$ such that
$\mathbf{iK_d} \vdash \Gamma, \Xi \Rightarrow \Delta$. -/
theorem ikdPlusProvesFrom_singleton_iff (Γ : Multiset (Formula V)) (Δ : Option (Formula V))
    (A : Formula V) :
    IKdPlusProvesFrom {⟨0, some A⟩} ⟨Γ, Δ⟩ ↔
      ∃ Ξ : Finset (Formula V), (↑Ξ : Set (Formula V)) ⊆ A.variants ∧ IKdProves ⟨Γ + Ξ.val, Δ⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨Ξ, hΞ, hProv⟩ ↦
    (ikdPlusProvesFrom_singleton_iff_multiset Γ Δ A).mpr
      ⟨Ξ.val, fun B hB ↦ hΞ (Finset.mem_coe.mpr (Finset.mem_val.mp hB)), hProv⟩⟩
  classical
  rcases (ikdPlusProvesFrom_singleton_iff_multiset Γ Δ A).mp h with ⟨Ξ, hΞ, hProv⟩
  refine ⟨Ξ.toFinset, fun B hB ↦ ?_, ikdProves_toFinset Ξ hProv⟩
  exact hΞ B (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hB))

/-! ### Modified Deduction Theorem for $\mathbf{iK_{d*}^+}$ -/

private def IKdPlusTree.castSeq {assumptions : Set (Sequent V)} {S₁ S₂ : Sequent V}
    (h : S₁ = S₂) (d : IKdPlusTree assumptions S₁) : IKdPlusTree assumptions S₂ :=
  h ▸ d

private theorem ikdStarPlusTree_toIKdPlus {A : FormulaStar V} {S : SequentStar V}
    (d : IKdStarPlusTree {⟨0, some A⟩} S) :
    IKdPlusProvesFrom {⟨0, some A.toFormula⟩} S.toSequent := by
  rw [ikdPlusProvesFrom_def]
  induction d with
  | byAssumption hS =>
    rcases Set.eq_of_mem_singleton hS with rfl
    exact ⟨(IKdPlusTree.byAssumption (Set.mem_singleton _)).castSeq (by simp)⟩
  | idAtom p => exact ⟨(IKdPlusTree.idAtom p).castSeq (by simp)⟩
  | botL => exact ⟨IKdPlusTree.botL.castSeq (by simp)⟩
  | topR => exact ⟨IKdPlusTree.topR.castSeq (by simp)⟩
  | weakL Θ _ ih =>
    rcases ih with ⟨d₀⟩
    exact ⟨(IKdPlusTree.weakL (Θ.map FormulaStar.toFormula) d₀).castSeq (by simp)⟩
  | weakR B _ ih =>
    rcases ih with ⟨d₀⟩
    exact ⟨IKdPlusTree.weakR B.toFormula d₀⟩
  | @cut _ Θ Δ₀ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    exact ⟨(IKdPlusTree.cut (Θ := Θ.map FormulaStar.toFormula)
      (Δ := Δ₀.map FormulaStar.toFormula) d₁ (d₂.castSeq (by simp))).castSeq (by simp)⟩
  | @andL Γ₀ Δ₀ n B C _ ih =>
    rcases ih with ⟨d₀⟩
    exact ⟨(IKdPlusTree.andL (Γ := Γ₀.map FormulaStar.toFormula)
      (Δ := Δ₀.map FormulaStar.toFormula) n B.toFormula C.toFormula
      (d₀.castSeq (by simp))).castSeq (by simp)⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    exact ⟨IKdPlusTree.andR d₁ d₂⟩
  | @orL Γ₀ Δ₀ n B C _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    exact ⟨(IKdPlusTree.orL (Γ := Γ₀.map FormulaStar.toFormula)
      (Δ := Δ₀.map FormulaStar.toFormula) n B.toFormula C.toFormula
      (d₁.castSeq (by simp)) (d₂.castSeq (by simp))).castSeq (by simp)⟩
  | orR1 B C _ ih =>
    rcases ih with ⟨d₀⟩
    exact ⟨IKdPlusTree.orR1 B.toFormula C.toFormula d₀⟩
  | orR2 B C _ ih =>
    rcases ih with ⟨d₀⟩
    exact ⟨IKdPlusTree.orR2 B.toFormula C.toFormula d₀⟩
  | @impL Γ₀ Δ₀ n B C _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩
    rcases ih₂ with ⟨d₂⟩
    exact ⟨(IKdPlusTree.impL (Γ := Γ₀.map FormulaStar.toFormula)
      (Δ := Δ₀.map FormulaStar.toFormula) n B.toFormula C.toFormula
      (d₁.castSeq (by simp)) (d₂.castSeq (by simp))).castSeq (by simp)⟩
  | @impR Γ₀ _ _ _ ih =>
    rcases ih with ⟨d₀⟩
    exact ⟨IKdPlusTree.impR (Γ := Γ₀.map FormulaStar.toFormula) (d₀.castSeq (by simp))⟩
  | @ruleN _ Δ₀ _ ih =>
    rcases ih with ⟨d₀⟩
    exact ⟨(IKdPlusTree.ruleN d₀).castSeq (by cases Δ₀ <;> simp)⟩

private theorem exists_star_isVariant_of_toFormula {A : FormulaStar V} {B' : Formula V}
    (h : A.toFormula.IsVariant B') :
    ∃ B : FormulaStar V, A.IsVariant B ∧ B.toFormula = B' := by
  generalize hA : A.toFormula = A' at h
  induction h with
  | refl => exact ⟨A, .refl, hA⟩
  | nabla _ ih =>
    rcases ih with ⟨B₀, hB₀, rfl⟩
    exact ⟨.nabla B₀, .nabla hB₀, rfl⟩
  | box _ ih =>
    rcases ih with ⟨B₀, hB₀, rfl⟩
    exact ⟨B₀.box, .box hB₀, rfl⟩

private theorem exists_star_variants_multiset {A : FormulaStar V} {Ξ' : Multiset (Formula V)}
    (hΞ' : ∀ B' ∈ Ξ', B' ∈ A.toFormula.variants) :
    ∃ Ξ : Multiset (FormulaStar V),
      (∀ B ∈ Ξ, B ∈ A.variants) ∧ Ξ.map FormulaStar.toFormula = Ξ' := by
  induction Ξ' using Multiset.induction_on with
  | empty => exact ⟨0, by simp, rfl⟩
  | cons B' Ξ₀ ih =>
    rcases exists_star_isVariant_of_toFormula
      (Formula.mem_variants_iff.mp (hΞ' B' (Multiset.mem_cons_self B' Ξ₀))) with ⟨B, hB, rfl⟩
    rcases ih (fun X hX ↦ hΞ' X (Multiset.mem_cons_of_mem hX)) with ⟨Ξ₁, hΞ₁, rfl⟩
    refine ⟨B ::ₘ Ξ₁, fun X hX ↦ ?_, by simp⟩
    rcases Multiset.mem_cons.mp hX with rfl | hX₁
    · exact FormulaStar.mem_variants_iff.mpr hB
    · exact hΞ₁ X hX₁

/-- Modified deduction theorem for $\mathbf{iK_{d*}^+}$ (multiset form):
$\{\Rightarrow A\} \vdash_{\mathbf{iK_{d*}^+}} \Gamma \Rightarrow \Delta$ if and only if there
exists a multiset $\Xi$ of modal variants of $A$ such that
$\mathbf{iK_{d*}} \vdash \Gamma, \Xi \Rightarrow \Delta$. -/
theorem ikdStarPlusProvesFrom_singleton_iff_multiset (Γ : Multiset (FormulaStar V))
    (Δ : Option (FormulaStar V)) (A : FormulaStar V) :
    IKdStarPlusProvesFrom {⟨0, some A⟩} ⟨Γ, Δ⟩ ↔
      ∃ Ξ : Multiset (FormulaStar V), (∀ B ∈ Ξ, B ∈ A.variants) ∧ IKdStarProves ⟨Γ + Ξ, Δ⟩ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [ikdStarPlusProvesFrom_def] at h
    rcases h with ⟨d⟩
    have hPlus := ikdStarPlusTree_toIKdPlus d
    rcases (ikdPlusProvesFrom_singleton_iff_multiset
      (Γ.map FormulaStar.toFormula) (Δ.map FormulaStar.toFormula) A.toFormula).mp hPlus with
      ⟨Ξ', hΞ', hProv'⟩
    rcases exists_star_variants_multiset hΞ' with ⟨Ξ, hΞ, rfl⟩
    refine ⟨Ξ, hΞ, ikdStarProves_iff_ikdProves.mpr ?_⟩
    simpa using hProv'
  · rintro ⟨Ξ, hΞ, hProv⟩
    induction Ξ using Multiset.induction_on generalizing Γ with
    | empty =>
      rw [add_zero] at hProv
      have hPlus : IKdStarPlusProves ⟨Γ, Δ⟩ := hProv.toPlus
      rw [ikdStarPlusProves_def] at hPlus
      exact hPlus.mono (Set.empty_subset _)
    | cons B Ξ' ih =>
      have hEq : Γ + (B ::ₘ Ξ') = (Γ + {B}) + Ξ' := by
        rw [← Multiset.singleton_add]; ac_rfl
      have hIH := ih (Γ + {B}) (fun X hX ↦ hΞ X (Multiset.mem_cons_of_mem hX)) (hEq ▸ hProv)
      have hB : A.IsVariant B :=
        FormulaStar.mem_variants_iff.mp (hΞ B (Multiset.mem_cons_self B Ξ'))
      have hVar : IKdStarPlusProvesFrom {⟨0, some A⟩} ⟨0, some B⟩ :=
        (ikdStarProvesFrom_singleton_of_isVariant hB).toPlus
      rw [ikdStarPlusProvesFrom_def] at hVar hIH
      rcases hVar with ⟨d₁⟩
      rcases hIH with ⟨d₂⟩
      have hCut : IKdStarPlusProvesFrom {⟨0, some A⟩} ⟨Γ + 0, Δ⟩ := by
        rw [ikdStarPlusProvesFrom_def]
        exact ⟨.cut d₁ d₂⟩
      rwa [add_zero] at hCut

private theorem ikdStarProves_toFinset [DecidableEq (FormulaStar V)]
    {Γ : Multiset (FormulaStar V)} {Δ : Option (FormulaStar V)}
    (Ξ : Multiset (FormulaStar V)) (hProv : IKdStarProves ⟨Γ + Ξ, Δ⟩) :
    IKdStarProves ⟨Γ + Ξ.toFinset.val, Δ⟩ := by
  induction Ξ using Multiset.induction_on generalizing Γ with
  | empty => simpa using hProv
  | cons B Ξ' ih =>
    have hEq : Γ + (B ::ₘ Ξ') = (Γ + {B}) + Ξ' := by
      rw [← Multiset.singleton_add]; ac_rfl
    have hIH := ih (hEq ▸ hProv)
    rw [Multiset.toFinset_cons]
    by_cases hB : B ∈ Ξ'.toFinset
    · rw [Finset.insert_eq_of_mem hB]
      have hMem : B ∈ Ξ'.toFinset.val := Finset.mem_val.mpr hB
      have hSplit : Ξ'.toFinset.val = {B} + Ξ'.toFinset.val.erase B :=
        (Multiset.cons_erase hMem).symm.trans (Multiset.singleton_add B _).symm
      have hEq₁ : (Γ + {B}) + Ξ'.toFinset.val =
          (Γ + Ξ'.toFinset.val.erase B) + {B} + {B} := by
        calc
          (Γ + {B}) + Ξ'.toFinset.val = (Γ + {B}) + ({B} + Ξ'.toFinset.val.erase B) := by
            rw [← hSplit]
          _ = (Γ + Ξ'.toFinset.val.erase B) + {B} + {B} := by ac_rfl
      have hEq₂ : (Γ + Ξ'.toFinset.val.erase B) + {B} = Γ + Ξ'.toFinset.val := by
        calc
          (Γ + Ξ'.toFinset.val.erase B) + {B} = Γ + ({B} + Ξ'.toFinset.val.erase B) := by ac_rfl
          _ = Γ + Ξ'.toFinset.val := by rw [← hSplit]
      exact hEq₂ ▸ ikdStarProves_contract (hEq₁ ▸ hIH)
    · rw [Finset.insert_val_of_notMem hB]
      have hEq₃ : (Γ + {B}) + Ξ'.toFinset.val = Γ + (B ::ₘ Ξ'.toFinset.val) := by
        rw [← Multiset.singleton_add]; ac_rfl
      exact hEq₃ ▸ hIH

/-- Modified deduction theorem for $\mathbf{iK_{d*}^+}$ (finite-set form):
$\{\Rightarrow A\} \vdash_{\mathbf{iK_{d*}^+}} \Gamma \Rightarrow \Delta$ if and only if there
exists a finite set $\Xi$ of modal variants of $A$ such that
$\mathbf{iK_{d*}} \vdash \Gamma, \Xi \Rightarrow \Delta$. -/
theorem ikdStarPlusProvesFrom_singleton_iff (Γ : Multiset (FormulaStar V))
    (Δ : Option (FormulaStar V)) (A : FormulaStar V) :
    IKdStarPlusProvesFrom {⟨0, some A⟩} ⟨Γ, Δ⟩ ↔
      ∃ Ξ : Finset (FormulaStar V),
        (↑Ξ : Set (FormulaStar V)) ⊆ A.variants ∧ IKdStarProves ⟨Γ + Ξ.val, Δ⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨Ξ, hΞ, hProv⟩ ↦
    (ikdStarPlusProvesFrom_singleton_iff_multiset Γ Δ A).mpr
      ⟨Ξ.val, fun B hB ↦ hΞ (Finset.mem_coe.mpr (Finset.mem_val.mp hB)), hProv⟩⟩
  classical
  rcases (ikdStarPlusProvesFrom_singleton_iff_multiset Γ Δ A).mp h with ⟨Ξ, hΞ, hProv⟩
  refine ⟨Ξ.toFinset, fun B hB ↦ ?_, ikdStarProves_toFinset Ξ hProv⟩
  exact hΞ B (Multiset.mem_toFinset.mp (Finset.mem_coe.mp hB))

end DeductionTheorem

end Papers.arxiv_2502_09456

end
