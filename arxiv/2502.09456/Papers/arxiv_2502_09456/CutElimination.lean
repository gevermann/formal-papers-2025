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

public import Papers.arxiv_2502_09456.InversionContraction

/-!
# Generalized Cut Admissibility and Equivalence with $\mathbf{STL(N, H)}$

This module formalizes Section 4 (Theorem 11 on generalized cut admissibility and Theorem 6 on
admissibility of cut in $\mathbf{iK_d}$ and $\mathbf{iK_{d*}}$) and Section 3.2 (Lemma 7 on
$\nabla^n$-distribution, Theorem 8 on equivalence of $\mathbf{STL(N, H)}$ with $\mathbf{iK_d}$ and
$\mathbf{STL(N)}$ with $\mathbf{iK_{d*}}$, and Corollary 9 characterizing the logics
$\mathsf{iK_d}$ and $\mathsf{iK_{d*}}$ together with conservativity) of Amirhossein Akbar Tabatabai,
Majid Alizadeh, and Alireza Mahmoudian, *"A Cut-free Sequent Calculus for Basic Intuitionistic
Dynamic Topological Logic"*, arXiv:2502.09456v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_09456.ikdProves_genCut`: Theorem 11, generalized cut admissibility in
  $\mathbf{iK_d}$ (Section 4).
- `Papers.arxiv_2502_09456.ikdProves_cut`, `ikdStarProves_cut`,
  `ikdPlusProves_iff_ikdProves`, and `ikdStarPlusProves_iff_ikdStarProves`: Theorem 6.
- `Papers.arxiv_2502_09456.stlnhProves_nablaIter_or`, `stlnhProves_nablaIter_and`,
  `stlnhProves_nablaIter_imp`, `stlnhProves_nablaIter_himp`, `stlnProves_nablaIter_or`,
  `stlnProves_nablaIter_and`, and `stlnProves_nablaIter_imp`: Lemma 7.
- `Papers.arxiv_2502_09456.stlnhProves_iff_ikdProves` and `stlnProves_iff_ikdStarProves`:
  Theorem 8.
- `Papers.arxiv_2502_09456.ikdLogic_eq_logicOf_ikdProves`,
  `ikdStarLogic_eq_setOf_ikdStarProves`, and `mem_ikdStarLogic_iff_toFormula_mem_ikdLogic`:
  Corollary 9.

## Source correspondence

- `main.tex`, Section 4, Theorem 11 (lines 959–1374) and Section
  3.1, Theorem 6 (`\label{thm:cut-adm}`, lines 643–648): `ikdProves_genCut`, `ikdProves_cut`,
  `ikdStarProves_cut`, `ikdPlusProves_iff_ikdProves`, `ikdStarPlusProves_iff_ikdStarProves`.
- `main.tex`, Section 3.2, Lemma 7,
  Theorem 8, and Corollary 9 (`\label{LogicAndCalculi}`, lines
  656–860): `stlnhProves_nablaIter_or`..`stlnProves_nablaIter_imp`, `stlnhProves_iff_ikdProves`,
  `stlnProves_iff_ikdStarProves`, `ikdLogic_eq_logicOf_ikdProves`,
  `ikdStarLogic_eq_setOf_ikdStarProves`, `mem_ikdStarLogic_iff_toFormula_mem_ikdLogic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u

/-! ### Sequent-Level Rule Constructors for `IKdProves` -/

section IKdProvesRules
variable {V : Type u}

/-- Transport `IKdProves` along an equality of antecedent multisets. -/
theorem IKdProves.castAnt {Γ₁ Γ₂ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (hEq : Γ₁ = Γ₂) (h : IKdProves ⟨Γ₁, Δ⟩) : IKdProves ⟨Γ₂, Δ⟩ :=
  hEq ▸ h

/-- Atomic identity axiom $(Id^p)$ at the `IKdProves` level. -/
theorem IKdProves.idAtom (p : V) : IKdProves (⟨{.atom p}, some (.atom p)⟩ : Sequent V) := by
  rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨.idAtom p⟩

/-- Left $\bot$-axiom $(L\bot)$ at the `IKdProves` level. -/
theorem IKdProves.botL : IKdProves (⟨{.bot}, none⟩ : Sequent V) := by
  rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨.botL⟩

/-- Right $\top$-axiom $(R\top)$ at the `IKdProves` level. -/
theorem IKdProves.topR : IKdProves (⟨0, some .top⟩ : Sequent V) := by
  rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨.topR⟩

/-- Left weakening $(LW)$ at the `IKdProves` level. -/
theorem IKdProves.weakL {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (Θ : Multiset (Formula V)) (h : IKdProves ⟨Γ, Δ⟩) : IKdProves ⟨Γ + Θ, Δ⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢; rcases h with ⟨d⟩; exact ⟨.weakL Θ d⟩

/-- Right weakening $(Rw)$ at the `IKdProves` level. -/
theorem IKdProves.weakR {Γ : Multiset (Formula V)} (A : Formula V) (h : IKdProves ⟨Γ, none⟩) :
    IKdProves ⟨Γ, some A⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢; rcases h with ⟨d⟩; exact ⟨.weakR A d⟩

/-- Weakening an empty succedent to an arbitrary `Option (Formula V)`. -/
theorem IKdProves.weakROpt {Γ : Multiset (Formula V)} (Δ : Option (Formula V))
    (h : IKdProves ⟨Γ, none⟩) : IKdProves ⟨Γ, Δ⟩ := by
  cases Δ with
  | none => exact h
  | some A => exact h.weakR A

/-- Rule $(L\wedge^n)$ at the `IKdProves` level. -/
theorem IKdProves.andL {Γ : Multiset (Formula V)} {Δ : Option (Formula V)} (n : ℕ)
    (A B : Formula V) (h : IKdProves ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩) :
    IKdProves ⟨Γ + {(A.and B).nablaIter n}, Δ⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢; rcases h with ⟨d⟩; exact ⟨.andL n A B d⟩

/-- Rule $(R\wedge)$ at the `IKdProves` level. -/
theorem IKdProves.andR {Γ : Multiset (Formula V)} {A B : Formula V}
    (h₁ : IKdProves ⟨Γ, some A⟩) (h₂ : IKdProves ⟨Γ, some B⟩) :
    IKdProves ⟨Γ, some (A.and B)⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩; exact ⟨.andR d₁ d₂⟩

/-- Rule $(L\vee^n)$ at the `IKdProves` level. -/
theorem IKdProves.orL {Γ : Multiset (Formula V)} {Δ : Option (Formula V)} (n : ℕ)
    (A B : Formula V) (h₁ : IKdProves ⟨Γ + {A.nablaIter n}, Δ⟩)
    (h₂ : IKdProves ⟨Γ + {B.nablaIter n}, Δ⟩) :
    IKdProves ⟨Γ + {(A.or B).nablaIter n}, Δ⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩; exact ⟨.orL n A B d₁ d₂⟩

/-- Rule $(R\vee_1)$ at the `IKdProves` level. -/
theorem IKdProves.orR1 {Γ : Multiset (Formula V)} (A B : Formula V) (h : IKdProves ⟨Γ, some A⟩) :
    IKdProves ⟨Γ, some (A.or B)⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢; rcases h with ⟨d⟩; exact ⟨.orR1 A B d⟩

/-- Rule $(R\vee_2)$ at the `IKdProves` level. -/
theorem IKdProves.orR2 {Γ : Multiset (Formula V)} (A B : Formula V) (h : IKdProves ⟨Γ, some B⟩) :
    IKdProves ⟨Γ, some (A.or B)⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢; rcases h with ⟨d⟩; exact ⟨.orR2 A B d⟩

/-- Rule $(L\to^n)$ at the `IKdProves` level. -/
theorem IKdProves.impL {Γ : Multiset (Formula V)} {Δ : Option (Formula V)} (n : ℕ)
    (A B : Formula V)
    (h₁ : IKdProves ⟨Γ + {(A.imp B).nablaIter (n + 1)}, some (A.nablaIter n)⟩)
    (h₂ : IKdProves ⟨Γ + {(A.imp B).nablaIter (n + 1)} + {B.nablaIter n}, Δ⟩) :
    IKdProves ⟨Γ + {(A.imp B).nablaIter (n + 1)}, Δ⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩; exact ⟨.impL n A B d₁ d₂⟩

/-- Rule $(R\to)$ at the `IKdProves` level. -/
theorem IKdProves.impR {Γ : Multiset (Formula V)} {A B : Formula V}
    (h : IKdProves ⟨nablaMultiset 1 Γ + {A}, some B⟩) :
    IKdProves ⟨Γ, some (A.imp B)⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢; rcases h with ⟨d⟩; exact ⟨.impR d⟩

/-- Rule $(L\supset^n)$ at the `IKdProves` level. -/
theorem IKdProves.himpL {Γ : Multiset (Formula V)} {Δ : Option (Formula V)} (n : ℕ)
    (A B : Formula V)
    (h₁ : IKdProves ⟨Γ + {(A.himp B).nablaIter n}, some (A.nablaIter n)⟩)
    (h₂ : IKdProves ⟨Γ + {B.nablaIter n}, Δ⟩) :
    IKdProves ⟨Γ + {(A.himp B).nablaIter n}, Δ⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩; exact ⟨.himpL n A B d₁ d₂⟩

/-- Rule $(R\supset)$ at the `IKdProves` level. -/
theorem IKdProves.himpR {Γ : Multiset (Formula V)} {A B : Formula V}
    (h : IKdProves ⟨Γ + {A}, some B⟩) : IKdProves ⟨Γ, some (A.himp B)⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢; rcases h with ⟨d⟩; exact ⟨.himpR d⟩

/-- Rule $(N)$ at the `IKdProves` level. -/
theorem IKdProves.ruleN {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (h : IKdProves ⟨Γ, Δ⟩) : IKdProves ⟨nablaMultiset 1 Γ, Δ.map Formula.nabla⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h ⊢; rcases h with ⟨d⟩; exact ⟨.ruleN d⟩

end IKdProvesRules

/-! ### Section 4 (`sec: CutAddmissible`): Generalized Cut Admissibility in $\mathbf{iK_d}$ -/

section CutAdmissibility
variable {V : Type u}

/-- Commutation of a right-principal cut formula $A$ across the last rule of $\mathcal{D}_2$,
delegating matching principal pairs to `hAndPrin`, `hOrPrin`, `hImpPrin`, and `hHimpPrin`. -/
private theorem ikdTree_commute_d2 {A : Formula V} {Θ : Multiset (Formula V)}
    (hNotNabla : ¬ A.IsNabla) (hNotAtom : ∀ p, A ≠ .atom p) (hNotBot : A ≠ .bot)
    {n : ℕ} {Φ : Multiset (Formula V)} {Λ : Option (Formula V)}
    {S₂ : Sequent V} (d₂ : IKdTree ∅ S₂) (hS₂ : S₂ = ⟨Φ + {A.nablaIter n}, Λ⟩)
    (ihD₂ : ∀ {n' : ℕ} {Φ' : Multiset (Formula V)} {Λ' : Option (Formula V)}
      (d₂' : IKdTree ∅ ⟨Φ' + {A.nablaIter n'}, Λ'⟩),
      d₂'.height < d₂.height → IKdProves ⟨Φ' + nablaMultiset n' Θ, Λ'⟩)
    (hAndPrin : ∀ {m : ℕ} {B C : Formula V}
      (d₂' : IKdTree ∅ ⟨Φ + {B.nablaIter m} + {C.nablaIter m}, Λ⟩),
      m = n → A = .and B C → d₂'.height < d₂.height → IKdProves ⟨Φ + nablaMultiset n Θ, Λ⟩)
    (hOrPrin : ∀ {m : ℕ} {B C : Formula V}
      (d₂' : IKdTree ∅ ⟨Φ + {B.nablaIter m}, Λ⟩)
      (d₂'' : IKdTree ∅ ⟨Φ + {C.nablaIter m}, Λ⟩),
      m = n → A = .or B C → d₂'.height < d₂.height → d₂''.height < d₂.height →
      IKdProves ⟨Φ + nablaMultiset n Θ, Λ⟩)
    (hImpPrin : ∀ {m : ℕ} {B C : Formula V}
      (d₂' : IKdTree ∅ ⟨Φ + {(B.imp C).nablaIter (m + 1)}, some (B.nablaIter m)⟩)
      (d₂'' : IKdTree ∅ ⟨Φ + {(B.imp C).nablaIter (m + 1)} + {C.nablaIter m}, Λ⟩),
      m + 1 = n → A = .imp B C → d₂'.height < d₂.height → d₂''.height < d₂.height →
      IKdProves ⟨Φ + nablaMultiset n Θ, Λ⟩)
    (hHimpPrin : ∀ {m : ℕ} {B C : Formula V}
      (d₂' : IKdTree ∅ ⟨Φ + {(B.himp C).nablaIter m}, some (B.nablaIter m)⟩)
      (d₂'' : IKdTree ∅ ⟨Φ + {C.nablaIter m}, Λ⟩),
      m = n → A = .himp B C → d₂'.height < d₂.height → d₂''.height < d₂.height →
      IKdProves ⟨Φ + nablaMultiset n Θ, Λ⟩) :
    IKdProves ⟨Φ + nablaMultiset n Θ, Λ⟩ := by
  cases d₂ with
  | byAssumption hM => cases hM
  | idAtom p =>
    simp only [Sequent.mk.injEq] at hS₂
    have hmem : A.nablaIter n ∈ ({Formula.atom p} : Multiset (Formula V)) :=
      hS₂.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    rw [Multiset.mem_singleton] at hmem
    cases n with
    | zero => exact False.elim (hNotAtom p hmem)
    | succ _ => simp [Formula.nablaIter_succ] at hmem
  | botL =>
    simp only [Sequent.mk.injEq] at hS₂
    have hmem : A.nablaIter n ∈ ({Formula.bot} : Multiset (Formula V)) :=
      hS₂.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    rw [Multiset.mem_singleton] at hmem
    cases n with
    | zero => exact False.elim (hNotBot hmem)
    | succ _ => simp [Formula.nablaIter_succ] at hmem
  | topR =>
    have hc := congrArg (fun X ↦ X.antecedent.card) hS₂
    simp at hc
  | @weakL Φ₀ Λ₀ Θ₂ d₂' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨hAnt, hΛ⟩; subst Λ₀
    rcases multiset_add_singleton_eq_add.mp hAnt.symm with ⟨Φ₁, rfl, rfl⟩ | ⟨Θ₂', rfl, rfl⟩
    · have hSub := ihD₂ d₂' (by simp)
      exact (hSub.weakL Θ₂).castAnt (by ac_rfl)
    · have hBase : IKdProves ⟨Φ₀, Λ⟩ := by rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₂'⟩
      exact (hBase.weakL (Θ₂' + nablaMultiset n Θ)).castAnt (by ac_rfl)
  | weakR C d₂' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨rfl, rfl⟩
    exact (ihD₂ d₂' (by simp)).weakR C
  | @andL Φ₀ Λ₀ m B C d₂' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨hAnt, hΛ⟩; subst Λ₀
    rcases multiset_add_singleton_eq_add_singleton.mp hAnt with ⟨hEq, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
    · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simp) hNotNabla).mp hEq with
        ⟨hmn, hBC⟩
      exact hAndPrin d₂' hmn hBC.symm (by simp)
    · have hC : Sequent.mk (Ξ + {A.nablaIter n} + {B.nablaIter m} + {C.nablaIter m}) Λ =
          ⟨(Ξ + {B.nablaIter m} + {C.nablaIter m}) + {A.nablaIter n}, Λ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hSub := ihD₂ (d₂'.castSeq hC) (by simp)
      exact (IKdProves.andL (Γ := Ξ + nablaMultiset n Θ) m B C
        (hSub.castAnt (by ac_rfl))).castAnt (by ac_rfl)
  | andR d₂' d₂'' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨rfl, rfl⟩
    exact IKdProves.andR (ihD₂ d₂' (by simp; omega)) (ihD₂ d₂'' (by simp; omega))
  | @orL Φ₀ Λ₀ m B C d₂' d₂'' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨hAnt, hΛ⟩; subst Λ₀
    rcases multiset_add_singleton_eq_add_singleton.mp hAnt with ⟨hEq, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
    · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simp) hNotNabla).mp hEq with
        ⟨hmn, hBC⟩
      exact hOrPrin d₂' d₂'' hmn hBC.symm (by simp; omega) (by simp; omega)
    · have hC₁ : Sequent.mk (Ξ + {A.nablaIter n} + {B.nablaIter m}) Λ =
          ⟨(Ξ + {B.nablaIter m}) + {A.nablaIter n}, Λ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₂ : Sequent.mk (Ξ + {A.nablaIter n} + {C.nablaIter m}) Λ =
          ⟨(Ξ + {C.nablaIter m}) + {A.nablaIter n}, Λ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hSub₁ := ihD₂ (d₂'.castSeq hC₁) (by simp; omega)
      have hSub₂ := ihD₂ (d₂''.castSeq hC₂) (by simp; omega)
      exact (IKdProves.orL (Γ := Ξ + nablaMultiset n Θ) m B C
        (hSub₁.castAnt (by ac_rfl)) (hSub₂.castAnt (by ac_rfl))).castAnt (by ac_rfl)
  | orR1 B C d₂' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨rfl, rfl⟩
    exact (ihD₂ d₂' (by simp)).orR1 B C
  | orR2 B C d₂' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨rfl, rfl⟩
    exact (ihD₂ d₂' (by simp)).orR2 B C
  | @impL Φ₀ Λ₀ m B C d₂' d₂'' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨hAnt, hΛ⟩; subst Λ₀
    rcases multiset_add_singleton_eq_add_singleton.mp hAnt with ⟨hEq, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
    · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simp) hNotNabla).mp hEq with
        ⟨hmn, hBC⟩
      exact hImpPrin d₂' d₂'' hmn hBC.symm (by simp; omega) (by simp; omega)
    · have hC₁ : Sequent.mk (Ξ + {A.nablaIter n} + {(B.imp C).nablaIter (m + 1)})
          (some (B.nablaIter m)) =
          ⟨(Ξ + {(B.imp C).nablaIter (m + 1)}) + {A.nablaIter n}, some (B.nablaIter m)⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₂ : Sequent.mk
          (Ξ + {A.nablaIter n} + {(B.imp C).nablaIter (m + 1)} + {C.nablaIter m}) Λ =
          ⟨(Ξ + {(B.imp C).nablaIter (m + 1)} + {C.nablaIter m}) + {A.nablaIter n}, Λ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hSub₁ := ihD₂ (d₂'.castSeq hC₁) (by simp; omega)
      have hSub₂ := ihD₂ (d₂''.castSeq hC₂) (by simp; omega)
      exact (IKdProves.impL (Γ := Ξ + nablaMultiset n Θ) m B C
        (hSub₁.castAnt (by ac_rfl)) (hSub₂.castAnt (by ac_rfl))).castAnt (by ac_rfl)
  | @impR Φ₀ B C d₂' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨rfl, rfl⟩
    have hC : Sequent.mk (nablaMultiset 1 (Φ + {A.nablaIter n}) + {B}) (some C) =
        ⟨(nablaMultiset 1 Φ + {B}) + {A.nablaIter (n + 1)}, some C⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩
      rw [nablaMultiset_add_multiset, nablaMultiset_singleton, Formula.nablaIter_one,
        ← Formula.nablaIter_succ]
      ac_rfl
    have hSub := ihD₂ (d₂'.castSeq hC) (by simp)
    refine IKdProves.impR (hSub.castAnt ?_)
    rw [Nat.add_comm n 1, nablaMultiset_add 1 n Θ, nablaMultiset_add_multiset]
    ac_rfl
  | @himpL Φ₀ Λ₀ m B C d₂' d₂'' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨hAnt, hΛ⟩; subst Λ₀
    rcases multiset_add_singleton_eq_add_singleton.mp hAnt with ⟨hEq, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
    · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simp) hNotNabla).mp hEq with
        ⟨hmn, hBC⟩
      exact hHimpPrin d₂' d₂'' hmn hBC.symm (by simp; omega) (by simp; omega)
    · have hC₁ : Sequent.mk (Ξ + {A.nablaIter n} + {(B.himp C).nablaIter m})
          (some (B.nablaIter m)) =
          ⟨(Ξ + {(B.himp C).nablaIter m}) + {A.nablaIter n}, some (B.nablaIter m)⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₂ : Sequent.mk (Ξ + {A.nablaIter n} + {C.nablaIter m}) Λ =
          ⟨(Ξ + {C.nablaIter m}) + {A.nablaIter n}, Λ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hSub₁ := ihD₂ (d₂'.castSeq hC₁) (by simp; omega)
      have hSub₂ := ihD₂ (d₂''.castSeq hC₂) (by simp; omega)
      exact (IKdProves.himpL (Γ := Ξ + nablaMultiset n Θ) m B C
        (hSub₁.castAnt (by ac_rfl)) (hSub₂.castAnt (by ac_rfl))).castAnt (by ac_rfl)
  | @himpR Φ₀ B C d₂' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨rfl, rfl⟩
    have hC : Sequent.mk (Φ + {A.nablaIter n} + {B}) (some C) =
        ⟨(Φ + {B}) + {A.nablaIter n}, some C⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    have hSub := ihD₂ (d₂'.castSeq hC) (by simp)
    exact IKdProves.himpR (hSub.castAnt (by ac_rfl))
  | @ruleN Φ₀ Λ₀ d₂' =>
    simp only [Sequent.mk.injEq] at hS₂
    rcases hS₂ with ⟨hAnt, rfl⟩
    rcases multiset_add_singleton_eq_nablaMultiset_one.mp hAnt.symm with ⟨B₀, Θ', hAn, rfl, rfl⟩
    cases n with
    | zero =>
      rw [Formula.nablaIter_zero] at hAn
      exact False.elim (hNotNabla (hAn ▸ trivial))
    | succ k =>
      rw [Formula.nablaIter_succ, Formula.nabla.injEq] at hAn
      subst hAn
      have hSub := ihD₂ d₂' (by simp)
      refine (IKdProves.ruleN hSub).castAnt ?_
      rw [Nat.add_comm k 1, nablaMultiset_add 1 k Θ, nablaMultiset_add_multiset]

/-- Lexicographic $(r, h)$-induction establishing generalized cut admissibility in
$\mathbf{iK_d}$. -/
private theorem ikdTree_genCut_aux (r : ℕ) :
    ∀ {A : Formula V}, A.rank = r →
    ∀ (h : ℕ) {n : ℕ} {Θ Φ : Multiset (Formula V)} {Λ : Option (Formula V)}
      (d₁ : IKdTree ∅ ⟨Θ, some A⟩) (d₂ : IKdTree ∅ ⟨Φ + {A.nablaIter n}, Λ⟩),
      d₁.height + d₂.height ≤ h → IKdProves ⟨Φ + nablaMultiset n Θ, Λ⟩ := by
  induction r using Nat.strong_induction_on with
  | _ r rIH =>
    have rankCut : ∀ {A' : Formula V}, A'.rank < r →
        ∀ {n' : ℕ} {Θ' Φ' : Multiset (Formula V)} {Λ' : Option (Formula V)},
        IKdProves ⟨Θ', some A'⟩ → IKdProves ⟨Φ' + {A'.nablaIter n'}, Λ'⟩ →
        IKdProves ⟨Φ' + nablaMultiset n' Θ', Λ'⟩ := by
      intro A' hlt n' Θ' Φ' Λ' h₁ h₂
      rw [ikdProves_def, ikdProvesFrom_def] at h₁ h₂
      rcases h₁ with ⟨d₁'⟩; rcases h₂ with ⟨d₂'⟩
      exact rIH A'.rank hlt rfl (d₁'.height + d₂'.height) d₁' d₂' le_rfl
    intro A hr h
    induction h using Nat.strong_induction_on generalizing A with
    | _ h hIH =>
      intro n Θ Φ Λ d₁ d₂ hh
      suffices hStep : ∀ {S₁ : Sequent V} (d₁₀ : IKdTree ∅ S₁),
          d₁₀.height + d₂.height ≤ h → S₁ = ⟨Θ, some A⟩ →
          IKdProves ⟨Φ + nablaMultiset n Θ, Λ⟩ from hStep d₁ hh rfl
      intro S₁ d₁₀ hh₀ hS₁
      cases d₁₀ with
      | byAssumption hM => cases hM
      | idAtom p =>
        simp only [Sequent.mk.injEq, Option.some.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hA⟩; subst hΘ hA
        rw [nablaMultiset_singleton]
        rw [ikdProves_def, ikdProvesFrom_def]
        exact ⟨d₂⟩
      | botL => simp at hS₁
      | @weakL Θ₁ Δ₁ Θ₂ d₁' =>
        simp only [Sequent.mk.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hΔ⟩; subst hΘ; subst Δ₁
        have hlt : d₁'.height + d₂.height < h := by simp at hh₀; omega
        have hSub := hIH (d₁'.height + d₂.height) hlt hr d₁' d₂ le_rfl
        exact (hSub.weakL (nablaMultiset n Θ₂)).castAnt
          (by rw [nablaMultiset_add_multiset]; ac_rfl)
      | @weakR Γ₁ C d₁' =>
        simp only [Sequent.mk.injEq, Option.some.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, _⟩; subst Γ₁
        have hBase : IKdProves ⟨Θ, none⟩ := by rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁'⟩
        have hNab : IKdProves ⟨nablaMultiset n Θ, none⟩ := by
          simpa using IKdProves.nablaIter n hBase
        exact ((hNab.weakL Φ).castAnt (by ac_rfl)).weakROpt Λ
      | @andL Γ₁ Δ₁ m B C d₁' =>
        simp only [Sequent.mk.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hΔ⟩; subst hΘ; subst Δ₁
        have hlt : d₁'.height + d₂.height < h := by simp at hh₀; omega
        have hSub := hIH (d₁'.height + d₂.height) hlt hr d₁' d₂ le_rfl
        have hPrem : IKdProves
            ⟨(Φ + nablaMultiset n Γ₁) + {B.nablaIter (n + m)} + {C.nablaIter (n + m)}, Λ⟩ := by
          refine hSub.castAnt ?_
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
            ← Formula.nablaIter_add n m]
          ac_rfl
        refine (IKdProves.andL (n + m) B C hPrem).castAnt ?_
        simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
          ← Formula.nablaIter_add n m]
        ac_rfl
      | @orL Γ₁ Δ₁ m B C d₁' d₁'' =>
        simp only [Sequent.mk.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hΔ⟩; subst hΘ; subst Δ₁
        have hlt₁ : d₁'.height + d₂.height < h := by simp at hh₀; omega
        have hlt₂ : d₁''.height + d₂.height < h := by simp at hh₀; omega
        have hSub₁ := hIH (d₁'.height + d₂.height) hlt₁ hr d₁' d₂ le_rfl
        have hSub₂ := hIH (d₁''.height + d₂.height) hlt₂ hr d₁'' d₂ le_rfl
        have hP₁ : IKdProves ⟨(Φ + nablaMultiset n Γ₁) + {B.nablaIter (n + m)}, Λ⟩ := by
          refine hSub₁.castAnt ?_
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
            ← Formula.nablaIter_add n m]
          ac_rfl
        have hP₂ : IKdProves ⟨(Φ + nablaMultiset n Γ₁) + {C.nablaIter (n + m)}, Λ⟩ := by
          refine hSub₂.castAnt ?_
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
            ← Formula.nablaIter_add n m]
          ac_rfl
        refine (IKdProves.orL (n + m) B C hP₁ hP₂).castAnt ?_
        simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
          ← Formula.nablaIter_add n m]
        ac_rfl
      | @impL Γ₁ Δ₁ m B C d₁' d₁'' =>
        simp only [Sequent.mk.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hΔ⟩; subst hΘ; subst Δ₁
        have hlt₂ : d₁''.height + d₂.height < h := by simp at hh₀; omega
        have hBase₁ : IKdProves ⟨Γ₁ + {(B.imp C).nablaIter (m + 1)}, some (B.nablaIter m)⟩ := by
          rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁'⟩
        have hNab₁ : IKdProves ⟨nablaMultiset n (Γ₁ + {(B.imp C).nablaIter (m + 1)}),
            some ((B.nablaIter m).nablaIter n)⟩ := by
          simpa using IKdProves.nablaIter n hBase₁
        have hP₁ : IKdProves ⟨(Φ + nablaMultiset n Γ₁) + {(B.imp C).nablaIter (n + m + 1)},
            some (B.nablaIter (n + m))⟩ := by
          rw [← Formula.nablaIter_add n m B] at hNab₁
          refine (hNab₁.weakL Φ).castAnt ?_
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
            ← Formula.nablaIter_add n (m + 1), Nat.add_assoc]
          ac_rfl
        have hSub₂ := hIH (d₁''.height + d₂.height) hlt₂ hr d₁'' d₂ le_rfl
        have hP₂ : IKdProves ⟨(Φ + nablaMultiset n Γ₁) + {(B.imp C).nablaIter (n + m + 1)} +
            {C.nablaIter (n + m)}, Λ⟩ := by
          refine hSub₂.castAnt ?_
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
            ← Formula.nablaIter_add n (m + 1), ← Formula.nablaIter_add n m, Nat.add_assoc]
          ac_rfl
        refine (IKdProves.impL (n + m) B C hP₁ hP₂).castAnt ?_
        simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
          ← Formula.nablaIter_add n (m + 1), Nat.add_assoc]
        ac_rfl
      | @himpL Γ₁ Δ₁ m B C d₁' d₁'' =>
        simp only [Sequent.mk.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hΔ⟩; subst hΘ; subst Δ₁
        have hlt₂ : d₁''.height + d₂.height < h := by simp at hh₀; omega
        have hBase₁ : IKdProves ⟨Γ₁ + {(B.himp C).nablaIter m}, some (B.nablaIter m)⟩ := by
          rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁'⟩
        have hNab₁ : IKdProves ⟨nablaMultiset n (Γ₁ + {(B.himp C).nablaIter m}),
            some ((B.nablaIter m).nablaIter n)⟩ := by
          simpa using IKdProves.nablaIter n hBase₁
        have hP₁ : IKdProves ⟨(Φ + nablaMultiset n Γ₁) + {(B.himp C).nablaIter (n + m)},
            some (B.nablaIter (n + m))⟩ := by
          rw [← Formula.nablaIter_add n m B] at hNab₁
          refine (hNab₁.weakL Φ).castAnt ?_
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
            ← Formula.nablaIter_add n m]
          ac_rfl
        have hSub₂ := hIH (d₁''.height + d₂.height) hlt₂ hr d₁'' d₂ le_rfl
        have hP₂ : IKdProves ⟨(Φ + nablaMultiset n Γ₁) + {C.nablaIter (n + m)}, Λ⟩ := by
          refine hSub₂.castAnt ?_
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
            ← Formula.nablaIter_add n m]
          ac_rfl
        refine (IKdProves.himpL (n + m) B C hP₁ hP₂).castAnt ?_
        simp only [nablaMultiset_add_multiset, nablaMultiset_singleton,
          ← Formula.nablaIter_add n m]
        ac_rfl
      | @ruleN Γ₁ Δ₁ d₁' =>
        simp only [Sequent.mk.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hΔ⟩; subst hΘ
        cases Δ₁ with
        | none => simp at hΔ
        | some B =>
          simp only [Option.map_some, Option.some.injEq] at hΔ
          subst hΔ
          have hrB : B.rank = r := by simpa using hr
          have hlt : d₁'.height + d₂.height < h := by simp at hh₀; omega
          have hC : Sequent.mk (Φ + {(Formula.nabla B).nablaIter n}) Λ =
              ⟨Φ + {B.nablaIter (n + 1)}, Λ⟩ := by
            rw [Sequent.mk.injEq, Formula.nablaIter_succ_right]; exact ⟨rfl, rfl⟩
          have hSub := hIH (d₁'.height + d₂.height) hlt hrB d₁' (d₂.castSeq hC) (by simp)
          exact hSub.castAnt (by rw [nablaMultiset_add n 1 Γ₁])
      | topR =>
        simp only [Sequent.mk.injEq, Option.some.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hA⟩; subst hΘ hA
        exact ikdTree_commute_d2 (by simp) (by simp) (by simp) d₂ rfl
          (fun d₂' hlt₂ ↦ hIH (0 + d₂'.height) (by simp at hh₀; omega) hr .topR d₂' le_rfl)
          (fun _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA)
          (fun _ _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA)
      | @andR Γ₁ B₀ C₀ d₁' d₁'' =>
        simp only [Sequent.mk.injEq, Option.some.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hA⟩; subst Γ₁; subst hA
        exact ikdTree_commute_d2 (by simp) (by simp) (by simp) d₂ rfl
          (fun d₂' hlt₂ ↦ hIH ((IKdTree.andR d₁' d₁'').height + d₂'.height)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt₂ _) hh₀) hr (.andR d₁' d₁'') d₂' le_rfl)
          (fun {m _ _} d₂' hmn hEq _ ↦ by
            subst m
            injection hEq with hB hC; subst hB hC
            have hrB : B₀.rank < r := by simp at hr; omega
            have hrC : C₀.rank < r := by simp at hr; omega
            have hD₁' : IKdProves ⟨Θ, some B₀⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁'⟩
            have hD₁'' : IKdProves ⟨Θ, some C₀⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁''⟩
            have hD₂' : IKdProves ⟨(Φ + {C₀.nablaIter n}) + {B₀.nablaIter n}, Λ⟩ := by
              have hBase : IKdProves ⟨Φ + {B₀.nablaIter n} + {C₀.nablaIter n}, Λ⟩ := by
                rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₂'⟩
              exact hBase.castAnt (by ac_rfl)
            have hCutB := rankCut hrB hD₁' hD₂'
            have hCutB' : IKdProves ⟨(Φ + nablaMultiset n Θ) + {C₀.nablaIter n}, Λ⟩ :=
              hCutB.castAnt (by ac_rfl)
            have hCutC := rankCut hrC hD₁'' hCutB'
            exact ikdProves_contract_multiset hCutC)
          (fun _ _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA)
      | @orR1 Γ₁ B₀ C₀ d₁' =>
        simp only [Sequent.mk.injEq, Option.some.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hA⟩; subst Γ₁; subst hA
        exact ikdTree_commute_d2 (by simp) (by simp) (by simp) d₂ rfl
          (fun d₂' hlt₂ ↦ hIH ((IKdTree.orR1 B₀ C₀ d₁').height + d₂'.height)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt₂ _) hh₀) hr (.orR1 B₀ C₀ d₁') d₂' le_rfl)
          (fun _ _ hA ↦ by cases hA)
          (fun {m _ _} d₂' _ hmn hEq _ _ ↦ by
            subst m
            injection hEq with hB hC; subst hB hC
            have hrB : B₀.rank < r := by simp at hr; omega
            have hD₁' : IKdProves ⟨Θ, some B₀⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁'⟩
            have hD₂' : IKdProves ⟨Φ + {B₀.nablaIter n}, Λ⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₂'⟩
            exact rankCut hrB hD₁' hD₂')
          (fun _ _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA)
      | @orR2 Γ₁ B₀ C₀ d₁' =>
        simp only [Sequent.mk.injEq, Option.some.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hA⟩; subst Γ₁; subst hA
        exact ikdTree_commute_d2 (by simp) (by simp) (by simp) d₂ rfl
          (fun d₂' hlt₂ ↦ hIH ((IKdTree.orR2 B₀ C₀ d₁').height + d₂'.height)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt₂ _) hh₀) hr (.orR2 B₀ C₀ d₁') d₂' le_rfl)
          (fun _ _ hA ↦ by cases hA)
          (fun {m _ _} _ d₂'' hmn hEq _ _ ↦ by
            subst m
            injection hEq with hB hC; subst hB hC
            have hrC : C₀.rank < r := by simp at hr; omega
            have hD₁' : IKdProves ⟨Θ, some C₀⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁'⟩
            have hD₂'' : IKdProves ⟨Φ + {C₀.nablaIter n}, Λ⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₂''⟩
            exact rankCut hrC hD₁' hD₂'')
          (fun _ _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA)
      | @impR Γ₁ B₀ C₀ d₁' =>
        simp only [Sequent.mk.injEq, Option.some.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hA⟩; subst Γ₁; subst hA
        exact ikdTree_commute_d2 (by simp) (by simp) (by simp) d₂ rfl
          (fun d₂' hlt₂ ↦ hIH ((IKdTree.impR d₁').height + d₂'.height)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt₂ _) hh₀) hr (.impR d₁') d₂' le_rfl)
          (fun _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA)
          (fun {k _ _} d₂' d₂'' hkn hEq hlt' hlt'' ↦ by
            subst hkn
            injection hEq with hB hC; subst hB hC
            have hrB : (B₀.nablaIter k).rank < r := by simp at hr ⊢; omega
            have hrC : C₀.rank < r := by simp at hr; omega
            have hD₁' : IKdProves ⟨nablaMultiset 1 Θ + {B₀}, some C₀⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁'⟩
            have hC₂'' : Sequent.mk
                (Φ + {(B₀.imp C₀).nablaIter (k + 1)} + {C₀.nablaIter k}) Λ =
                ⟨(Φ + {C₀.nablaIter k}) + {(B₀.imp C₀).nablaIter (k + 1)}, Λ⟩ := by
              rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
            have hIH₁ := hIH ((IKdTree.impR d₁').height + d₂''.height)
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt'' _) hh₀)
              hr (.impR d₁') (d₂''.castSeq hC₂'') (by simp)
            have hIH₁' : IKdProves ⟨(Φ + nablaMultiset (k + 1) Θ) + {C₀.nablaIter k}, Λ⟩ :=
              hIH₁.castAnt (by ac_rfl)
            have hD₀ := rankCut hrC hD₁' hIH₁'
            have hD : IKdProves ⟨(Φ + nablaMultiset (k + 1) Θ + nablaMultiset (k + 1) Θ) +
                {(B₀.nablaIter k).nablaIter 0}, Λ⟩ := by
              refine hD₀.castAnt ?_
              rw [nablaMultiset_add_multiset, ← nablaMultiset_add k 1 Θ,
                nablaMultiset_singleton, Formula.nablaIter_zero]
              ac_rfl
            have hIH₂ := hIH ((IKdTree.impR d₁').height + d₂'.height)
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt' _) hh₀)
              hr (.impR d₁') d₂' le_rfl
            have hAll := rankCut hrB hIH₂ hD
            have hStep₁ : IKdProves
                ⟨(Φ + nablaMultiset (k + 1) Θ) + nablaMultiset (k + 1) Θ, Λ⟩ := by
              have hPre : IKdProves ⟨nablaMultiset (k + 1) Θ +
                  (Φ + nablaMultiset (k + 1) Θ) + (Φ + nablaMultiset (k + 1) Θ), Λ⟩ :=
                hAll.castAnt (by rw [nablaMultiset_zero]; ac_rfl)
              exact (ikdProves_contract_multiset hPre).castAnt (by ac_rfl)
            exact ikdProves_contract_multiset hStep₁)
          (fun _ _ _ hA ↦ by cases hA)
      | @himpR Γ₁ B₀ C₀ d₁' =>
        simp only [Sequent.mk.injEq, Option.some.injEq] at hS₁
        rcases hS₁ with ⟨hΘ, hA⟩; subst Γ₁; subst hA
        exact ikdTree_commute_d2 (by simp) (by simp) (by simp) d₂ rfl
          (fun d₂' hlt₂ ↦ hIH ((IKdTree.himpR d₁').height + d₂'.height)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt₂ _) hh₀) hr (.himpR d₁') d₂' le_rfl)
          (fun _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA) (fun _ _ _ hA ↦ by cases hA)
          (fun {m _ _} d₂' d₂'' hmn hEq hlt' _ ↦ by
            subst m
            injection hEq with hB hC; subst hB hC
            have hrB : (B₀.nablaIter n).rank < r := by simp at hr ⊢; omega
            have hrC : C₀.rank < r := by simp at hr; omega
            have hD₁' : IKdProves ⟨Θ + {B₀}, some C₀⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₁'⟩
            have hD₂'' : IKdProves ⟨Φ + {C₀.nablaIter n}, Λ⟩ := by
              rw [ikdProves_def, ikdProvesFrom_def]; exact ⟨d₂''⟩
            have hD₀ := rankCut hrC hD₁' hD₂''
            have hD : IKdProves ⟨(Φ + nablaMultiset n Θ) + {(B₀.nablaIter n).nablaIter 0}, Λ⟩ :=
              hD₀.castAnt (by
                rw [nablaMultiset_add_multiset, nablaMultiset_singleton, Formula.nablaIter_zero]
                ac_rfl)
            have hIH₁ := hIH ((IKdTree.himpR d₁').height + d₂'.height)
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt' _) hh₀)
              hr (.himpR d₁') d₂' le_rfl
            have hAll := rankCut hrB hIH₁ hD
            have hPre : IKdProves ⟨0 + (Φ + nablaMultiset n Θ) + (Φ + nablaMultiset n Θ), Λ⟩ :=
              hAll.castAnt (by rw [nablaMultiset_zero, zero_add])
            exact (ikdProves_contract_multiset hPre).castAnt (by rw [zero_add]))

/-- Generalized cut admissibility in $\mathbf{iK_d}$:
if $\mathbf{iK_d} \vdash \Theta \Rightarrow A$ and
$\mathbf{iK_d} \vdash \Phi, \nabla^n A \Rightarrow \Lambda$, then
$\mathbf{iK_d} \vdash \Phi, \nabla^n \Theta \Rightarrow \Lambda$. -/
theorem ikdProves_genCut {n : ℕ} {Θ Φ : Multiset (Formula V)} {A : Formula V}
    {Λ : Option (Formula V)} (h₁ : IKdProves ⟨Θ, some A⟩)
    (h₂ : IKdProves ⟨Φ + {A.nablaIter n}, Λ⟩) :
    IKdProves ⟨Φ + nablaMultiset n Θ, Λ⟩ := by
  rw [ikdProves_def, ikdProvesFrom_def] at h₁ h₂
  rcases h₁ with ⟨d₁⟩; rcases h₂ with ⟨d₂⟩
  exact ikdTree_genCut_aux A.rank rfl (d₁.height + d₂.height) d₁ d₂ le_rfl

/-- Admissibility of $(cut)$ in $\mathbf{iK_d}$:
if $\mathbf{iK_d} \vdash \Gamma \Rightarrow A$ and
$\mathbf{iK_d} \vdash \Theta, A \Rightarrow \Delta$, then
$\mathbf{iK_d} \vdash \Gamma, \Theta \Rightarrow \Delta$. -/
theorem ikdProves_cut {Γ Θ : Multiset (Formula V)} {A : Formula V} {Δ : Option (Formula V)}
    (h₁ : IKdProves ⟨Γ, some A⟩) (h₂ : IKdProves ⟨Θ + {A}, Δ⟩) :
    IKdProves ⟨Γ + Θ, Δ⟩ := by
  have hCut := ikdProves_genCut (n := 0) h₁ h₂
  rw [nablaMultiset_zero] at hCut
  exact hCut.castAnt (by ac_rfl)

/-- Admissibility of $(cut)$ in $\mathbf{iK_{d*}}$ over $\mathcal{L}_*$. -/
theorem ikdStarProves_cut {Γ Θ : Multiset (FormulaStar V)} {A : FormulaStar V}
    {Δ : Option (FormulaStar V)} (h₁ : IKdStarProves ⟨Γ, some A⟩)
    (h₂ : IKdStarProves ⟨Θ + {A}, Δ⟩) : IKdStarProves ⟨Γ + Θ, Δ⟩ := by
  rw [ikdStarProves_iff_ikdProves] at h₁ h₂ ⊢
  have hCut := ikdProves_cut (by simpa using h₁) (by simpa using h₂)
  simpa using hCut

/-- Equivalence of $\mathbf{iK_d^+}$ (with cut) and cut-free $\mathbf{iK_d}$ on closed proofs. -/
theorem ikdPlusProves_iff_ikdProves {S : Sequent V} : IKdPlusProves S ↔ IKdProves S := by
  refine ⟨fun h ↦ ?_, IKdProves.toPlus⟩
  rw [ikdPlusProves_def, ikdPlusProvesFrom_def] at h
  rcases h with ⟨d⟩
  induction d with
  | byAssumption hM => cases hM
  | idAtom p => exact IKdProves.idAtom p
  | botL => exact IKdProves.botL
  | topR => exact IKdProves.topR
  | weakL Θ _ ih => exact ih.weakL Θ
  | weakR A _ ih => exact ih.weakR A
  | cut _ _ ih₁ ih₂ => exact (ikdProves_cut ih₁ ih₂).castAnt (by ac_rfl)
  | andL n A B _ ih => exact ih.andL n A B
  | andR _ _ ih₁ ih₂ => exact ih₁.andR ih₂
  | orL n A B _ _ ih₁ ih₂ => exact ih₁.orL n A B ih₂
  | orR1 A B _ ih => exact ih.orR1 A B
  | orR2 A B _ ih => exact ih.orR2 A B
  | impL n A B _ _ ih₁ ih₂ => exact ih₁.impL n A B ih₂
  | impR _ ih => exact ih.impR
  | himpL n A B _ _ ih₁ ih₂ => exact ih₁.himpL n A B ih₂
  | himpR _ ih => exact ih.himpR
  | ruleN _ ih => exact ih.ruleN

/-- Equivalence of $\mathbf{iK_{d*}^+}$ (with cut) and cut-free $\mathbf{iK_{d*}}$ on closed proofs.
-/
theorem ikdStarPlusProves_iff_ikdStarProves {S : SequentStar V} :
    IKdStarPlusProves S ↔ IKdStarProves S := by
  refine ⟨fun h ↦ ?_, IKdStarProves.toPlus⟩
  rw [ikdStarPlusProves_def, ikdStarPlusProvesFrom_def] at h
  rcases h with ⟨d⟩
  induction d with
  | byAssumption hM => cases hM
  | idAtom p => rw [ikdStarProves_def, ikdStarProvesFrom_def]; exact ⟨.idAtom p⟩
  | botL => rw [ikdStarProves_def, ikdStarProvesFrom_def]; exact ⟨.botL⟩
  | topR => rw [ikdStarProves_def, ikdStarProvesFrom_def]; exact ⟨.topR⟩
  | weakL Θ _ ih =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢; rcases ih with ⟨d₀⟩; exact ⟨.weakL Θ d₀⟩
  | weakR A _ ih =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢; rcases ih with ⟨d₀⟩; exact ⟨.weakR A d₀⟩
  | @cut Γ₀ Θ₀ _ _ _ _ ih₁ ih₂ =>
    have hCut := ikdStarProves_cut ih₁ ih₂
    have hEq : Γ₀ + Θ₀ = Θ₀ + Γ₀ := by ac_rfl
    exact hEq ▸ hCut
  | andL n A B _ ih =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
    rcases ih with ⟨d₀⟩; exact ⟨.andL n A B d₀⟩
  | andR _ _ ih₁ ih₂ =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih₁ ih₂ ⊢
    rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.andR d₁ d₂⟩
  | orL n A B _ _ ih₁ ih₂ =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih₁ ih₂ ⊢
    rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.orL n A B d₁ d₂⟩
  | orR1 A B _ ih =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
    rcases ih with ⟨d₀⟩; exact ⟨.orR1 A B d₀⟩
  | orR2 A B _ ih =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
    rcases ih with ⟨d₀⟩; exact ⟨.orR2 A B d₀⟩
  | impL n A B _ _ ih₁ ih₂ =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih₁ ih₂ ⊢
    rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.impL n A B d₁ d₂⟩
  | impR _ ih =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢; rcases ih with ⟨d₀⟩; exact ⟨.impR d₀⟩
  | ruleN _ ih =>
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢; rcases ih with ⟨d₀⟩; exact ⟨.ruleN d₀⟩

end CutAdmissibility

/-! ### Section 3.2: Equivalence of $\mathbf{STL(N, H)}$ and $\mathbf{iK_d}$ -/

section EquivalenceSTLNH
variable {V : Type u}

private theorem STLNHProves.weakLMultiset {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (Θ : Multiset (Formula V)) (h : STLNHProves ⟨Γ, Δ⟩) : STLNHProves ⟨Γ + Θ, Δ⟩ := by
  induction Θ using Multiset.induction_on with
  | empty => simpa using h
  | cons A Θ' ih =>
    rw [stlnhProves_def, stlnhProvesFrom_def] at ih ⊢
    rcases ih with ⟨d⟩
    have hC : Sequent.mk ((Γ + Θ') + {A}) Δ = ⟨Γ + (A ::ₘ Θ'), Δ⟩ := by
      rw [Sequent.mk.injEq, ← Multiset.singleton_add]; refine ⟨?_, rfl⟩; ac_rfl
    exact ⟨(STLNHTree.weakL A d).castSeq hC⟩

private theorem STLNProves.weakLMultiset {Γ : Multiset (FormulaStar V)}
    {Δ : Option (FormulaStar V)} (Θ : Multiset (FormulaStar V)) (h : STLNProves ⟨Γ, Δ⟩) :
    STLNProves ⟨Γ + Θ, Δ⟩ := by
  induction Θ using Multiset.induction_on with
  | empty => simpa using h
  | cons A Θ' ih =>
    rw [stlnProves_def, stlnProvesFrom_def] at ih ⊢
    rcases ih with ⟨d⟩
    have hC : SequentStar.mk ((Γ + Θ') + {A}) Δ = ⟨Γ + (A ::ₘ Θ'), Δ⟩ := by
      rw [SequentStar.mk.injEq, ← Multiset.singleton_add]; refine ⟨?_, rfl⟩; ac_rfl
    exact ⟨(STLNTree.weakL A d).castSeq hC⟩

/-- Proof tree $\mathcal{D}$ of $\nabla(\top \to C) \Rightarrow C$ in $\mathbf{STL(N, H)}$. -/
private def stlnhTreeNablaTopImp (C : Formula V) :
    STLNHTree (∅ : Set (Sequent V)) ⟨{.nabla (.imp .top C)}, some C⟩ :=
  (STLNHTree.impL (Γ := 0) (Δ := some C) (A := .top) (B := C) STLNHTree.topR
    ((STLNHTree.idAx C).castSeq (by simp))).castSeq (by simp)

/-- Proof tree $\mathcal{D}_1$ of $\nabla(A \vee B) \Rightarrow \nabla A \vee \nabla B$ in
$\mathbf{STL(N, H)}$. -/
private def stlnhTreeNablaOrOne (A B : Formula V) :
    STLNHTree (∅ : Set (Sequent V)) ⟨{.nabla (A.or B)}, some ((Formula.nabla A).or (.nabla B))⟩ :=
  have dA : STLNHTree ∅ ⟨0 + {A}, some (.imp .top ((Formula.nabla A).or (.nabla B)))⟩ :=
    (STLNHTree.impR (Γ := {A}) (A := .top) (B := (Formula.nabla A).or (.nabla B))
      ((STLNHTree.weakL .top (STLNHTree.orR1 (.nabla A) (.nabla B) (STLNHTree.idAx (.nabla A))))
        |>.castSeq (by simp [Formula.nablaIter_one]))).castSeq (by simp)
  have dB : STLNHTree ∅ ⟨0 + {B}, some (.imp .top ((Formula.nabla A).or (.nabla B)))⟩ :=
    (STLNHTree.impR (Γ := {B}) (A := .top) (B := (Formula.nabla A).or (.nabla B))
      ((STLNHTree.weakL .top (STLNHTree.orR2 (.nabla A) (.nabla B) (STLNHTree.idAx (.nabla B))))
        |>.castSeq (by simp [Formula.nablaIter_one]))).castSeq (by simp)
  have dOr₀ : STLNHTree ∅ ⟨{A.or B}, some (.imp .top ((Formula.nabla A).or (.nabla B)))⟩ :=
    (STLNHTree.orL dA dB).castSeq (by simp)
  have dOr : STLNHTree ∅
      ⟨{.nabla (A.or B)}, some (.nabla (.imp .top ((Formula.nabla A).or (.nabla B))))⟩ :=
    (STLNHTree.ruleN dOr₀).castSeq (by simp [Formula.nablaIter_one])
  have dTop : STLNHTree ∅ ⟨0 + {.nabla (.imp .top ((Formula.nabla A).or (.nabla B)))},
      some ((Formula.nabla A).or (.nabla B))⟩ :=
    (stlnhTreeNablaTopImp ((Formula.nabla A).or (.nabla B))).castSeq (by simp)
  (STLNHTree.cut dOr dTop).castSeq (by simp)

/-- Distributivity of $\nabla^n$ over disjunction in $\mathbf{STL(N, H)}$:
$\mathbf{STL(N, H)} \vdash \nabla^n(A \vee B) \Rightarrow \nabla^n A \vee \nabla^n B$. -/
theorem stlnhProves_nablaIter_or (n : ℕ) (A B : Formula V) :
    STLNHProves ⟨{(A.or B).nablaIter n}, some ((A.nablaIter n).or (B.nablaIter n))⟩ := by
  rw [stlnhProves_def, stlnhProvesFrom_def]
  induction n with
  | zero => exact ⟨STLNHTree.idAx (A.or B)⟩
  | succ n ih =>
    rcases ih with ⟨dn⟩
    have dStep : STLNHTree ∅
        ⟨{((A.or B).nablaIter (n + 1))}, some (.nabla ((A.nablaIter n).or (B.nablaIter n)))⟩ :=
      (STLNHTree.ruleN dn).castSeq (by rw [Sequent.mk.injEq, nablaMultiset_singleton,
        Formula.nablaIter_one, Formula.nablaIter_succ]; exact ⟨rfl, rfl⟩)
    have dOne : STLNHTree ∅ ⟨0 + {.nabla ((A.nablaIter n).or (B.nablaIter n))},
        some ((A.nablaIter (n + 1)).or (B.nablaIter (n + 1)))⟩ :=
      (stlnhTreeNablaOrOne (A.nablaIter n) (B.nablaIter n)).castSeq
        (by simp [Formula.nablaIter_succ])
    exact ⟨(STLNHTree.cut dStep dOne).castSeq (by simp)⟩

/-- Distributivity of $\nabla^n$ over conjunction in $\mathbf{STL(N, H)}$:
$\mathbf{STL(N, H)} \vdash \nabla^n(A \wedge B) \Rightarrow \nabla^n A \wedge \nabla^n B$. -/
theorem stlnhProves_nablaIter_and (n : ℕ) (A B : Formula V) :
    STLNHProves ⟨{(A.and B).nablaIter n}, some ((A.nablaIter n).and (B.nablaIter n))⟩ := by
  rw [stlnhProves_def, stlnhProvesFrom_def]
  have d₁₀ : STLNHTree ∅ ⟨{A.and B}, some A⟩ :=
    (STLNHTree.andL1 (Γ := 0) (Δ := some A) A B
      ((STLNHTree.idAx A).castSeq (by simp))).castSeq (by simp)
  have d₂₀ : STLNHTree ∅ ⟨{A.and B}, some B⟩ :=
    (STLNHTree.andL2 (Γ := 0) (Δ := some B) A B
      ((STLNHTree.idAx B).castSeq (by simp))).castSeq (by simp)
  have d₁ : STLNHTree ∅ ⟨{(A.and B).nablaIter n}, some (A.nablaIter n)⟩ :=
    (d₁₀.ruleNIter n).castSeq (by simp)
  have d₂ : STLNHTree ∅ ⟨{(A.and B).nablaIter n}, some (B.nablaIter n)⟩ :=
    (d₂₀.ruleNIter n).castSeq (by simp)
  exact ⟨STLNHTree.andR d₁ d₂⟩

/-- Distributivity of $\nabla^n$ over dynamic implication in $\mathbf{STL(N, H)}$:
$\mathbf{STL(N, H)} \vdash \nabla^n(A \to B) \Rightarrow \nabla^n A \to \nabla^n B$. -/
theorem stlnhProves_nablaIter_imp (n : ℕ) (A B : Formula V) :
    STLNHProves ⟨{(A.imp B).nablaIter n}, some ((A.nablaIter n).imp (B.nablaIter n))⟩ := by
  rw [stlnhProves_def, stlnhProvesFrom_def]
  have d₀ : STLNHTree ∅ ⟨{A} + {.nabla (A.imp B)}, some B⟩ :=
    STLNHTree.impL (STLNHTree.idAx A)
      ((STLNHTree.weakL A (STLNHTree.idAx B)).castSeq
        (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl))
  have dN : STLNHTree ∅ ⟨nablaMultiset 1 {(A.imp B).nablaIter n} + {A.nablaIter n},
      some (B.nablaIter n)⟩ :=
    (d₀.ruleNIter n).castSeq
      (by
        rw [Sequent.nablaIter_mk, nablaMultiset_add_multiset, nablaMultiset_singleton,
          nablaMultiset_singleton, Formula.nablaIter_succ_right, Formula.nablaIter_succ,
          nablaMultiset_singleton, Formula.nablaIter_one, Option.map_some, Sequent.mk.injEq]
        exact ⟨by ac_rfl, rfl⟩)
  exact ⟨STLNHTree.impR dN⟩

/-- Distributivity of $\nabla^n$ over Heyting implication in $\mathbf{STL(N, H)}$:
$\mathbf{STL(N, H)} \vdash \nabla^n(A \supset B) \Rightarrow \nabla^n A \supset \nabla^n B$. -/
theorem stlnhProves_nablaIter_himp (n : ℕ) (A B : Formula V) :
    STLNHProves ⟨{(A.himp B).nablaIter n}, some ((A.nablaIter n).himp (B.nablaIter n))⟩ := by
  rw [stlnhProves_def, stlnhProvesFrom_def]
  have d₀ : STLNHTree ∅ ⟨{A} + {A.himp B}, some B⟩ :=
    STLNHTree.himpL (STLNHTree.idAx A)
      ((STLNHTree.weakL A (STLNHTree.idAx B)).castSeq
        (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl))
  have dN : STLNHTree ∅ ⟨{(A.himp B).nablaIter n} + {A.nablaIter n}, some (B.nablaIter n)⟩ :=
    (d₀.ruleNIter n).castSeq
      (by
        rw [Sequent.nablaIter_mk, nablaMultiset_add_multiset, nablaMultiset_singleton,
          nablaMultiset_singleton, Option.map_some, Sequent.mk.injEq]
        exact ⟨by ac_rfl, rfl⟩)
  exact ⟨STLNHTree.himpR dN⟩

private def stlnTreeNablaTopImp (C : FormulaStar V) :
    STLNTree (∅ : Set (SequentStar V)) ⟨{.nabla (.imp .top C)}, some C⟩ :=
  (STLNTree.impL (Γ := 0) (Δ := some C) (A := .top) (B := C) STLNTree.topR
    ((STLNTree.idAx C).castSeq (by simp))).castSeq (by simp)

private def stlnTreeNablaOrOne (A B : FormulaStar V) :
    STLNTree (∅ : Set (SequentStar V))
      ⟨{.nabla (A.or B)}, some ((FormulaStar.nabla A).or (.nabla B))⟩ :=
  have dA : STLNTree ∅ ⟨0 + {A}, some (.imp .top ((FormulaStar.nabla A).or (.nabla B)))⟩ :=
    (STLNTree.impR (Γ := {A}) (A := .top) (B := (FormulaStar.nabla A).or (.nabla B))
      ((STLNTree.weakL .top (STLNTree.orR1 (.nabla A) (.nabla B) (STLNTree.idAx (.nabla A))))
        |>.castSeq (by simp [FormulaStar.nablaIter_one]))).castSeq (by simp)
  have dB : STLNTree ∅ ⟨0 + {B}, some (.imp .top ((FormulaStar.nabla A).or (.nabla B)))⟩ :=
    (STLNTree.impR (Γ := {B}) (A := .top) (B := (FormulaStar.nabla A).or (.nabla B))
      ((STLNTree.weakL .top (STLNTree.orR2 (.nabla A) (.nabla B) (STLNTree.idAx (.nabla B))))
        |>.castSeq (by simp [FormulaStar.nablaIter_one]))).castSeq (by simp)
  have dOr₀ : STLNTree ∅ ⟨{A.or B}, some (.imp .top ((FormulaStar.nabla A).or (.nabla B)))⟩ :=
    (STLNTree.orL dA dB).castSeq (by simp)
  have dOr : STLNTree ∅
      ⟨{.nabla (A.or B)}, some (.nabla (.imp .top ((FormulaStar.nabla A).or (.nabla B))))⟩ :=
    (STLNTree.ruleN dOr₀).castSeq (by simp [FormulaStar.nablaIter_one])
  have dTop : STLNTree ∅ ⟨0 + {.nabla (.imp .top ((FormulaStar.nabla A).or (.nabla B)))},
      some ((FormulaStar.nabla A).or (.nabla B))⟩ :=
    (stlnTreeNablaTopImp ((FormulaStar.nabla A).or (.nabla B))).castSeq (by simp)
  (STLNTree.cut dOr dTop).castSeq (by simp)

/-- Distributivity of $\nabla^n$ over disjunction in $\mathbf{STL(N)}$:
$\mathbf{STL(N)} \vdash \nabla^n(A \vee B) \Rightarrow \nabla^n A \vee \nabla^n B$. -/
theorem stlnProves_nablaIter_or (n : ℕ) (A B : FormulaStar V) :
    STLNProves ⟨{(A.or B).nablaIter n}, some ((A.nablaIter n).or (B.nablaIter n))⟩ := by
  rw [stlnProves_def, stlnProvesFrom_def]
  induction n with
  | zero => exact ⟨STLNTree.idAx (A.or B)⟩
  | succ n ih =>
    rcases ih with ⟨dn⟩
    have dStep : STLNTree ∅
        ⟨{((A.or B).nablaIter (n + 1))}, some (.nabla ((A.nablaIter n).or (B.nablaIter n)))⟩ :=
      (STLNTree.ruleN dn).castSeq (by rw [SequentStar.mk.injEq, nablaStarMultiset_singleton,
        FormulaStar.nablaIter_one, FormulaStar.nablaIter_succ]; exact ⟨rfl, rfl⟩)
    have dOne : STLNTree ∅ ⟨0 + {.nabla ((A.nablaIter n).or (B.nablaIter n))},
        some ((A.nablaIter (n + 1)).or (B.nablaIter (n + 1)))⟩ :=
      (stlnTreeNablaOrOne (A.nablaIter n) (B.nablaIter n)).castSeq
        (by simp [FormulaStar.nablaIter_succ])
    exact ⟨(STLNTree.cut dStep dOne).castSeq (by simp)⟩

private theorem sequentStar_nablaIter_mk (n : ℕ) (Γ : Multiset (FormulaStar V))
    (Δ : Option (FormulaStar V)) :
    (SequentStar.mk Γ Δ).nablaIter n = ⟨nablaStarMultiset n Γ, Δ.map (FormulaStar.nablaIter n)⟩ :=
  by apply SequentStar.toSequent_injective; cases Δ <;> simp

/-- Distributivity of $\nabla^n$ over conjunction in $\mathbf{STL(N)}$:
$\mathbf{STL(N)} \vdash \nabla^n(A \wedge B) \Rightarrow \nabla^n A \wedge \nabla^n B$. -/
theorem stlnProves_nablaIter_and (n : ℕ) (A B : FormulaStar V) :
    STLNProves ⟨{(A.and B).nablaIter n}, some ((A.nablaIter n).and (B.nablaIter n))⟩ := by
  rw [stlnProves_def, stlnProvesFrom_def]
  have d₁₀ : STLNTree ∅ ⟨{A.and B}, some A⟩ :=
    (STLNTree.andL1 (Γ := 0) (Δ := some A) A B
      ((STLNTree.idAx A).castSeq (by simp))).castSeq (by simp)
  have d₂₀ : STLNTree ∅ ⟨{A.and B}, some B⟩ :=
    (STLNTree.andL2 (Γ := 0) (Δ := some B) A B
      ((STLNTree.idAx B).castSeq (by simp))).castSeq (by simp)
  have d₁ : STLNTree ∅ ⟨{(A.and B).nablaIter n}, some (A.nablaIter n)⟩ :=
    (d₁₀.ruleNIter n).castSeq (by simp [sequentStar_nablaIter_mk])
  have d₂ : STLNTree ∅ ⟨{(A.and B).nablaIter n}, some (B.nablaIter n)⟩ :=
    (d₂₀.ruleNIter n).castSeq (by simp [sequentStar_nablaIter_mk])
  exact ⟨STLNTree.andR d₁ d₂⟩

/-- Distributivity of $\nabla^n$ over dynamic implication in $\mathbf{STL(N)}$:
$\mathbf{STL(N)} \vdash \nabla^n(A \to B) \Rightarrow \nabla^n A \to \nabla^n B$. -/
theorem stlnProves_nablaIter_imp (n : ℕ) (A B : FormulaStar V) :
    STLNProves ⟨{(A.imp B).nablaIter n}, some ((A.nablaIter n).imp (B.nablaIter n))⟩ := by
  rw [stlnProves_def, stlnProvesFrom_def]
  have d₀ : STLNTree ∅ ⟨{A} + {.nabla (A.imp B)}, some B⟩ :=
    STLNTree.impL (STLNTree.idAx A)
      ((STLNTree.weakL A (STLNTree.idAx B)).castSeq
        (by rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl))
  have dN : STLNTree ∅ ⟨nablaStarMultiset 1 {(A.imp B).nablaIter n} + {A.nablaIter n},
      some (B.nablaIter n)⟩ :=
    (d₀.ruleNIter n).castSeq
      (by
        rw [sequentStar_nablaIter_mk, nablaStarMultiset_add_multiset,
          nablaStarMultiset_singleton, nablaStarMultiset_singleton,
          FormulaStar.nablaIter_succ_right, FormulaStar.nablaIter_succ,
          nablaStarMultiset_singleton, FormulaStar.nablaIter_one, Option.map_some,
          SequentStar.mk.injEq]
        exact ⟨by ac_rfl, rfl⟩)
  exact ⟨STLNTree.impR dN⟩

/-- Equivalence of $\mathbf{STL(N, H)}$ and cut-free $\mathbf{iK_d}$: for any sequent $S$ over
$\mathcal{L}$, $\mathbf{STL(N, H)} \vdash S \iff \mathbf{iK_d} \vdash S$. -/
theorem stlnhProves_iff_ikdProves {S : Sequent V} : STLNHProves S ↔ IKdProves S := by
  constructor
  · intro h
    rw [stlnhProves_def, stlnhProvesFrom_def] at h
    rcases h with ⟨d⟩
    induction d with
    | byAssumption hM => cases hM
    | idAx A => exact ikdProves_id A
    | botL => exact IKdProves.botL
    | topR => exact IKdProves.topR
    | weakL A _ ih => exact ih.weakL {A}
    | weakR A _ ih => exact ih.weakR A
    | contractL A _ ih => exact ikdProves_contract ih
    | cut _ _ ih₁ ih₂ => exact (ikdProves_cut ih₁ ih₂).castAnt (by ac_rfl)
    | andL1 A B _ ih =>
      rw [ikdProves_def, ikdProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨IKdTree.andL1Derived A B d₀⟩
    | andL2 A B _ ih =>
      rw [ikdProves_def, ikdProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨IKdTree.andL2Derived A B d₀⟩
    | andR _ _ ih₁ ih₂ => exact ih₁.andR ih₂
    | orL _ _ ih₁ ih₂ => exact ih₁.orL 0 _ _ ih₂
    | orR1 A B _ ih => exact ih.orR1 A B
    | orR2 A B _ ih => exact ih.orR2 A B
    | ruleN _ ih => exact ih.ruleN
    | impL _ _ ih₁ ih₂ =>
      rw [ikdProves_def, ikdProvesFrom_def] at ih₁ ih₂ ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨IKdTree.impLDerived d₁ d₂⟩
    | impR _ ih => exact ih.impR
    | himpL _ _ ih₁ ih₂ =>
      rw [ikdProves_def, ikdProvesFrom_def] at ih₁ ih₂ ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨IKdTree.himpLDerived d₁ d₂⟩
    | himpR _ ih => exact ih.himpR
  · intro h
    rw [ikdProves_def, ikdProvesFrom_def] at h
    rcases h with ⟨d⟩
    induction d with
    | byAssumption hM => cases hM
    | idAtom p => rw [stlnhProves_def, stlnhProvesFrom_def]; exact ⟨.idAx (.atom p)⟩
    | botL => rw [stlnhProves_def, stlnhProvesFrom_def]; exact ⟨.botL⟩
    | topR => rw [stlnhProves_def, stlnhProvesFrom_def]; exact ⟨.topR⟩
    | weakL Θ _ ih => exact ih.weakLMultiset Θ
    | weakR A _ ih =>
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.weakR A d₀⟩
    | @andL Γ Δ n A B _ ih =>
      have hDist := stlnhProves_nablaIter_and n A B
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih hDist ⊢
      rcases ih with ⟨d₀⟩; rcases hDist with ⟨dDist⟩
      have d₁ : STLNHTree ∅ ⟨(Γ + {A.nablaIter n}) + {(A.nablaIter n).and (B.nablaIter n)}, Δ⟩ :=
        STLNHTree.andL2 (A.nablaIter n) (B.nablaIter n) d₀
      have d₂ : STLNHTree ∅ ⟨(Γ + {(A.nablaIter n).and (B.nablaIter n)}) +
          {(A.nablaIter n).and (B.nablaIter n)}, Δ⟩ :=
        STLNHTree.andL1 (A.nablaIter n) (B.nablaIter n)
          (d₁.castSeq (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl))
      exact ⟨STLNHTree.cut dDist (STLNHTree.contractL _ d₂)⟩
    | andR _ _ ih₁ ih₂ =>
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih₁ ih₂ ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.andR d₁ d₂⟩
    | orL n A B _ _ ih₁ ih₂ =>
      have hDist := stlnhProves_nablaIter_or n A B
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih₁ ih₂ hDist ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; rcases hDist with ⟨dDist⟩
      exact ⟨STLNHTree.cut dDist (STLNHTree.orL d₁ d₂)⟩
    | orR1 A B _ ih =>
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.orR1 A B d₀⟩
    | orR2 A B _ ih =>
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.orR2 A B d₀⟩
    | @impL Γ Δ n A B _ _ ih₁ ih₂ =>
      have hDist := stlnhProves_nablaIter_imp n A B
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih₁ ih₂ hDist ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; rcases hDist with ⟨dDist₀⟩
      have dDist : STLNHTree ∅
          ⟨{(A.imp B).nablaIter (n + 1)}, some (.nabla ((A.nablaIter n).imp (B.nablaIter n)))⟩ :=
        (STLNHTree.ruleN dDist₀).castSeq (by
          rw [Sequent.mk.injEq, nablaMultiset_singleton, Formula.nablaIter_one,
            Formula.nablaIter_succ]
          exact ⟨rfl, rfl⟩)
      have d₃ : STLNHTree ∅ ⟨(Γ + {(A.imp B).nablaIter (n + 1)}) +
          {.nabla ((A.nablaIter n).imp (B.nablaIter n))}, Δ⟩ :=
        STLNHTree.impL d₁ d₂
      exact ⟨STLNHTree.contractL _ (STLNHTree.cut dDist d₃)⟩
    | impR _ ih =>
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.impR d₀⟩
    | @himpL Γ Δ n A B _ _ ih₁ ih₂ =>
      have hDist := stlnhProves_nablaIter_himp n A B
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih₁ ih₂ hDist ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; rcases hDist with ⟨dDist⟩
      have d₂' : STLNHTree ∅ ⟨(Γ + {(A.himp B).nablaIter n}) + {B.nablaIter n}, Δ⟩ :=
        (STLNHTree.weakL ((A.himp B).nablaIter n) d₂).castSeq
          (by rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl)
      have d₃ : STLNHTree ∅ ⟨(Γ + {(A.himp B).nablaIter n}) +
          {(A.nablaIter n).himp (B.nablaIter n)}, Δ⟩ :=
        STLNHTree.himpL d₁ d₂'
      exact ⟨STLNHTree.contractL _ (STLNHTree.cut dDist d₃)⟩
    | himpR _ ih =>
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.himpR d₀⟩
    | ruleN _ ih =>
      rw [stlnhProves_def, stlnhProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.ruleN d₀⟩

/-- Equivalence of $\mathbf{STL(N)}$ and cut-free $\mathbf{iK_{d*}}$: for any sequent $S$ over
$\mathcal{L}_*$, $\mathbf{STL(N)} \vdash S \iff \mathbf{iK_{d*}} \vdash S$. -/
theorem stlnProves_iff_ikdStarProves {S : SequentStar V} : STLNProves S ↔ IKdStarProves S := by
  constructor
  · intro h
    rw [stlnProves_def, stlnProvesFrom_def] at h
    rcases h with ⟨d⟩
    induction d with
    | byAssumption hM => cases hM
    | idAx A => exact ikdStarProves_id A
    | botL => rw [ikdStarProves_def, ikdStarProvesFrom_def]; exact ⟨.botL⟩
    | topR => rw [ikdStarProves_def, ikdStarProvesFrom_def]; exact ⟨.topR⟩
    | weakL A _ ih =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.weakL {A} d₀⟩
    | weakR A _ ih =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.weakR A d₀⟩
    | contractL _ _ ih => exact ikdStarProves_contract ih
    | @cut Γ₀ Θ₀ _ _ _ _ ih₁ ih₂ =>
      have hCut := ikdStarProves_cut ih₁ ih₂
      have hEq : Γ₀ + Θ₀ = Θ₀ + Γ₀ := by ac_rfl
      exact hEq ▸ hCut
    | andL1 A B _ ih =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨IKdStarTree.andL 0 A B (d₀.weakL {B})⟩
    | @andL2 Γ Δ A B _ ih =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩
      have hC : SequentStar.mk ((Γ + {B}) + {A}) Δ = ⟨Γ + {A.nablaIter 0} + {B.nablaIter 0}, Δ⟩ :=
        by rw [SequentStar.mk.injEq, FormulaStar.nablaIter_zero, FormulaStar.nablaIter_zero]
           refine ⟨?_, rfl⟩; ac_rfl
      exact ⟨IKdStarTree.andL 0 A B ((d₀.weakL {A}).castSeq hC)⟩
    | andR _ _ ih₁ ih₂ =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih₁ ih₂ ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.andR d₁ d₂⟩
    | orL _ _ ih₁ ih₂ =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih₁ ih₂ ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.orL 0 _ _ d₁ d₂⟩
    | orR1 A B _ ih =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.orR1 A B d₀⟩
    | orR2 A B _ ih =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.orR2 A B d₀⟩
    | ruleN _ ih =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.ruleN d₀⟩
    | @impL Γ Δ A B _ _ ih₁ ih₂ =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih₁ ih₂ ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩
      have hC : SequentStar.mk ((Γ + {B}) + {.nabla (A.imp B)}) Δ =
          ⟨Γ + {(A.imp B).nablaIter 1} + {B.nablaIter 0}, Δ⟩ := by
        rw [SequentStar.mk.injEq, FormulaStar.nablaIter_one, FormulaStar.nablaIter_zero]
        refine ⟨?_, rfl⟩; ac_rfl
      exact ⟨IKdStarTree.impL 0 A B (d₁.weakL {.nabla (A.imp B)})
        ((d₂.weakL {.nabla (A.imp B)}).castSeq hC)⟩
    | impR _ ih =>
      rw [ikdStarProves_def, ikdStarProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.impR d₀⟩
  · intro h
    rw [ikdStarProves_def, ikdStarProvesFrom_def] at h
    rcases h with ⟨d⟩
    induction d with
    | byAssumption hM => cases hM
    | idAtom p => rw [stlnProves_def, stlnProvesFrom_def]; exact ⟨.idAx (.atom p)⟩
    | botL => rw [stlnProves_def, stlnProvesFrom_def]; exact ⟨.botL⟩
    | topR => rw [stlnProves_def, stlnProvesFrom_def]; exact ⟨.topR⟩
    | weakL Θ _ ih => exact ih.weakLMultiset Θ
    | weakR A _ ih =>
      rw [stlnProves_def, stlnProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.weakR A d₀⟩
    | @andL Γ Δ n A B _ ih =>
      have hDist := stlnProves_nablaIter_and n A B
      rw [stlnProves_def, stlnProvesFrom_def] at ih hDist ⊢
      rcases ih with ⟨d₀⟩; rcases hDist with ⟨dDist⟩
      have d₁ : STLNTree ∅ ⟨(Γ + {A.nablaIter n}) + {(A.nablaIter n).and (B.nablaIter n)}, Δ⟩ :=
        STLNTree.andL2 (A.nablaIter n) (B.nablaIter n) d₀
      have d₂ : STLNTree ∅ ⟨(Γ + {(A.nablaIter n).and (B.nablaIter n)}) +
          {(A.nablaIter n).and (B.nablaIter n)}, Δ⟩ :=
        STLNTree.andL1 (A.nablaIter n) (B.nablaIter n)
          (d₁.castSeq (by rw [SequentStar.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl))
      exact ⟨STLNTree.cut dDist (STLNTree.contractL _ d₂)⟩
    | andR _ _ ih₁ ih₂ =>
      rw [stlnProves_def, stlnProvesFrom_def] at ih₁ ih₂ ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨.andR d₁ d₂⟩
    | orL n A B _ _ ih₁ ih₂ =>
      have hDist := stlnProves_nablaIter_or n A B
      rw [stlnProves_def, stlnProvesFrom_def] at ih₁ ih₂ hDist ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; rcases hDist with ⟨dDist⟩
      exact ⟨STLNTree.cut dDist (STLNTree.orL d₁ d₂)⟩
    | orR1 A B _ ih =>
      rw [stlnProves_def, stlnProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.orR1 A B d₀⟩
    | orR2 A B _ ih =>
      rw [stlnProves_def, stlnProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.orR2 A B d₀⟩
    | @impL Γ Δ n A B _ _ ih₁ ih₂ =>
      have hDist := stlnProves_nablaIter_imp n A B
      rw [stlnProves_def, stlnProvesFrom_def] at ih₁ ih₂ hDist ⊢
      rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; rcases hDist with ⟨dDist₀⟩
      have dDist : STLNTree ∅
          ⟨{(A.imp B).nablaIter (n + 1)}, some (.nabla ((A.nablaIter n).imp (B.nablaIter n)))⟩ :=
        (STLNTree.ruleN dDist₀).castSeq (by
          rw [SequentStar.mk.injEq, nablaStarMultiset_singleton, FormulaStar.nablaIter_one,
            FormulaStar.nablaIter_succ]
          exact ⟨rfl, rfl⟩)
      have d₃ : STLNTree ∅ ⟨(Γ + {(A.imp B).nablaIter (n + 1)}) +
          {.nabla ((A.nablaIter n).imp (B.nablaIter n))}, Δ⟩ :=
        STLNTree.impL d₁ d₂
      exact ⟨STLNTree.contractL _ (STLNTree.cut dDist d₃)⟩
    | impR _ ih =>
      rw [stlnProves_def, stlnProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.impR d₀⟩
    | ruleN _ ih =>
      rw [stlnProves_def, stlnProvesFrom_def] at ih ⊢
      rcases ih with ⟨d₀⟩; exact ⟨.ruleN d₀⟩

/-- The logic $\mathsf{iK_d}$ coincides with the logic of the cut-free sequent calculus
$\mathbf{iK_d}$. -/
theorem ikdLogic_eq_logicOf_ikdProves : ikdLogic V = logicOf (@IKdProves V) := by
  ext A
  simp only [mem_ikdLogic_iff, mem_logicOf_iff, stlnhProves_iff_ikdProves]

/-- Membership in $\mathsf{iK_d}$ is equivalent to cut-free $\mathbf{iK_d}$-provability. -/
theorem mem_ikdLogic_iff_ikdProves {A : Formula V} :
    A ∈ ikdLogic V ↔ IKdProves ⟨0, some A⟩ := by
  rw [mem_ikdLogic_iff, stlnhProves_iff_ikdProves]

/-- The Heyting-implication-free logic $\mathsf{iK_{d*}}$ coincides with the logic of the cut-free
sequent calculus $\mathbf{iK_{d*}}$. -/
theorem ikdStarLogic_eq_setOf_ikdStarProves :
    ikdStarLogic V = {A | IKdStarProves ⟨0, some A⟩} := by
  ext A
  exact (mem_ikdStarLogic_iff.trans stlnProves_iff_ikdStarProves)

/-- Membership in $\mathsf{iK_{d*}}$ is equivalent to cut-free $\mathbf{iK_{d*}}$-provability. -/
theorem mem_ikdStarLogic_iff_ikdStarProves {A : FormulaStar V} :
    A ∈ ikdStarLogic V ↔ IKdStarProves ⟨0, some A⟩ := by
  rw [mem_ikdStarLogic_iff, stlnProves_iff_ikdStarProves]

/-- Conservativity of $\mathsf{iK_d}$ over $\mathsf{iK_{d*}}$: for any $A \in \mathcal{L}_*$,
$A \in \mathsf{iK_{d*}} \iff A \in \mathsf{iK_d}$. -/
theorem mem_ikdStarLogic_iff_toFormula_mem_ikdLogic {A : FormulaStar V} :
    A ∈ ikdStarLogic V ↔ A.toFormula ∈ ikdLogic V := by
  rw [mem_ikdStarLogic_iff_ikdStarProves, mem_ikdLogic_iff_ikdProves, ikdStarProves_iff_ikdProves]
  simp

end EquivalenceSTLNH

end Papers.arxiv_2502_09456

end
