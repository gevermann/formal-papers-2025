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

public import Papers.arxiv_2502_09456.BasicProperties

/-!
# Height-Preserving Inversion and Admissibility of Contraction in $\mathbf{iK_d}$

This module formalizes the second half of Section 3.1 (Lemma 4 on height-preserving inversion and
Theorem 5 on height-preserving admissibility of left contraction) of Amirhossein Akbar Tabatabai,
Majid Alizadeh, and Alireza Mahmoudian, *"A Cut-free Sequent Calculus for Basic Intuitionistic
Dynamic Topological Logic"*, arXiv:2502.09456v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_09456.ikdProvesAt_inv_and`, `ikdProvesAt_inv_or`, `ikdProvesAt_inv_himp`,
  `ikdStarProvesAt_inv_and`, and `ikdStarProvesAt_inv_or`: Lemma 4.
- `Papers.arxiv_2502_09456.ikdProvesAt_contract`, `ikdProves_contract`,
  `ikdProvesAt_contract_multiset`, `ikdProves_contract_multiset`, `ikdStarProvesAt_contract`, and
  `ikdStarProves_contract`: Theorem 5.

## Source correspondence

- `main.tex`, Section 3.1, Lemma 4 (`\label{lem:inv}`, lines
  562–591): `ikdProvesAt_inv_and`, `ikdProvesAt_inv_or`, `ikdProvesAt_inv_himp`,
  `ikdStarProvesAt_inv_and`, `ikdStarProvesAt_inv_or`.
- `main.tex`, Section 3.1, Theorem 5 (`\label{thm:lc-adm}`, lines
  593–640): `ikdProvesAt_contract`, `ikdProves_contract`, `ikdProvesAt_contract_multiset`,
  `ikdProves_contract_multiset`, `ikdStarProvesAt_contract`, `ikdStarProves_contract`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u

/-! ### Lemma 4 (`lem:inv`): Height-Preserving Inversion -/

section Inversion
variable {V : Type u}

private theorem ikdTree_inv_general (F : Formula V) (hNotNabla : ¬ F.IsNabla)
    (hNotAtom : ∀ p, F ≠ .atom p) (hNotBot : F ≠ .bot) (R : Multiset (Formula V))
    (hAnd : ∀ {Γ Δ n A B} (d₀ : IKdTree ∅ ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩),
      F = .and A B → ∃ d' : IKdTree ∅ ⟨Γ + nablaMultiset n R, Δ⟩, d'.height ≤ d₀.height + 1)
    (hOr : ∀ {Γ Δ n A B} (d₁ : IKdTree ∅ ⟨Γ + {A.nablaIter n}, Δ⟩)
      (d₂ : IKdTree ∅ ⟨Γ + {B.nablaIter n}, Δ⟩), F = .or A B →
      ∃ d' : IKdTree ∅ ⟨Γ + nablaMultiset n R, Δ⟩, d'.height ≤ max d₁.height d₂.height + 1)
    (hNotImp : ∀ A B, F ≠ .imp A B)
    (hHimp : ∀ {Γ Δ n A B}
      (d₁ : IKdTree ∅ ⟨Γ + {(Formula.himp A B).nablaIter n}, some (A.nablaIter n)⟩)
      (d₂ : IKdTree ∅ ⟨Γ + {B.nablaIter n}, Δ⟩), F = .himp A B →
      ∃ d' : IKdTree ∅ ⟨Γ + nablaMultiset n R, Δ⟩, d'.height ≤ max d₁.height d₂.height + 1)
    {S : Sequent V} (d : IKdTree ∅ S) :
    ∀ {n : ℕ} {Γ : Multiset (Formula V)} {Δ : Option (Formula V)},
      S = ⟨Γ + {F.nablaIter n}, Δ⟩ →
      ∃ d' : IKdTree ∅ ⟨Γ + nablaMultiset n R, Δ⟩, d'.height ≤ d.height := by
  induction d with
  | byAssumption hS => cases hS
  | idAtom p =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    have hmem : F.nablaIter n ∈ ({Formula.atom p} : Multiset (Formula V)) :=
      hS.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    rw [Multiset.mem_singleton] at hmem
    cases n with
    | zero => exact False.elim (hNotAtom p hmem)
    | succ _ => simp [Formula.nablaIter_succ] at hmem
  | botL =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    have hmem : F.nablaIter n ∈ ({Formula.bot} : Multiset (Formula V)) :=
      hS.1 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    rw [Multiset.mem_singleton] at hmem
    cases n with
    | zero => exact False.elim (hNotBot hmem)
    | succ _ => simp [Formula.nablaIter_succ] at hmem
  | topR =>
    intro n Γ Δ hS
    have hc := congrArg (fun X ↦ X.antecedent.card) hS
    simp at hc
  | @weakL Γ₀ Δ₀ Θ d₀ ih =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
    rcases multiset_add_singleton_eq_add.mp hAnt.symm with ⟨Γ', rfl, rfl⟩ | ⟨Θ', rfl, rfl⟩
    · rcases ih rfl with ⟨d', hd'⟩
      refine ⟨(IKdTree.weakL Θ d').castSeq ?_, ?_⟩
      · rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      · simp; omega
    · refine ⟨(IKdTree.weakL (Θ' + nablaMultiset n R) d₀).castSeq ?_, ?_⟩
      · rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      · simp
  | weakR C _ ih =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    rcases ih rfl with ⟨d', hd'⟩
    exact ⟨.weakR C d', by simp; omega⟩
  | @andL Γ₀ Δ₀ m A B d₀ ih =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
    rcases multiset_add_singleton_eq_add_singleton.mp hAnt with
      ⟨hEq, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
    · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simp) hNotNabla).mp hEq with
        ⟨rfl, hF⟩
      exact hAnd d₀ hF.symm
    · have hPrem : Sequent.mk (Ξ + {F.nablaIter n} + {A.nablaIter m} + {B.nablaIter m}) Δ =
          ⟨(Ξ + {A.nablaIter m} + {B.nablaIter m}) + {F.nablaIter n}, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      rcases ih hPrem with ⟨d', hd'⟩
      have hCast₁ : Sequent.mk ((Ξ + {A.nablaIter m} + {B.nablaIter m}) + nablaMultiset n R) Δ =
          ⟨(Ξ + nablaMultiset n R) + {A.nablaIter m} + {B.nablaIter m}, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hCast₂ : Sequent.mk ((Ξ + nablaMultiset n R) + {(Formula.and A B).nablaIter m}) Δ =
          ⟨(Ξ + {(Formula.and A B).nablaIter m}) + nablaMultiset n R, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      exact ⟨(IKdTree.andL (Γ := Ξ + nablaMultiset n R) m A B (d'.castSeq hCast₁)).castSeq hCast₂,
        by simp; omega⟩
  | andR _ _ ih₁ ih₂ =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    rcases ih₁ rfl with ⟨d₁', hd₁'⟩
    rcases ih₂ rfl with ⟨d₂', hd₂'⟩
    exact ⟨.andR d₁' d₂', by simp; omega⟩
  | @orL Γ₀ Δ₀ m A B d₁ d₂ ih₁ ih₂ =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
    rcases multiset_add_singleton_eq_add_singleton.mp hAnt with
      ⟨hEq, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
    · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simp) hNotNabla).mp hEq with
        ⟨rfl, hF⟩
      exact hOr d₁ d₂ hF.symm
    · have hP₁ : Sequent.mk (Ξ + {F.nablaIter n} + {A.nablaIter m}) Δ =
          ⟨(Ξ + {A.nablaIter m}) + {F.nablaIter n}, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hP₂ : Sequent.mk (Ξ + {F.nablaIter n} + {B.nablaIter m}) Δ =
          ⟨(Ξ + {B.nablaIter m}) + {F.nablaIter n}, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      rcases ih₁ hP₁ with ⟨d₁', hd₁'⟩
      rcases ih₂ hP₂ with ⟨d₂', hd₂'⟩
      have hC₁ : Sequent.mk ((Ξ + {A.nablaIter m}) + nablaMultiset n R) Δ =
          ⟨(Ξ + nablaMultiset n R) + {A.nablaIter m}, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₂ : Sequent.mk ((Ξ + {B.nablaIter m}) + nablaMultiset n R) Δ =
          ⟨(Ξ + nablaMultiset n R) + {B.nablaIter m}, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₃ : Sequent.mk ((Ξ + nablaMultiset n R) + {(Formula.or A B).nablaIter m}) Δ =
          ⟨(Ξ + {(Formula.or A B).nablaIter m}) + nablaMultiset n R, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      exact ⟨(IKdTree.orL (Γ := Ξ + nablaMultiset n R) m A B
        (d₁'.castSeq hC₁) (d₂'.castSeq hC₂)).castSeq hC₃,
        by simp; omega⟩
  | orR1 C D _ ih =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    rcases ih rfl with ⟨d', hd'⟩
    exact ⟨.orR1 C D d', by simp; omega⟩
  | orR2 C D _ ih =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    rcases ih rfl with ⟨d', hd'⟩
    exact ⟨.orR2 C D d', by simp; omega⟩
  | @impL Γ₀ Δ₀ m A B _ _ ih₁ ih₂ =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
    rcases multiset_add_singleton_eq_add_singleton.mp hAnt with
      ⟨hEq, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
    · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simp) hNotNabla).mp hEq with
        ⟨_, hF⟩
      exact False.elim (hNotImp A B hF.symm)
    · have hP₁ : Sequent.mk (Ξ + {F.nablaIter n} + {(Formula.imp A B).nablaIter (m + 1)})
          (some (A.nablaIter m)) =
          ⟨(Ξ + {(Formula.imp A B).nablaIter (m + 1)}) + {F.nablaIter n},
            some (A.nablaIter m)⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hP₂ : Sequent.mk
          (Ξ + {F.nablaIter n} + {(Formula.imp A B).nablaIter (m + 1)} + {B.nablaIter m}) Δ =
          ⟨(Ξ + {(Formula.imp A B).nablaIter (m + 1)} + {B.nablaIter m}) + {F.nablaIter n},
            Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      rcases ih₁ hP₁ with ⟨d₁', hd₁'⟩
      rcases ih₂ hP₂ with ⟨d₂', hd₂'⟩
      have hC₁ : Sequent.mk
          ((Ξ + {(Formula.imp A B).nablaIter (m + 1)}) + nablaMultiset n R)
          (some (A.nablaIter m)) =
          ⟨(Ξ + nablaMultiset n R) + {(Formula.imp A B).nablaIter (m + 1)},
            some (A.nablaIter m)⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₂ : Sequent.mk
          ((Ξ + {(Formula.imp A B).nablaIter (m + 1)} + {B.nablaIter m}) + nablaMultiset n R) Δ =
          ⟨(Ξ + nablaMultiset n R) + {(Formula.imp A B).nablaIter (m + 1)} + {B.nablaIter m},
            Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₃ : Sequent.mk
          ((Ξ + nablaMultiset n R) + {(Formula.imp A B).nablaIter (m + 1)}) Δ =
          ⟨(Ξ + {(Formula.imp A B).nablaIter (m + 1)}) + nablaMultiset n R, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      exact ⟨(IKdTree.impL (Γ := Ξ + nablaMultiset n R) m A B
        (d₁'.castSeq hC₁) (d₂'.castSeq hC₂)).castSeq hC₃,
        by simp; omega⟩
  | @impR Γ₀ A B _ ih =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    have hPrem : Sequent.mk (nablaMultiset 1 (Γ + {F.nablaIter n}) + {A}) (some B) =
        ⟨(nablaMultiset 1 Γ + {A}) + {F.nablaIter (n + 1)}, some B⟩ := by
      rw [Sequent.mk.injEq]
      refine ⟨?_, rfl⟩
      rw [nablaMultiset_add_multiset, nablaMultiset_singleton, Formula.nablaIter_one,
        ← Formula.nablaIter_succ]
      ac_rfl
    rcases ih hPrem with ⟨d', hd'⟩
    have hCast : Sequent.mk ((nablaMultiset 1 Γ + {A}) + nablaMultiset (n + 1) R) (some B) =
        ⟨nablaMultiset 1 (Γ + nablaMultiset n R) + {A}, some B⟩ := by
      rw [Sequent.mk.injEq]
      refine ⟨?_, rfl⟩
      rw [Nat.add_comm n 1, nablaMultiset_add 1 n R, nablaMultiset_add_multiset]
      ac_rfl
    exact ⟨IKdTree.impR (d'.castSeq hCast),
      by simp; omega⟩
  | @himpL Γ₀ Δ₀ m A B d₁ d₂ ih₁ ih₂ =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
    rcases multiset_add_singleton_eq_add_singleton.mp hAnt with
      ⟨hEq, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
    · rcases (Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simp) hNotNabla).mp hEq with
        ⟨rfl, hF⟩
      exact hHimp d₁ d₂ hF.symm
    · have hP₁ : Sequent.mk (Ξ + {F.nablaIter n} + {(Formula.himp A B).nablaIter m})
          (some (A.nablaIter m)) =
          ⟨(Ξ + {(Formula.himp A B).nablaIter m}) + {F.nablaIter n},
            some (A.nablaIter m)⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hP₂ : Sequent.mk (Ξ + {F.nablaIter n} + {B.nablaIter m}) Δ =
          ⟨(Ξ + {B.nablaIter m}) + {F.nablaIter n}, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      rcases ih₁ hP₁ with ⟨d₁', hd₁'⟩
      rcases ih₂ hP₂ with ⟨d₂', hd₂'⟩
      have hC₁ : Sequent.mk ((Ξ + {(Formula.himp A B).nablaIter m}) + nablaMultiset n R)
          (some (A.nablaIter m)) =
          ⟨(Ξ + nablaMultiset n R) + {(Formula.himp A B).nablaIter m},
            some (A.nablaIter m)⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₂ : Sequent.mk ((Ξ + {B.nablaIter m}) + nablaMultiset n R) Δ =
          ⟨(Ξ + nablaMultiset n R) + {B.nablaIter m}, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      have hC₃ : Sequent.mk ((Ξ + nablaMultiset n R) + {(Formula.himp A B).nablaIter m}) Δ =
          ⟨(Ξ + {(Formula.himp A B).nablaIter m}) + nablaMultiset n R, Δ⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
      exact ⟨(IKdTree.himpL (Γ := Ξ + nablaMultiset n R) m A B
        (d₁'.castSeq hC₁) (d₂'.castSeq hC₂)).castSeq hC₃,
        by simp; omega⟩
  | @himpR Γ₀ A B _ ih =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩
    have hP : Sequent.mk (Γ + {F.nablaIter n} + {A}) (some B) =
        ⟨(Γ + {A}) + {F.nablaIter n}, some B⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    rcases ih hP with ⟨d', hd'⟩
    have hC : Sequent.mk ((Γ + {A}) + nablaMultiset n R) (some B) =
        ⟨(Γ + nablaMultiset n R) + {A}, some B⟩ := by
      rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
    exact ⟨IKdTree.himpR (d'.castSeq hC),
      by simp; omega⟩
  | @ruleN Γ₀ Δ₀ _ ih =>
    intro n Γ Δ hS
    simp only [Sequent.mk.injEq] at hS
    rcases hS with ⟨hAnt, rfl⟩
    rcases multiset_add_singleton_eq_nablaMultiset_one.mp hAnt.symm with ⟨B₀, Θ', hFn, rfl, rfl⟩
    cases n with
    | zero =>
      rw [Formula.nablaIter_zero] at hFn
      exact False.elim (hNotNabla (hFn ▸ trivial))
    | succ k =>
      rw [Formula.nablaIter_succ, Formula.nabla.injEq] at hFn
      subst hFn
      rcases ih rfl with ⟨d', hd'⟩
      have hCast : Sequent.mk (nablaMultiset 1 (Θ' + nablaMultiset k R))
          (Δ₀.map Formula.nabla) =
          ⟨nablaMultiset 1 Θ' + nablaMultiset (k + 1) R, Δ₀.map Formula.nabla⟩ := by
        rw [Sequent.mk.injEq]
        refine ⟨?_, rfl⟩
        rw [Nat.add_comm k 1, nablaMultiset_add 1 k R, nablaMultiset_add_multiset]
      exact ⟨(IKdTree.ruleN d').castSeq hCast,
        by simp; omega⟩

/-- Height-preserving inversion of $(L\wedge^n)$ in $\mathbf{iK_d}$. -/
theorem ikdProvesAt_inv_and {h n : ℕ} {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    {A B : Formula V} (hd : IKdProvesAt h ⟨Γ + {(Formula.and A B).nablaIter n}, Δ⟩) :
    IKdProvesAt h ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩ := by
  rw [ikdProvesAt_def, ikdProvesFromAt_def] at hd ⊢
  rcases hd with ⟨d, hd⟩
  rcases ikdTree_inv_general (.and A B) (by simp) (by simp) (by simp) ({A} + {B})
    (fun {Γ' Δ' n' A' B'} d₀ hF ↦ by
      injection hF with hA hB; subst hA hB
      have hC : Sequent.mk (Γ' + {A.nablaIter n'} + {B.nablaIter n'}) Δ' =
          ⟨Γ' + nablaMultiset n' ({A} + {B}), Δ'⟩ := by
        rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; simp [add_assoc]
      exact ⟨d₀.castSeq hC, by simp only [IKdTree.height_castSeq]; omega⟩)
    (fun _ _ hF ↦ by cases hF)
    (fun _ _ hF ↦ by cases hF)
    (fun _ _ hF ↦ by cases hF) d rfl with ⟨d', hd'⟩
  have hC : Sequent.mk (Γ + nablaMultiset n ({A} + {B})) Δ =
      ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩ := by
    rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; simp [add_assoc]
  exact ⟨d'.castSeq hC, by simp only [IKdTree.height_castSeq]; omega⟩

/-- Height-preserving inversion of $(L\vee^n)$ in $\mathbf{iK_d}$. -/
theorem ikdProvesAt_inv_or {h n : ℕ} {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    {A B : Formula V} (hd : IKdProvesAt h ⟨Γ + {(Formula.or A B).nablaIter n}, Δ⟩) :
    IKdProvesAt h ⟨Γ + {A.nablaIter n}, Δ⟩ ∧ IKdProvesAt h ⟨Γ + {B.nablaIter n}, Δ⟩ := by
  rw [ikdProvesAt_def, ikdProvesFromAt_def] at hd
  rcases hd with ⟨d, hd⟩
  constructor
  · rw [ikdProvesAt_def, ikdProvesFromAt_def]
    rcases ikdTree_inv_general (.or A B) (by simp) (by simp) (by simp) {A}
      (fun _ hF ↦ by cases hF)
      (fun d₁ d₂ hF ↦ by
        injection hF with hA hB; subst hA hB
        exact ⟨d₁, Nat.le_succ_of_le (le_max_left _ _)⟩)
      (fun _ _ hF ↦ by cases hF)
      (fun _ _ hF ↦ by cases hF) d rfl with ⟨d', hd'⟩
    exact ⟨d', hd'.trans hd⟩
  · rw [ikdProvesAt_def, ikdProvesFromAt_def]
    rcases ikdTree_inv_general (.or A B) (by simp) (by simp) (by simp) {B}
      (fun _ hF ↦ by cases hF)
      (fun d₁ d₂ hF ↦ by
        injection hF with hA hB; subst hA hB
        exact ⟨d₂, Nat.le_succ_of_le (le_max_right _ _)⟩)
      (fun _ _ hF ↦ by cases hF)
      (fun _ _ hF ↦ by cases hF) d rfl with ⟨d', hd'⟩
    exact ⟨d', hd'.trans hd⟩

/-- Height-preserving inversion of $(L\supset^n)$ in $\mathbf{iK_d}$. -/
theorem ikdProvesAt_inv_himp {h n : ℕ} {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    {A B : Formula V} (hd : IKdProvesAt h ⟨Γ + {(Formula.himp A B).nablaIter n}, Δ⟩) :
    IKdProvesAt h ⟨Γ + {B.nablaIter n}, Δ⟩ := by
  rw [ikdProvesAt_def, ikdProvesFromAt_def] at hd ⊢
  rcases hd with ⟨d, hd⟩
  rcases ikdTree_inv_general (.himp A B) (by simp) (by simp) (by simp) {B}
    (fun _ hF ↦ by cases hF)
    (fun _ _ hF ↦ by cases hF)
    (fun _ _ hF ↦ by cases hF)
    (fun d₁ d₂ hF ↦ by
      injection hF with hA hB; subst hA hB
      exact ⟨d₂, Nat.le_succ_of_le (le_max_right _ _)⟩) d rfl with ⟨d', hd'⟩
  exact ⟨d', hd'.trans hd⟩

/-- Height-preserving inversion of $(L\wedge^n)$ in $\mathbf{iK_{d*}}$ over $\mathcal{L}_*$. -/
theorem ikdStarProvesAt_inv_and {h n : ℕ} {Γ : Multiset (FormulaStar V)}
    {Δ : Option (FormulaStar V)} {A B : FormulaStar V}
    (hd : IKdStarProvesAt h ⟨Γ + {(FormulaStar.and A B).nablaIter n}, Δ⟩) :
    IKdStarProvesAt h ⟨Γ + {A.nablaIter n} + {B.nablaIter n}, Δ⟩ := by
  rw [ikdStarProvesAt_iff_ikdProvesAt] at hd ⊢
  simpa using
    ikdProvesAt_inv_and (by simpa using hd)

/-- Height-preserving inversion of $(L\vee^n)$ in $\mathbf{iK_{d*}}$ over $\mathcal{L}_*$. -/
theorem ikdStarProvesAt_inv_or {h n : ℕ} {Γ : Multiset (FormulaStar V)}
    {Δ : Option (FormulaStar V)} {A B : FormulaStar V}
    (hd : IKdStarProvesAt h ⟨Γ + {(FormulaStar.or A B).nablaIter n}, Δ⟩) :
    IKdStarProvesAt h ⟨Γ + {A.nablaIter n}, Δ⟩ ∧ IKdStarProvesAt h ⟨Γ + {B.nablaIter n}, Δ⟩ := by
  rw [ikdStarProvesAt_iff_ikdProvesAt] at hd
  rw [ikdStarProvesAt_iff_ikdProvesAt, ikdStarProvesAt_iff_ikdProvesAt]
  have hInv := ikdProvesAt_inv_or (by simpa using hd)
  exact ⟨by simpa using hInv.1,
    by simpa using hInv.2⟩

end Inversion

/-! ### Theorem 5 (`thm:lc-adm`): Height-Preserving Admissibility of Contraction -/

section Contraction
variable {V : Type u}

private theorem eq_add_dup_singleton {α : Type u} {Γ₀ Γ : Multiset α} {P A : α}
    (h : Γ₀ + {P} = Γ + {A} + {A}) :
    (P = A ∧ Γ₀ = Γ + {A}) ∨ (P ≠ A ∧ ∃ Ξ, Γ₀ = Ξ + {A} + {A} ∧ Γ = Ξ + {P}) := by
  rcases multiset_add_singleton_eq_add_singleton.mp h with ⟨rfl, rfl⟩ | ⟨hPA, Ξ₁, rfl, hΞ₁⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases multiset_add_singleton_eq_add_singleton.mp hΞ₁ with ⟨hAP, _⟩ | ⟨_, Ξ₂, rfl, rfl⟩
    · exact False.elim (hPA hAP.symm)
    · exact Or.inr ⟨hPA, Ξ₂, rfl, rfl⟩

/-- Height-preserving admissibility of left contraction $(Lc)$ in $\mathbf{iK_d}$. -/
theorem ikdProvesAt_contract {h : ℕ} {Γ : Multiset (Formula V)} {Δ : Option (Formula V)}
    {A : Formula V} (hd : IKdProvesAt h ⟨Γ + {A} + {A}, Δ⟩) :
    IKdProvesAt h ⟨Γ + {A}, Δ⟩ := by
  induction h using Nat.strong_induction_on generalizing Γ Δ A with
  | _ h ih =>
    rw [ikdProvesAt_def, ikdProvesFromAt_def] at hd
    rcases hd with ⟨d, hdh⟩
    have hCases : ∀ {S : Sequent V} (d₀ : IKdTree ∅ S), d₀.height ≤ h →
        S = ⟨Γ + {A} + {A}, Δ⟩ → IKdProvesAt h ⟨Γ + {A}, Δ⟩ := by
      intro S d₀ hd₀ hS
      cases d₀ with
      | byAssumption hM => cases hM
      | idAtom _ | botL | topR =>
        have hc := congrArg (fun X ↦ X.antecedent.card) hS
        simp at hc
      | @weakL Γ₀ Δ₀ Θ d₁ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
        rcases multiset_add_singleton_eq_add.mp hAnt.symm with ⟨Γ₁, rfl, hAnt₁⟩ | ⟨Θ₁, rfl, hAnt₁⟩
        · rcases multiset_add_singleton_eq_add.mp hAnt₁ with ⟨Γ₂, rfl, rfl⟩ | ⟨Θ₂, rfl, rfl⟩
          · have hlt : d₁.height < h := by simp at hd₀; omega
            have hSub : IKdProvesAt d₁.height ⟨Γ₂ + {A}, Δ⟩ :=
              ih d₁.height hlt (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁, le_rfl⟩)
            rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub ⊢
            rcases hSub with ⟨d', hd'⟩
            have hC : Sequent.mk ((Γ₂ + {A}) + Θ) Δ = ⟨(Γ₂ + Θ) + {A}, Δ⟩ := by
              rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
            exact ⟨(IKdTree.weakL Θ d').castSeq hC,
              by simp at hd₀ ⊢; omega⟩
          · rw [ikdProvesAt_def, ikdProvesFromAt_def]
            have hC : Sequent.mk ((Γ₁ + {A}) + Θ₂) Δ = ⟨(Γ₁ + Θ₂) + {A}, Δ⟩ := by
              rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
            exact ⟨(IKdTree.weakL Θ₂ d₁).castSeq hC,
              by simp at hd₀ ⊢; omega⟩
        · rw [ikdProvesAt_def, ikdProvesFromAt_def]
          have hC : Sequent.mk (Γ₀ + Θ₁) Δ = ⟨Γ + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq, hAnt₁]; exact ⟨rfl, rfl⟩
          exact ⟨(IKdTree.weakL Θ₁ d₁).castSeq hC,
            by simp at hd₀ ⊢; omega⟩
      | weakR C d₁ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨rfl, rfl⟩
        have hlt : d₁.height < h := by simp at hd₀; omega
        have hSub : IKdProvesAt d₁.height ⟨Γ + {A}, none⟩ :=
          ih d₁.height hlt (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁, le_rfl⟩)
        rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub ⊢
        rcases hSub with ⟨d', hd'⟩
        exact ⟨.weakR C d', by simp at hd₀ ⊢; omega⟩
      | @andL Γ₀ Δ₀ n B C d₁ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
        have hlt : d₁.height < h := by simp at hd₀; omega
        rcases eq_add_dup_singleton hAnt with ⟨rfl, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
        · have hC₀ : Sequent.mk (Γ + {(Formula.and B C).nablaIter n} + {B.nablaIter n} +
              {C.nablaIter n}) Δ =
              ⟨(Γ + {B.nablaIter n} + {C.nablaIter n}) + {(Formula.and B C).nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hPrem : IKdProvesAt d₁.height
              ⟨(Γ + {B.nablaIter n} + {C.nablaIter n}) + {(Formula.and B C).nablaIter n}, Δ⟩ := by
            rw [ikdProvesAt_def, ikdProvesFromAt_def]
            exact ⟨d₁.castSeq hC₀, by simp⟩
          have hEq₁ : (Γ + {B.nablaIter n} + {C.nablaIter n}) + {B.nablaIter n} +
              {C.nablaIter n} =
              (Γ + {B.nablaIter n} + {B.nablaIter n}) + {C.nablaIter n} + {C.nablaIter n} := by
            ac_rfl
          have hC := ih d₁.height hlt (hEq₁ ▸ ikdProvesAt_inv_and hPrem)
          have hEq₂ : (Γ + {B.nablaIter n} + {B.nablaIter n}) + {C.nablaIter n} =
              (Γ + {C.nablaIter n}) + {B.nablaIter n} + {B.nablaIter n} := by ac_rfl
          have hBC := ih d₁.height hlt (hEq₂ ▸ hC)
          rw [ikdProvesAt_def, ikdProvesFromAt_def] at hBC ⊢
          rcases hBC with ⟨d', hd'⟩
          have hC₁ : Sequent.mk ((Γ + {C.nablaIter n}) + {B.nablaIter n}) Δ =
              ⟨Γ + {B.nablaIter n} + {C.nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          exact ⟨IKdTree.andL n B C (d'.castSeq hC₁),
            by simp at hd₀ ⊢; omega⟩
        · have hC₀ : Sequent.mk (Ξ + {A} + {A} + {B.nablaIter n} + {C.nablaIter n}) Δ =
              ⟨(Ξ + {B.nablaIter n} + {C.nablaIter n}) + {A} + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hSub := ih d₁.height hlt
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁.castSeq hC₀, by simp⟩)
          rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub ⊢
          rcases hSub with ⟨d', hd'⟩
          have hC₁ : Sequent.mk ((Ξ + {B.nablaIter n} + {C.nablaIter n}) + {A}) Δ =
              ⟨(Ξ + {A}) + {B.nablaIter n} + {C.nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₂ : Sequent.mk ((Ξ + {A}) + {(Formula.and B C).nablaIter n}) Δ =
              ⟨(Ξ + {(Formula.and B C).nablaIter n}) + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          exact ⟨(IKdTree.andL (Γ := Ξ + {A}) n B C (d'.castSeq hC₁)).castSeq hC₂,
            by simp at hd₀ ⊢; omega⟩
      | andR d₁ d₂ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨rfl, rfl⟩
        have hlt₁ : d₁.height < h := by simp at hd₀; omega
        have hlt₂ : d₂.height < h := by simp at hd₀; omega
        have hSub₁ := ih d₁.height hlt₁
          (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁, le_rfl⟩)
        have hSub₂ := ih d₂.height hlt₂
          (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₂, le_rfl⟩)
        rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub₁ hSub₂ ⊢
        rcases hSub₁ with ⟨d₁', hd₁'⟩
        rcases hSub₂ with ⟨d₂', hd₂'⟩
        exact ⟨.andR d₁' d₂', by simp at hd₀ ⊢; omega⟩
      | @orL Γ₀ Δ₀ n B C d₁ d₂ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
        have hlt₁ : d₁.height < h := by simp at hd₀; omega
        have hlt₂ : d₂.height < h := by simp at hd₀; omega
        rcases eq_add_dup_singleton hAnt with ⟨rfl, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
        · have hC₀₁ : Sequent.mk (Γ + {(Formula.or B C).nablaIter n} + {B.nablaIter n}) Δ =
              ⟨(Γ + {B.nablaIter n}) + {(Formula.or B C).nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₀₂ : Sequent.mk (Γ + {(Formula.or B C).nablaIter n} + {C.nablaIter n}) Δ =
              ⟨(Γ + {C.nablaIter n}) + {(Formula.or B C).nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hPrem₁ : IKdProvesAt d₁.height
              ⟨(Γ + {B.nablaIter n}) + {(Formula.or B C).nablaIter n}, Δ⟩ := by
            rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁.castSeq hC₀₁, by simp⟩
          have hPrem₂ : IKdProvesAt d₂.height
              ⟨(Γ + {C.nablaIter n}) + {(Formula.or B C).nablaIter n}, Δ⟩ := by
            rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₂.castSeq hC₀₂, by simp⟩
          have hSub₁ := ih d₁.height hlt₁ (ikdProvesAt_inv_or hPrem₁).1
          have hSub₂ := ih d₂.height hlt₂ (ikdProvesAt_inv_or hPrem₂).2
          rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub₁ hSub₂ ⊢
          rcases hSub₁ with ⟨d₁', hd₁'⟩
          rcases hSub₂ with ⟨d₂', hd₂'⟩
          exact ⟨.orL n B C d₁' d₂', by simp at hd₀ ⊢; omega⟩
        · have hC₀₁ : Sequent.mk (Ξ + {A} + {A} + {B.nablaIter n}) Δ =
              ⟨(Ξ + {B.nablaIter n}) + {A} + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₀₂ : Sequent.mk (Ξ + {A} + {A} + {C.nablaIter n}) Δ =
              ⟨(Ξ + {C.nablaIter n}) + {A} + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hSub₁ := ih d₁.height hlt₁
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁.castSeq hC₀₁, by simp⟩)
          have hSub₂ := ih d₂.height hlt₂
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₂.castSeq hC₀₂, by simp⟩)
          rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub₁ hSub₂ ⊢
          rcases hSub₁ with ⟨d₁', hd₁'⟩
          rcases hSub₂ with ⟨d₂', hd₂'⟩
          have hC₁ : Sequent.mk ((Ξ + {B.nablaIter n}) + {A}) Δ =
              ⟨(Ξ + {A}) + {B.nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₂ : Sequent.mk ((Ξ + {C.nablaIter n}) + {A}) Δ =
              ⟨(Ξ + {A}) + {C.nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₃ : Sequent.mk ((Ξ + {A}) + {(Formula.or B C).nablaIter n}) Δ =
              ⟨(Ξ + {(Formula.or B C).nablaIter n}) + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          exact ⟨(IKdTree.orL (Γ := Ξ + {A}) n B C
            (d₁'.castSeq hC₁) (d₂'.castSeq hC₂)).castSeq hC₃,
            by simp at hd₀ ⊢; omega⟩
      | orR1 B C d₁ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨rfl, rfl⟩
        have hlt : d₁.height < h := by simp at hd₀; omega
        have hSub := ih d₁.height hlt
          (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁, le_rfl⟩)
        rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub ⊢
        rcases hSub with ⟨d', hd'⟩
        exact ⟨.orR1 B C d', by simp at hd₀ ⊢; omega⟩
      | orR2 B C d₁ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨rfl, rfl⟩
        have hlt : d₁.height < h := by simp at hd₀; omega
        have hSub := ih d₁.height hlt
          (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁, le_rfl⟩)
        rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub ⊢
        rcases hSub with ⟨d', hd'⟩
        exact ⟨.orR2 B C d', by simp at hd₀ ⊢; omega⟩
      | @impL Γ₀ Δ₀ n B C d₁ d₂ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
        have hlt₁ : d₁.height < h := by simp at hd₀; omega
        have hlt₂ : d₂.height < h := by simp at hd₀; omega
        rcases eq_add_dup_singleton hAnt with ⟨rfl, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
        · have hSub₁ := ih d₁.height hlt₁
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁, le_rfl⟩)
          have hC₀₂ : Sequent.mk
              (Γ + {(Formula.imp B C).nablaIter (n + 1)} + {(Formula.imp B C).nablaIter (n + 1)} +
                {C.nablaIter n}) Δ =
              ⟨(Γ + {C.nablaIter n}) + {(Formula.imp B C).nablaIter (n + 1)} +
                {(Formula.imp B C).nablaIter (n + 1)}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hSub₂ := ih d₂.height hlt₂
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₂.castSeq hC₀₂, by simp⟩)
          rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub₁ hSub₂ ⊢
          rcases hSub₁ with ⟨d₁', hd₁'⟩
          rcases hSub₂ with ⟨d₂', hd₂'⟩
          have hC₂ : Sequent.mk ((Γ + {C.nablaIter n}) + {(Formula.imp B C).nablaIter (n + 1)}) Δ =
              ⟨Γ + {(Formula.imp B C).nablaIter (n + 1)} + {C.nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          exact ⟨IKdTree.impL n B C d₁' (d₂'.castSeq hC₂),
            by simp at hd₀ ⊢; omega⟩
        · have hC₀₁ : Sequent.mk
              (Ξ + {A} + {A} + {(Formula.imp B C).nablaIter (n + 1)}) (some (B.nablaIter n)) =
              ⟨(Ξ + {(Formula.imp B C).nablaIter (n + 1)}) + {A} + {A},
                some (B.nablaIter n)⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₀₂ : Sequent.mk
              (Ξ + {A} + {A} + {(Formula.imp B C).nablaIter (n + 1)} + {C.nablaIter n}) Δ =
              ⟨(Ξ + {(Formula.imp B C).nablaIter (n + 1)} + {C.nablaIter n}) + {A} + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hSub₁ := ih d₁.height hlt₁
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁.castSeq hC₀₁, by simp⟩)
          have hSub₂ := ih d₂.height hlt₂
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₂.castSeq hC₀₂, by simp⟩)
          rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub₁ hSub₂ ⊢
          rcases hSub₁ with ⟨d₁', hd₁'⟩
          rcases hSub₂ with ⟨d₂', hd₂'⟩
          have hC₁ : Sequent.mk
              ((Ξ + {(Formula.imp B C).nablaIter (n + 1)}) + {A}) (some (B.nablaIter n)) =
              ⟨(Ξ + {A}) + {(Formula.imp B C).nablaIter (n + 1)}, some (B.nablaIter n)⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₂ : Sequent.mk
              ((Ξ + {(Formula.imp B C).nablaIter (n + 1)} + {C.nablaIter n}) + {A}) Δ =
              ⟨(Ξ + {A}) + {(Formula.imp B C).nablaIter (n + 1)} + {C.nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₃ : Sequent.mk ((Ξ + {A}) + {(Formula.imp B C).nablaIter (n + 1)}) Δ =
              ⟨(Ξ + {(Formula.imp B C).nablaIter (n + 1)}) + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          exact ⟨(IKdTree.impL (Γ := Ξ + {A}) n B C
            (d₁'.castSeq hC₁) (d₂'.castSeq hC₂)).castSeq hC₃,
            by simp at hd₀ ⊢; omega⟩
      | @impR Γ₀ B C d₁ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨rfl, rfl⟩
        have hlt : d₁.height < h := by simp at hd₀; omega
        have hC₀ : Sequent.mk (nablaMultiset 1 (Γ + {A} + {A}) + {B}) (some C) =
            ⟨(nablaMultiset 1 Γ + {B}) + {.nabla A} + {.nabla A}, some C⟩ := by
          rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton, Formula.nablaIter_one]
          ac_rfl
        have hSub := ih d₁.height hlt
          (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁.castSeq hC₀, by simp⟩)
        rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub ⊢
        rcases hSub with ⟨d', hd'⟩
        have hC₁ : Sequent.mk ((nablaMultiset 1 Γ + {B}) + {.nabla A}) (some C) =
            ⟨nablaMultiset 1 (Γ + {A}) + {B}, some C⟩ := by
          rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩
          simp only [nablaMultiset_add_multiset, nablaMultiset_singleton, Formula.nablaIter_one]
          ac_rfl
        exact ⟨IKdTree.impR (d'.castSeq hC₁),
          by simp at hd₀ ⊢; omega⟩
      | @himpL Γ₀ Δ₀ n B C d₁ d₂ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨hAnt, hΔ⟩; subst Δ₀
        have hlt₁ : d₁.height < h := by simp at hd₀; omega
        have hlt₂ : d₂.height < h := by simp at hd₀; omega
        rcases eq_add_dup_singleton hAnt with ⟨rfl, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩
        · have hSub₁ := ih d₁.height hlt₁
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁, le_rfl⟩)
          have hC₀₂ : Sequent.mk (Γ + {(Formula.himp B C).nablaIter n} + {C.nablaIter n}) Δ =
              ⟨(Γ + {C.nablaIter n}) + {(Formula.himp B C).nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hPrem₂ : IKdProvesAt d₂.height
              ⟨(Γ + {C.nablaIter n}) + {(Formula.himp B C).nablaIter n}, Δ⟩ := by
            rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₂.castSeq hC₀₂, by simp⟩
          have hSub₂ := ih d₂.height hlt₂ (ikdProvesAt_inv_himp hPrem₂)
          rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub₁ hSub₂ ⊢
          rcases hSub₁ with ⟨d₁', hd₁'⟩
          rcases hSub₂ with ⟨d₂', hd₂'⟩
          exact ⟨.himpL n B C d₁' d₂', by simp at hd₀ ⊢; omega⟩
        · have hC₀₁ : Sequent.mk
              (Ξ + {A} + {A} + {(Formula.himp B C).nablaIter n}) (some (B.nablaIter n)) =
              ⟨(Ξ + {(Formula.himp B C).nablaIter n}) + {A} + {A}, some (B.nablaIter n)⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₀₂ : Sequent.mk (Ξ + {A} + {A} + {C.nablaIter n}) Δ =
              ⟨(Ξ + {C.nablaIter n}) + {A} + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hSub₁ := ih d₁.height hlt₁
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁.castSeq hC₀₁, by simp⟩)
          have hSub₂ := ih d₂.height hlt₂
            (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₂.castSeq hC₀₂, by simp⟩)
          rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub₁ hSub₂ ⊢
          rcases hSub₁ with ⟨d₁', hd₁'⟩
          rcases hSub₂ with ⟨d₂', hd₂'⟩
          have hC₁ : Sequent.mk ((Ξ + {(Formula.himp B C).nablaIter n}) + {A})
              (some (B.nablaIter n)) =
              ⟨(Ξ + {A}) + {(Formula.himp B C).nablaIter n}, some (B.nablaIter n)⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₂ : Sequent.mk ((Ξ + {C.nablaIter n}) + {A}) Δ =
              ⟨(Ξ + {A}) + {C.nablaIter n}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          have hC₃ : Sequent.mk ((Ξ + {A}) + {(Formula.himp B C).nablaIter n}) Δ =
              ⟨(Ξ + {(Formula.himp B C).nablaIter n}) + {A}, Δ⟩ := by
            rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
          exact ⟨(IKdTree.himpL (Γ := Ξ + {A}) n B C
            (d₁'.castSeq hC₁) (d₂'.castSeq hC₂)).castSeq hC₃,
            by simp at hd₀ ⊢; omega⟩
      | @himpR Γ₀ B C d₁ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨rfl, rfl⟩
        have hlt : d₁.height < h := by simp at hd₀; omega
        have hC₀ : Sequent.mk (Γ + {A} + {A} + {B}) (some C) =
            ⟨(Γ + {B}) + {A} + {A}, some C⟩ := by
          rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
        have hSub := ih d₁.height hlt
          (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁.castSeq hC₀, by simp⟩)
        rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub ⊢
        rcases hSub with ⟨d', hd'⟩
        have hC₁ : Sequent.mk ((Γ + {B}) + {A}) (some C) = ⟨(Γ + {A}) + {B}, some C⟩ := by
          rw [Sequent.mk.injEq]; refine ⟨?_, rfl⟩; ac_rfl
        exact ⟨IKdTree.himpR (d'.castSeq hC₁),
          by simp at hd₀ ⊢; omega⟩
      | @ruleN Γ₀ Δ₀ d₁ =>
        simp only [Sequent.mk.injEq] at hS
        rcases hS with ⟨hAnt, rfl⟩
        have hlt : d₁.height < h := by simp at hd₀; omega
        rcases multiset_add_singleton_eq_nablaMultiset_one.mp hAnt.symm with ⟨B₀, Θ₁, rfl, rfl, h₁⟩
        rcases multiset_add_singleton_eq_nablaMultiset_one.mp h₁ with ⟨B₁, Θ₂, hB, rfl, rfl⟩
        rw [Formula.nabla.injEq] at hB; subst hB
        have hSub := ih d₁.height hlt
          (by rw [ikdProvesAt_def, ikdProvesFromAt_def]; exact ⟨d₁, le_rfl⟩)
        rw [ikdProvesAt_def, ikdProvesFromAt_def] at hSub ⊢
        rcases hSub with ⟨d', hd'⟩
        have hC₁ : Sequent.mk (nablaMultiset 1 (Θ₂ + {B₀})) (Δ₀.map Formula.nabla) =
            ⟨nablaMultiset 1 Θ₂ + {.nabla B₀}, Δ₀.map Formula.nabla⟩ := by
          rw [Sequent.mk.injEq]; exact ⟨by simp [Formula.nablaIter_one], rfl⟩
        exact ⟨(IKdTree.ruleN d').castSeq hC₁,
          by simp at hd₀ ⊢; omega⟩
    exact hCases d hdh rfl

/-- Height-unbounded admissibility of left contraction $(Lc)$ in $\mathbf{iK_d}$. -/
theorem ikdProves_contract {Γ : Multiset (Formula V)} {Δ : Option (Formula V)} {A : Formula V}
    (h : IKdProves ⟨Γ + {A} + {A}, Δ⟩) : IKdProves ⟨Γ + {A}, Δ⟩ := by
  rcases ikdProves_iff_exists_height.mp h with ⟨n, hn⟩
  exact (ikdProvesAt_contract hn).ikdProves

/-- Iterated height-preserving multiset contraction $(Lc^{(*)})$ in $\mathbf{iK_d}$:
$\mathbf{iK_d} \vdash_h \Gamma + \Theta + \Theta \Rightarrow \Delta$ implies
$\mathbf{iK_d} \vdash_h \Gamma + \Theta \Rightarrow \Delta$. -/
theorem ikdProvesAt_contract_multiset {h : ℕ} {Γ Θ : Multiset (Formula V)}
    {Δ : Option (Formula V)} (hd : IKdProvesAt h ⟨Γ + Θ + Θ, Δ⟩) :
    IKdProvesAt h ⟨Γ + Θ, Δ⟩ := by
  induction Θ using Multiset.induction_on generalizing Γ with
  | empty => simpa using hd
  | cons A Θ ih =>
    have h₁ : IKdProvesAt h ⟨(Γ + {A}) + Θ + Θ, Δ⟩ := by
      have hEq : Γ + (A ::ₘ Θ) + (A ::ₘ Θ) = ((Γ + Θ + Θ) + {A}) + {A} := by
        rw [← Multiset.singleton_add]; ac_rfl
      have hC := ikdProvesAt_contract (hEq ▸ hd)
      have hEq₂ : (Γ + Θ + Θ) + {A} = (Γ + {A}) + Θ + Θ := by ac_rfl
      exact hEq₂ ▸ hC
    have h₂ := ih h₁
    have hEq₃ : (Γ + {A}) + Θ = Γ + (A ::ₘ Θ) := by
      rw [← Multiset.singleton_add]; ac_rfl
    exact hEq₃ ▸ h₂

/-- Height-unbounded multiset contraction $(Lc^{(*)})$ in $\mathbf{iK_d}$. -/
theorem ikdProves_contract_multiset {Γ Θ : Multiset (Formula V)} {Δ : Option (Formula V)}
    (h : IKdProves ⟨Γ + Θ + Θ, Δ⟩) : IKdProves ⟨Γ + Θ, Δ⟩ := by
  rcases ikdProves_iff_exists_height.mp h with ⟨n, hn⟩
  exact (ikdProvesAt_contract_multiset hn).ikdProves

/-- Height-preserving admissibility of left contraction $(Lc)$ in $\mathbf{iK_{d*}}$ over
$\mathcal{L}_*$. -/
theorem ikdStarProvesAt_contract {h : ℕ} {Γ : Multiset (FormulaStar V)}
    {Δ : Option (FormulaStar V)} {A : FormulaStar V}
    (hd : IKdStarProvesAt h ⟨Γ + {A} + {A}, Δ⟩) : IKdStarProvesAt h ⟨Γ + {A}, Δ⟩ := by
  rw [ikdStarProvesAt_iff_ikdProvesAt] at hd ⊢
  simpa using
    ikdProvesAt_contract (by simpa using hd)

/-- Height-unbounded admissibility of $(Lc)$ in $\mathbf{iK_{d*}}$. -/
theorem ikdStarProves_contract {Γ : Multiset (FormulaStar V)} {Δ : Option (FormulaStar V)}
    {A : FormulaStar V} (h : IKdStarProves ⟨Γ + {A} + {A}, Δ⟩) : IKdStarProves ⟨Γ + {A}, Δ⟩ := by
  rcases ikdStarProves_iff_exists_height.mp h with ⟨n, hn⟩
  exact (ikdStarProvesAt_contract hn).ikdStarProves

end Contraction

end Papers.arxiv_2502_09456

end
